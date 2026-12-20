import WeakCore.CoreLang
import Scc.Config

/-!
# The object layout: regions, the layout map, headers and locatives

The bipartite layout of WeakCore's GC design, as scc lowers
it; `Scc/LAYOUT.md` is the prose version and lists the open items.

* `regE t = (n, m, ext)`: `n` scalar words, `m` trace (reference) words, and
  the number of target words beyond the model's width `wc` (one
  recursion, so `n + m = wc + ext`).  Defined on every closed type with a
  width, sums included.  A niche sum with no pointer-like arm (an
  enumeration) is one scalar word, `(1, 0, 0)`: its word is an arm index,
  never a reference (`Scc/LAYOUT.md` §1).
* `slots t s0 t0`: the layout map `φ_t` on the lowered types: for each word
  of a value of type `t`, in value order, its region (`true` = trace) and its
  index in that region, the value's regions starting at `s0`/`t0`.  A value
  in registers, frames and arguments is its words in model order with every
  locative expanded to two words `(base, offset)`, or three `(base, sOff, tOff)`
  for a mixed pointee; `φ_t` is applied only where the value meets memory.
* An object at `base` keeps its scalar word `i` at `base + 8·i` and its trace
  word `j` at `base − traceBias − 8·j` (the trace region grows down from the
  base, so a locative's addresses do not depend on the enclosing object's
  `m`); one header word (`header0`, `Scc.ObjLayout`) describes it.
* A locative is `(base, offset)`; the offset word packs the pointee's start in
  both regions as byte offsets (`offWord`): scalar offset in the low 32 bits,
  trace offset in the high 32.  A locative to a **mixed** pointee (scalar and
  trace words; an array's element decides, `locMixed`) is `(base, sOff, tOff)`
  instead: one 64-bit byte offset per region, so no 4 GiB limit per region.
  The kind is static: `fld` only narrows it, and casts keep the pointee.  A
  `Loc` type names only the pointee, not the enclosing object, so the model
  offset alone could not be dereferenced.
-/

open CoreLang

namespace Scc.Obj

/-! ## `reg`, with the extra target words -/

/-- The number of flattened arms of a sum (WeakCore's `TermRun.armsOf`, by length:
`Scc.Obj.HeaderTag.sumArms_eq`). -/
def sumArms : Ty → Nat
  | .sum a b => sumArms a + sumArms b
  | .refine t _ | .iall t | .iex t | .mu t | .tex _ t => sumArms t
  | .void => 0
  | _ => 1

/-- The most arms a niche sum may have: a payload-free arm's word is its index, which must stay
below `2^8` so that it fails the header test (`isHeader`, `Scc/LAYOUT.md` §8). -/
def nicheArmsMax : Nat := 255

/-- The arm count of the first niche sum laid out inline in a value of type `t` that has more
than `nicheArmsMax` arms; the lowering refuses such a type (`regE`, `Scc.Lower.layoutErr`). -/
def bigNiche : Ty → Option Nat
  | t@(.sum a b) =>
      if t.tier == .niche && nicheArmsMax < sumArms t then some (sumArms t) else bigNiche a <|> bigNiche b
  | .prod a b => bigNiche a <|> bigNiche b
  | .refine t _ | .iall t | .iex t | .mu t | .tex _ t => bigNiche t
  | _ => none

/-- A pointee of regions `(n, m, _)` is **mixed** when it has both scalar and trace words.  Device
memory has no trace words (`Scc/LAYOUT.md` §10), so a device locative is never mixed. -/
def mixedR (μ : Mode) : Option (Nat × Nat × Nat) → Bool
  | some (n, m, _) => μ != .dev && 0 < n && 0 < m
  | none => false

/-- `regE` and `armMax` of a locative whose pointee (or array element) has regions `r`: one trace
word (the base) and one scalar offset word, or two for a mixed pointee (`mixedR`). -/
def locR (μ : Mode) (r : Option (Nat × Nat × Nat)) : Option (Nat × Nat × Nat) × Option (Nat × Nat) :=
  if mixedR μ r then (some (2, 1, 2), some (2, 1)) else (some (1, 1, 1), some (1, 1))

mutual
/-- `regE` and `armMax` of a type together, by structural recursion (so that the kernel can
reduce them: a certificate's `frames_eq`/`ir_eq` run the lowering, which lays out sums through
`slots`).  The first component is `regE`, the second `armMax`. -/
def regA : Ty → Option (Nat × Nat × Nat) × Option (Nat × Nat)
  | .unit | .void | .tok _ _ | .tok2 _ _ _ _ | .tokE _ _ _ | .share _ | .cap _ _ => (some (0, 0, 0), some (0, 0))
  | .int | .intS _ | .fix _ _ | .lanes _ _ | .code _ _ _ => (some (1, 0, 0), some (1, 0))
  | .word _ P => if P.ghost then (some (0, 0, 0), some (0, 0)) else (some (1, 0, 0), some (1, 0))
  | .word2 _ _ | .epair _ _ => (some (2, 0, 0), some (2, 0))
  -- Every mode, `dev` included: a device-memory address (`Scc.Lower.DevMem`) is a trace word too,
  -- with no collector to read it (`Scc/LAYOUT.md` §10, "Device memory").
  | .ptr _ _ | .ptrOpt _ _ | .tid => (some (0, 1, 0), some (0, 1))
  -- A device handle (the front end admits `Dev[d]`, `Reg[d, w, acc]`, `Blk[d, …]`, never in a
  -- cell or a package) is one scalar word: an opaque device word or a register address.
  | .opq _ => (some (1, 0, 0), some (1, 0))
  -- A locative by its pointee's kind (`locR`): `(base, offset)` for a scalar-only, trace-only
  -- or empty pointee, `(base, sOff, tOff)` for a mixed one (an array's: its element's, under any
  -- refinements and packages, `regP`).
  | .loc μ t => locR μ ((regP t).getD (regA t).1)
  | .prod a b =>
      let r : Option (Nat × Nat × Nat) := do
        let (na, ma, ea) ← (regA a).1
        let (nb, mb, eb) ← (regA b).1
        pure (na + nb, ma + mb, ea + eb)
      (r, r.map fun (n, m, _) => (n, m))
  | .sum a b =>
      let am : Option (Nat × Nat) := do
        let (n1, m1) ← (regA a).2
        let (n2, m2) ← (regA b).2
        pure (max n1 n2, max m1 m2)
      let r : Option (Nat × Nat × Nat) := do
        let (mn, mm) ← am
        match (Ty.sum a b).tier with
        -- One shared trace word; a `Loc` arm's offset word beside it.  At most `nicheArmsMax`
        -- arms: a payload-free arm's word is its index, below the header test's floor.  With no
        -- pointer-like arm (an enumeration, `mm = 0`) the word is only ever an arm index: one
        -- scalar word.
        | .niche =>
            if sumArms (.sum a b) ≤ nicheArmsMax then pure (if mm = 0 then (1, 0, 0) else (mn, 1, mn))
            else none
        -- Tag and scalar payloads in the scalar region, references in the trace
        -- region: the unit spans both when an arm has a reference.
        | .wide => pure (1 + mn, mm, mn + mm - 1)
        | .boxed => pure (0, 1, 0)
      (r, am)
  | .array _ _ | .tvar _ => (none, none)
  | .mu t | .iall t | .iex t | .tex _ t | .refine t _ =>
      let r := (regA t).1
      (r, r.map fun (n, m, _) => (n, m))

/-- The regions of the element of an array pointee, seen through refinements, index and type
packages and recursive types (`some`); `none` if the pointee is no array under such wrappers (its
regions are then its own, `regA`).  A locative's kind is its element's for every such pointee, so
that the lowering, which reaches an array's element through these wrappers, and the layout agree. -/
def regP : Ty → Option (Option (Nat × Nat × Nat))
  | .array _ u => some (regA u).1
  | .refine t _ | .iall t | .iex t | .tex _ t | .mu t => regP t
  | _ => none
end

/-- `(n, m, ext)` of a closed type; `none` for
types with no value width (`array`, type variables). -/
def regE (t : Ty) : Option (Nat × Nat × Nat) := (regA t).1

/-- The largest `(n, m)` over the arms of a (nested) sum. -/
def armMax (t : Ty) : Option (Nat × Nat) := (regA t).2

/-- `(n, m)` of a closed type. -/
def reg (t : Ty) : Option (Nat × Nat) := (regE t).map fun (n, m, _) => (n, m)

/-- Is a locative of mode `μ` to `t` (an array: to its elements) **mixed**, so three words
`(base, sOff, tOff)` with 64-bit byte offsets?  Otherwise it is `(base, offset)`, the offset word
packing both byte offsets (`offWord`). -/
def locMixed (μ : Mode) (t : Ty) : Bool := regE (.loc μ t) == some (2, 1, 2)

/-- Does a value of type `t` contain, inline, a **mixed unit**: a
single-copy-atomic unit with both a scalar and a trace word (a locative, a
niche sum with a `Loc` arm, a wide sum with a reference arm, a coupled package
with both kinds of word)?  Products are not units; what lies behind
a reference is another cell. -/
def inlineMixed : Ty → Bool
  | .loc _ _ => true
  | .prod a b => inlineMixed a || inlineMixed b
  | t@(.sum _ _) =>
      t.tier != .boxed && match reg t with | some (n, m) => n > 0 && m > 0 | none => false
  | .iex b =>
      inlineMixed b || (b.countI 0 ≥ 2 && match reg b with | some (n, m) => n > 0 && m > 0 | none => false)
  | .tex _ b =>
      inlineMixed b || (b.countT 0 ≥ 2 && match reg b with | some (n, m) => n > 0 && m > 0 | none => false)
  | .refine t _ | .iall t | .mu t => inlineMixed t
  | _ => false

/-! ## The layout map on the accepted fragment -/

/-- Handler binding's two-word packages (`Scc.Frontend.linePkg`, `Scc.Frontend.handlerPkg`): a
line package `∃l. (∃r. Sl{r, l}) * Line[l]` (the slot, a trace word, and the line token) or a
handler package `∃E. Code(…; restricted F S) * Ptr pub E` (the code value and the environment).
Each is laid out as its body, one scalar and one trace word, never as a 16-byte granule: the front
end admits them in values only (`Frontend.cellPkg`), and a value's words need no single-copy
atomicity. -/
def bindPair : Ty → Bool
  | .iex (.prod (.iex (.ptr .pub _)) (.opq (.line (.var 0)))) => true
  | .tex _ (.prod (.code (.ptr .pub (.tvar 0)) .unit (.restricted ..)) (.ptr .pub (.tvar 0))) => true
  | _ => false

/-- A window with its length, `∃a. Win[d, a, …] * Int[a]`, any window of any device, alignment,
access and width (a function package's configuration window, `TermStartP.cfgTy`, is one): laid out as its body, two scalar words, never as a 16-byte granule, as
handler binding's packages (`bindPair`). The front end admits a window in values only (no window
handle in a memory cell, `Scc.Frontend.hasCellDev`), and a value's words need no single-copy
atomicity. -/
def winPair : Ty → Bool
  | .iex (.prod (.opq (.winD _ (.var 0) _ _ _)) (.intS (.var 0))) => true
  | _ => false

/-- Is `t` a type-coupled or index-coupled package of two model words (one
16-byte granule, not in the fragment; as `Scc.Frontend.words`)? Handler binding's packages and a
window with its length are not (`bindPair`, `winPair`). -/
def coupledPair : Ty → Bool
  | t@(.iex b) => b.countI 0 ≥ 2 && t.rawWords == some 2 && !bindPair t && !winPair t
  | t@(.tex _ b) => b.countT 0 ≥ 2 && t.rawWords == some 2 && !bindPair t
  | _ => false

/-- The layout map `φ_t` (see the module docstring): for each word of a value
of type `t`, in value order, `(isTrace, index in its region)`, with the
value's regions starting at scalar index `s` and trace index `r`.  `none` off
the lowered types.

A sum's words (`regE`, WeakCore's encoding `TermRun.encodeArm` word for word):
* niche: the one model word, a trace word (a reference tagged with its slot,
  or a payload-free arm's index), then the offset words of a `Loc` arm if the
  sum has one (one or two: as many as the widest `Loc` arm has); an
  enumeration: one scalar word, the arm index;
* wide: the tag (scalar), then the payload's trace word if an arm has one,
  then its scalar words if an arm has one (one, or two for a `Loc` payload
  with two offset words; so a `Loc` payload is `(base, offset…)`, adjacent);
  an arm leaves the payload words it has not 0;
* boxed: one trace word, the box's base. -/
def slots : Ty → Nat → Nat → Option (List (Bool × Nat))
  | .unit, _, _ | .void, _, _ => some []
  | .int, s, _ | .intS _, s, _ | .fix _ _, s, _ | .lanes _ _, s, _ => some [(false, s)]
  -- a device handle: one scalar word (`regE`)
  | .opq _, s, _ => some [(false, s)]
  -- a code value (`fnptr`, handler binding): one scalar word, the code address (`regE`)
  | .code _ _ _, s, _ => some [(false, s)]
  | .ptr _ _, _, r | .ptrOpt _ _, _, r | .tid, _, r => some [(true, r)]
  | .loc μ t, s, r =>
      if locMixed μ t then some [(true, r), (false, s), (false, s + 1)] else some [(true, r), (false, s)]
  | .prod a b, s, r => do
      let la ← slots a s r
      let lb ← slots b (s + la.countP (!·.1)) (r + la.countP (·.1))
      pure (la ++ lb)
  | .refine t _, s, r | .iall t, s, r | .mu t, s, r => slots t s r
  | t@(.iex b), s, r | t@(.tex _ b), s, r => if coupledPair t then none else slots b s r
  | t@(.sum _ _), s, r => do
      let (n, m, _) ← regE t
      match t.tier with
      | .niche =>
          if m = 0 then pure [(false, s)]
          else if n = 0 then pure [(true, r)]
          else if n = 1 then pure [(true, r), (false, s)]
          else if n = 2 then pure [(true, r), (false, s), (false, s + 1)]
          else none
      | .wide =>
          if n = 0 ∨ 3 < n ∨ 1 < m ∨ (n = 3 ∧ m = 0) then none
          else pure ((false, s) :: (if m = 1 then [(true, r)] else []) ++
            (if 2 ≤ n then [(false, s + 1)] else []) ++ (if n = 3 then [(false, s + 2)] else []))
      | .boxed => pure [(true, r)]
  | _, _, _ => none

/-- Words of a value of type `t` in registers (`n + m`). -/
def valWords (t : Ty) : Option Nat := (slots t 0 0).map (·.length)

/-- `(n, m)` of a fragment type, from its layout map. -/
def regOf (t : Ty) : Option (Nat × Nat) :=
  (slots t 0 0).map fun l => (l.countP (!·.1), l.countP (·.1))

/-- Which words of a value of type `t` are trace words (for the stack maps). -/
def traceMask (t : Ty) : Option (List Bool) := (slots t 0 0).map (·.map (·.1))

/-! ## Addresses, locatives and headers -/

/-- The byte distance from an object's base to its trace word 0, downwards:
the trace region ends at `base − 8` with the header before it, or at
`base − 16` with the header at `base − 8`. -/
def traceBias (o : ObjLayout) : Int := if o.headerBeforeTrace then 8 else 16

/-- The two halves of a locative's offset word are 32 bits each. -/
def halfBits : Nat := 32

/-- The offset word of a locative whose pointee starts at scalar byte offset
`sb` and trace byte offset `tb`. -/
def offWord (sb tb : Nat) : Nat := sb + tb * 2 ^ halfBits

/-- The offset-word step of one element (or one component) of layout
`(n, m)`. -/
def stride (n m : Nat) : Nat := offWord (8 * n) (8 * m)

/-- Header kinds. -/
inductive HeaderKind
  /-- An object made by `new`. -/
  | obj
  /-- An array made by `newBuf`: `(n, m)` of the element, `len` elements. -/
  | array
  /-- Reserved: a box (a sum's boxed tier; not in the fragment). -/
  | box
  /-- A runtime block in the pinned region (a TCB). -/
  | pinned
  deriving Repr, BEq, DecidableEq, Inhabited

def HeaderKind.code : HeaderKind → Nat
  | .obj => 0 | .array => 1 | .box => 2 | .pinned => 3

/-- The kind field starts above the tag. -/
def kindShift (o : ObjLayout) : Nat := o.tagBits
def nShift (o : ObjLayout) : Nat := o.tagBits + o.kindBits + o.gcBits
def mShift (o : ObjLayout) : Nat := nShift o + o.nBits
def lenShift (o : ObjLayout) : Nat := mShift o + o.mBits

/-- The tag of every header: the low `tagBits` bits all ones (`Scc/LAYOUT.md` §2, "The header
test"). -/
def headerTag (o : ObjLayout) : Nat := 2 ^ o.tagBits - 1

/-- The header word of kind `k` with counts `(n, m)` and `len = 0` (the
allocator adds the length); `none` if a count does not fit its field, or for an array of
zero-width elements (`n + m = 0`): a header of such an array with no elements would be below
`2 ^ nShift` and fail the header test (`isHeader`, `Scc/LAYOUT.md` §8), so the lowering refuses
it (`Scc.Lower.header`). -/
def header0 (o : ObjLayout) (k : HeaderKind) (n m : Nat) : Option Nat :=
  if k.code < 2 ^ o.kindBits ∧ n < 2 ^ o.nBits ∧ m < 2 ^ o.mBits ∧ (k = .array → 0 < n + m) then
    some (headerTag o + k.code * 2 ^ kindShift o + n * 2 ^ nShift o + m * 2 ^ mShift o)
  else none

/-- The tag and the kind lie below the `n` field. -/
theorem header_low_lt (o : ObjLayout) {c : Nat} (hc : c < 2 ^ o.kindBits) :
    headerTag o + c * 2 ^ kindShift o < 2 ^ nShift o := by
  have h1 : (c + 1) * 2 ^ o.tagBits ≤ 2 ^ o.kindBits * 2 ^ o.tagBits := Nat.mul_le_mul_right _ hc
  have h2 : 2 ^ o.kindBits * 2 ^ o.tagBits = 2 ^ (o.tagBits + o.kindBits) := by
    rw [Nat.pow_add, Nat.mul_comm]
  have h3 : 2 ^ (o.tagBits + o.kindBits) ≤ 2 ^ nShift o :=
    Nat.pow_le_pow_right (by decide) (by simp only [nShift]; omega)
  have h4 : 0 < 2 ^ o.tagBits := Nat.two_pow_pos _
  rw [Nat.add_mul, Nat.one_mul] at h1
  simp only [headerTag, kindShift]
  omega

/-- The fields of a header word: `(kind, gc, n, m, len)` (the tag is `isHeader`'s). -/
def decode (o : ObjLayout) (h : Nat) : Nat × Nat × Nat × Nat × Nat :=
  ((h / 2 ^ kindShift o) % 2 ^ o.kindBits, (h / 2 ^ (kindShift o + o.kindBits)) % 2 ^ o.gcBits,
   (h / 2 ^ nShift o) % 2 ^ o.nBits, (h / 2 ^ mShift o) % 2 ^ o.mBits, h / 2 ^ lenShift o)

/-- **The header test**: a word is a header iff its tag bits are all ones and it is at least
`2 ^ nShift` (so `n`, `m` or `len` is nonzero).  Under the default layout: `w & 7 = 7` and
`w ≥ 2^8`.  No trace word passes it (`Scc/LAYOUT.md` §8): references, TCB addresses and
device-memory pointers are 8-aligned or 0, a niche-tagged reference carries a slot of at most 6
(`Scc.Obj.HeaderTag.encodeArm_slot_le`), and a niche sum's payload-free arm `j` is below 256
(the lowering refuses larger niche sums).  Every header passes it: an object has `len = 1`, an
array's element has `n + m ≥ 1` (the lowering refuses zero-width elements) and a TCB has
`n ≥ 9`. -/
def isHeader (o : ObjLayout) (w : Nat) : Bool :=
  w % 2 ^ o.tagBits == headerTag o && 2 ^ nShift o ≤ w

/-- The field widths fill one word, and the tag has the three bits a niche slot leaves free. -/
def wellFormed (o : ObjLayout) : Bool :=
  o.tagBits + o.kindBits + o.gcBits + o.nBits + o.mBits + o.lenBits == 64 && o.tagBits == 3

/-! ## 16-byte pairs

A **pair** is a single-copy-atomic access of two words (WeakCore's
`TermRun.Acc.two`): a `word2` protocol pair, an `epair`, a wide sum of two
scalar words, a coupled existential package of two model words.  Under the
bipartite layout a pair is atomic only when both its words lie in one region
and the two form one aligned 16-byte granule, so:

* a pair whose words are both scalars (`word2`, `epair`, a scalar wide sum, a
  package of two scalars) is a **scalar pair**; one of two references (a
  package of two pointers, allowed in shared cells) is a **trace
  pair**; a pair with one word of each kind is a mixed unit (§6 of
  `Scc/LAYOUT.md`) and has no layout here;
* `place` lays a value out unit by unit, like `slots` word by word, and starts
  every pair at an index whose two words form an aligned granule, leaving a
  one-word gap in that region when the next index does not (`pairStart`).
  On types without pairs it leaves no gap and agrees with `slots`;
* an array element's regions are rounded to an even number of words in each
  region that holds a pair (`strideOf`), so every element repeats the first
  one's alignment;
* an object holding a pair needs a 16-byte-aligned base: the allocator skips
  one word when the cursor would misalign it (`allocGap`).  The skipped word
  is never read and needs no header, since nothing walks the heap linearly
  (`Scc/LAYOUT.md` §2).

The lowering accesses a value word by word (`slots`, which gives a scalar
wide sum's two words as two adjacent scalar words) and refuses a type whose
header counts (`counts`, gaps included) differ from `regOf`; it has no pair
access yet (wide sums stay out of shared cells), and the runtime allocator does
not align; `place`, `strideOf` and `allocGap` fix the layout those will use. -/

/-- The region of a pair type's two words: `some false` for a scalar pair,
`some true` for a trace pair; `none` for a type that is not a pair or a
mixed one. -/
def pairRegion (t : Ty) : Option Bool :=
  match t with
  | .word2 _ _ | .epair _ _ => some false
  | .sum _ _ => if t.tier == .wide && reg t == some (2, 0) then some false else none
  | .iex _ | .tex _ _ =>
      if coupledPair t then
        match reg t with
        | some (2, 0) => some false
        | some (0, 2) => some true
        | _ => none
      else none
  | _ => none

/-- Can a pair start at index `i` of its region?  Scalar words `i, i + 1` lie
at `base + 8i` upwards, aligned when `i` is even.  Trace words `j, j + 1` lie
at `base − traceBias − 8j` downwards, so the granule starts at
`base − traceBias − 8(j + 1)`, aligned when `traceBias / 8 + j + 1` is even.
Both assume a 16-byte-aligned base. -/
def pairStart (o : ObjLayout) (trace : Bool) (i : Nat) : Bool :=
  if trace then ((traceBias o).toNat / 8 + i + 1) % 2 == 0 else i % 2 == 0

/-- The first index from `i` at which a pair can start (`i` or `i + 1`). -/
def pairAt (o : ObjLayout) (trace : Bool) (i : Nat) : Nat :=
  if pairStart o trace i then i else i + 1

/-- One memory unit of a value: its region (`true` = trace), the index of its
first word in that region, and whether it is a pair (two words, `idx` and
`idx + 1`). -/
structure MemUnit where
  trace : Bool
  idx : Nat
  pair : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The words of a unit, as `slots` lists them: `(isTrace, index)`. -/
def MemUnit.words (u : MemUnit) : List (Bool × Nat) :=
  if u.pair then [(u.trace, u.idx), (u.trace, u.idx + 1)] else [(u.trace, u.idx)]

/-- The aligned layout of a value of type `t` whose regions start at scalar
index `s` and trace index `r`: its units in value order, and the next free
scalar and trace indices (gaps included).  `none` off the fragment's types
and the pairs. -/
def place (o : ObjLayout) : Ty → Nat → Nat → Option (List MemUnit × Nat × Nat)
  | .unit, s, r | .void, s, r => some ([], s, r)
  | .int, s, r | .intS _, s, r | .fix _ _, s, r | .lanes _ _, s, r | .opq _, s, r
  | .code _ _ _, s, r =>
      some ([{ trace := false, idx := s }], s + 1, r)
  | .ptr _ _, s, r | .ptrOpt _ _, s, r | .tid, s, r => some ([{ trace := true, idx := r }], s, r + 1)
  | .loc μ t, s, r =>
      if locMixed μ t then
        some ([{ trace := true, idx := r }, { trace := false, idx := s }, { trace := false, idx := s + 1 }],
          s + 2, r + 1)
      else some ([{ trace := true, idx := r }, { trace := false, idx := s }], s + 1, r + 1)
  | .prod a b, s, r => do
      let (ua, s1, r1) ← place o a s r
      let (ub, s2, r2) ← place o b s1 r1
      pure (ua ++ ub, s2, r2)
  | .refine t _, s, r | .iall t, s, r | .mu t, s, r => place o t s r
  | t@(.iex b), s, r | t@(.tex _ b), s, r =>
      if coupledPair t then pairUnit (pairRegion t) s r else place o b s r
  | t@(.word2 _ _), s, r | t@(.epair _ _), s, r =>
      pairUnit (pairRegion t) s r
  -- A scalar wide sum is a pair; any other sum is its words (`slots`), one unit each: a niche
  -- word (with a `Loc` arm's offset word beside it), a mixed wide sum's tag, trace and scalar
  -- words, a box reference.
  | t@(.sum _ _), s, r =>
      match pairRegion t with
      | some pr => pairUnit (some pr) s r
      | none => do
          let ws ← slots t s r
          pure (ws.map (fun (tr, i) => ({ trace := tr, idx := i } : MemUnit)),
            s + ws.countP (!·.1), r + ws.countP (·.1))
  | _, _, _ => none
where
  /-- A pair in region `pr` at the first aligned index. -/
  pairUnit : Option Bool → Nat → Nat → Option (List MemUnit × Nat × Nat)
    | some false, s, r => let i := pairAt o false s; some ([{ trace := false, idx := i, pair := true }], i + 2, r)
    | some true, s, r => let j := pairAt o true r; some ([{ trace := true, idx := j, pair := true }], s, j + 2)
    | none, _, _ => none

/-- The words of `place`, in value order (`slots`' format). -/
def placeWords (o : ObjLayout) (t : Ty) (s r : Nat) : Option (List (Bool × Nat)) :=
  (place o t s r).map fun (us, _, _) => us.flatMap MemUnit.words

/-- An array element's `(n, m)` under `place`: its regions, gaps included,
each rounded up to an even number of words when it holds a pair, so element
`k` at `(k·n, k·m)` is laid out as element 0 shifted. -/
def strideOf (o : ObjLayout) (t : Ty) : Option (Nat × Nat) := do
  let (us, n, m) ← place o t 0 0
  let even (x : Nat) (tr : Bool) := if us.any (fun u => u.pair && u.trace == tr) then (x + 1) / 2 * 2 else x
  pure (even n false, even m true)

/-- **The header's counts** `(n, m)` of an object or of an array element of
type `t`: its regions under `place`, gaps included (`strideOf`).  The object
then takes `1 + len·(n + m)` words with every alignment gap inside it, so the
header alone still gives its size; a gap in the trace region is a trace
word that no unit uses, born null in the zero-filled arena and never
stored.  On types without pairs it is `regOf`. -/
def counts (o : ObjLayout) (t : Ty) : Option (Nat × Nat) := strideOf o t

/-- Words the allocator skips before an object holding a pair, with the
cursor at byte address `c` (a multiple of 8) and `M` trace words: the base
lies `8·(M + 1)` bytes above the object's start under either header
placement, and must be a multiple of 16. -/
def allocGap (c M : Nat) : Nat := if (c / 8 + M + 1) % 2 == 0 then 0 else 1

end Scc.Obj
