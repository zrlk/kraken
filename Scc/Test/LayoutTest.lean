import Scc.Lower.Obj

/-!
# Tests of the object layout (`Scc.Obj`)

* The width law `n + m = wc + ext` (`wc` = WeakCore's model
  width, `Ty.rawWords`), on ten cases, with the expected `(n, m, ext)`
  for each.  Eight of them are sums, which are not in the accepted fragment:
  `regE` covers them so that the law is checked where it has content.
* The layout map `slots` on fragment types: region and index of every word in
  value order, consistent with `regE` (`ext` = the number of locatives); on
  sums of every tier (niche, enumeration, wide, boxed), with `place`.
* 16-byte pairs (`pairRegion`, `place`, `strideOf`, `allocGap`): every pair
  of a value, of an array element and of a freshly allocated object is one
  aligned 16-byte granule in its region, under both header placements; on
  types without pairs `place` agrees with `slots`.
* The header encoding: the default field widths fill a word, and a header
  decodes to the fields it was built from.
-/

open CoreLang

namespace Scc.Test.LayoutTest
open Scc.Obj

def P : Ty := .ptr .pub .int
def L : Ty := .loc .pub .int

/-- Ten cases of the width law with the expected `(n, m, ext)` and `wc`. -/
def l1Cases : List (String × Ty × (Nat × Nat × Nat) × Nat) :=
  [ ("Loc + Loc (niche)", .sum L L, (1, 1, 1), 1),
    ("Int + Loc pub (wide)", .sum .int L, (2, 1, 1), 2),
    ("10-arm all-reference sum (wide)",
      (List.range 9).foldr (fun _ t => .sum P t) P, (1, 1, 0), 2),
    ("Int + Ptr (wide)", .sum .int P, (2, 1, 1), 2),
    ("Ptr + Loc (niche)", .sum P L, (1, 1, 1), 1),
    ("Loc × Loc", .prod L L, (2, 2, 2), 2),
    ("Int + U8 (wide)", .sum .int (.fix false .w8), (2, 0, 0), 2),
    ("Ptr + Ptr (niche)", .sum P P, (0, 1, 0), 1),
    ("claim option: (∃a. Ptr × Tok) + Unit",
      .sum (.iex (.prod P (.tok (.var 0) none))) .unit, (1, 1, 0), 2),
    ("Int × Ptr × Loc", .prod .int (.prod P L), (2, 2, 1), 3) ]

/-- Each case: `regE` is the note's triple, `wc` is the model width, and the
law holds. -/
def l1Check : List (String × Bool) :=
  l1Cases.map fun (name, t, r, w) =>
    (name, regE t == some r && t.rawWords == some w &&
      match regE t, t.rawWords with
      | some (n, m, e), some wc => n + m == wc + e
      | _, _ => false)

/-- info: [true, true, true, true, true, true, true, true, true, true] -/
#guard_msgs in
#eval l1Check.map (·.2)

#guard l1Check.length == 10 && l1Check.all (·.2)

-- A `ThreadId` is exactly one word: one trace (reference) word, no scalar
-- word, no locative.  A wider layout would be a mistake.
#guard regE .tid == some (0, 1, 0)

/-! ## The layout map on fragment types -/

-- `Int × Ptr × Loc`: words in value order `[int, ptr, loc.base, loc.off]`;
-- scalars `int ↦ 0`, `loc.off ↦ 1`; traces `ptr ↦ 0`, `loc.base ↦ 1`.
#guard slots (.prod .int (.prod P L)) 0 0 == some [(false, 0), (true, 0), (true, 1), (false, 1)]

-- A product's components keep their own contiguous ranges in each region,
-- so a locative to the second component is `(base, offWord 8·n₁ 8·m₁)`.
#guard slots (.prod (.prod P .int) (.prod .int P)) 0 0 ==
  some [(true, 0), (false, 0), (false, 1), (true, 1)]

#guard stride 1 1 == 8 + 8 * 2 ^ 32

/-- Fragment types: on them `slots` agrees with `regE`, and `ext` counts the
locatives (each one model word, two target words). -/
def fragTypes : List Ty :=
  [.unit, .int, P, L, .prod L L, .prod .int (.prod P L), .refine (.prod P .int) .tt,
   .iex (.prod (.intS (.var 0)) L)]

#guard fragTypes.all fun t =>
  match regOf t, regE t, t.rawWords, valWords t with
  | some (n, m), some (n', m', e), some w, some vw => n == n' && m == m' && vw == w + e
  | _, _, _, _ => false

/-! ## Mixed units -/

#guard inlineMixed L && inlineMixed (.prod .int L) && !inlineMixed (.prod .int P) &&
  !inlineMixed (.ptr .pub L) && inlineMixed (.sum .int P) && !inlineMixed (.sum .int (.fix false .w8)) &&
  !inlineMixed (.sum P P) && inlineMixed (.sum P L)

/-! ## 16-byte pairs -/

/-- Both header placements. -/
def placements : List ObjLayout := [{ headerBeforeTrace := false }, { headerBeforeTrace := true }]

def pr2 : Proto2 := { clauses := [], trans := [] }
/-- A protocol pair and an epoch pair: scalar pairs. -/
def W2 : Ty := .word2 (.lit 0) pr2
def EP : Ty := .epair (.lit 0) (.pair pr2)
/-- A scalar wide sum of two words. -/
def SW : Ty := .sum .int (.fix false .w8)
/-- Coupled packages of two scalars and of two references. -/
def CS : Ty := .iex (.prod (.intS (.var 0)) (.intS (.var 0)))
def CT : Ty := .iex (.prod (.ptr .pub (.intS (.var 0))) (.ptr .pub (.intS (.var 0))))
/-- A mixed wide sum (a tag and a reference): not a pair. -/
def MX : Ty := .sum .int P

#guard [W2, EP, SW, CS].all (pairRegion · == some false) && pairRegion CT == some true &&
  pairRegion MX == none && pairRegion (.prod .int .int) == none

-- A scalar pair after one scalar word skips index 1; a trace pair after one
-- reference skips the trace index that would misalign it, which depends on
-- the header placement (`traceBias` 16 by default, 8 otherwise).
#guard placeWords {} (.prod .int W2) 0 0 == some [(false, 0), (false, 2), (false, 3)]
#guard placeWords {} (.prod P CT) 0 0 == some [(true, 0), (true, 1), (true, 2)]
#guard placeWords { headerBeforeTrace := true } (.prod P CT) 0 0 == some [(true, 0), (true, 2), (true, 3)]
-- A mixed wide sum (a tag and a reference) is not a pair: three one-word units (below).
#guard placeWords {} MX 0 0 == some [(false, 0), (true, 0), (false, 1)]

/-! ## Sums: the layout map per tier -/

/-- An enumeration (niche, no pointer-like arm), niche sums with one, two and three
pointer-like arms (tags 0..2), a niche sum with a `Loc` arm, wide sums (scalar, mixed, a `Loc`
payload, ten references) and a boxed sum. -/
def E3 : Ty := .sum .unit (.sum .unit .unit)
def PU : Ty := .sum P .unit
def UP : Ty := .sum .unit P
def P3 : Ty := .sum P (.sum P P)
def LU : Ty := .sum L .unit
def IU : Ty := .sum .int .unit
def IP : Ty := .sum .int P
def IL : Ty := .sum .int L
def P10 : Ty := (List.range 9).foldr (fun _ t => .sum P t) P
def BX : Ty := .sum (.prod .int .int) .unit

#guard [E3, PU, UP, P3, LU].all (·.tier == .niche) && [IU, IP, IL, P10].all (·.tier == .wide) &&
  BX.tier == .boxed

-- `(n, m, ext)` per tier; an enumeration is one scalar word, not a trace word.
#guard regE E3 == some (1, 0, 0) && regE PU == some (0, 1, 0) && regE UP == some (0, 1, 0) &&
  regE P3 == some (0, 1, 0) && regE LU == some (1, 1, 1) && regE IU == some (2, 0, 0) &&
  regE IP == some (2, 1, 1) && regE IL == some (2, 1, 1) && regE P10 == some (1, 1, 0) &&
  regE BX == some (0, 1, 0)

-- Value order: niche `[word]` or `[word, Loc offset]`; enumeration `[index]` (scalar); wide
-- `[tag, trace payload?, scalar payload?]`; boxed `[box]`.
#guard slots E3 0 0 == some [(false, 0)] && slots PU 0 0 == some [(true, 0)] &&
  slots P3 0 0 == some [(true, 0)] && slots LU 0 0 == some [(true, 0), (false, 0)] &&
  slots IU 0 0 == some [(false, 0), (false, 1)] &&
  slots IP 0 0 == some [(false, 0), (true, 0), (false, 1)] &&
  slots IL 3 5 == some [(false, 3), (true, 5), (false, 4)] &&
  slots P10 0 0 == some [(false, 0), (true, 0)] && slots BX 2 1 == some [(true, 1)]

-- In a product a sum keeps contiguous ranges in each region, like any component.
#guard slots (.prod IP (.prod PU E3)) 0 0 ==
  some [(false, 0), (true, 0), (false, 1), (true, 1), (false, 2)]

def sumTypes : List Ty := [E3, PU, UP, P3, LU, IU, IP, IL, P10, BX, .prod IP (.prod PU E3)]

-- `slots` agrees with `regE`, and the width law holds on the words of a value: `n + m = wc + ext`.
#guard sumTypes.all fun t =>
  match regOf t, regE t, t.rawWords, valWords t with
  | some (n, m), some (n', m', e), some w, some vw => n == n' && m == m' && vw == w + e
  | _, _, _, _ => false

-- The trace mask (stack maps): an enumeration's word and a wide sum's tag are scalars.
#guard traceMask E3 == some [false] && traceMask PU == some [true] &&
  traceMask IP == some [false, true, false] && traceMask BX == some [true]

-- Mixed units: a niche sum with a `Loc` arm and a wide sum with a reference arm; not an
-- enumeration, a niche sum of references, a scalar wide sum or a box.
#guard inlineMixed LU && inlineMixed IP && inlineMixed IL && inlineMixed P10 && !inlineMixed E3 &&
  !inlineMixed PU && !inlineMixed P3 && !inlineMixed IU && !inlineMixed BX

-- A scalar wide sum is a pair; no other sum is.
#guard pairRegion IU == some false && [E3, PU, P3, LU, IP, IL, P10, BX].all (pairRegion · == none)

-- `place` lays a sum that is not a pair out as its words (`slots`), one unit per word, with no
-- gap, whatever the start indices and the header placement.
#guard placements.all fun o => [E3, PU, UP, P3, LU, IP, IL, P10, BX].all fun t =>
  (List.range 3).all fun s => (List.range 3).all fun r =>
    placeWords o t s r == slots t s r && strideOf o t == regOf t &&
    (place o t s r).all fun (us, _, _) => us.all (!·.pair)

-- A scalar wide sum after one scalar word starts at an even index (as `SW` below).
#guard placeWords {} (.prod .int IU) 0 0 == some [(false, 0), (false, 2), (false, 3)] &&
  counts {} (.prod .int IU) == some (4, 0)

/-- Types with pairs (and gaps), for the alignment checks below. -/
def pairTypes : List Ty :=
  [W2, EP, SW, CS, CT, .prod .int W2, .prod P CT, .prod (.prod L CT) (.prod .int EP),
   .prod CT (.prod P (.prod CT .int)), .prod (.prod W2 .int) (.prod SW L), .prod CS (.prod CS CT)]

/-- The byte offset from a 16-aligned base of the lowest word of every pair
in a value laid out from `(s, r)`: `8i` for scalar words `i, i + 1`,
`−traceBias − 8(j + 1)` for trace words `j, j + 1`. -/
def pairOffsets (o : ObjLayout) (t : Ty) (s r : Nat) : Option (List Int) :=
  (place o t s r).map fun (us, _, _) => us.filterMap fun u =>
    if !u.pair then none
    else if u.trace then some (-(traceBias o) - 8 * ((u.idx : Int) + 1)) else some (8 * (u.idx : Int))

-- Every pair is one aligned granule: in a cell at the object's base and in
-- the first four elements of an array (element `k` at `(k·n, k·m)` with
-- `(n, m) = strideOf`), under both placements.
#guard placements.all fun o => pairTypes.all fun t =>
  match strideOf o t with
  | none => false
  | some (n, m) => (List.range 4).all fun k =>
      match pairOffsets o t (k * n) (k * m) with
      | some offs => !offs.isEmpty && offs.all (· % 16 == 0)
      | none => false

-- Element `k` is element 0 shifted by `k` strides: the same words, the same gaps.
#guard placements.all fun o => pairTypes.all fun t =>
  match strideOf o t, placeWords o t 0 0 with
  | some (n, m), some w0 => (List.range 4).all fun k =>
      placeWords o t (k * n) (k * m) ==
        some (w0.map fun (tr, i) => (tr, if tr then i + k * m else i + k * n))
  | _, _ => false

-- The regions of a stride are even where they hold a pair, and the gaps are
-- the only extra words: `Int × W2` takes 4 scalar words, one of them a gap.
-- With the header at `base − 8` a trace pair cannot start at trace index 0
-- (its granule would start at `base − 24`), so `CT` alone takes 4 trace
-- words; with the header before the trace region it takes 2.
#guard strideOf {} (.prod .int W2) == some (4, 0) && strideOf {} (.prod W2 .int) == some (4, 0) &&
  strideOf {} (.prod P CT) == some (0, 4) && strideOf {} CT == some (0, 4) &&
  strideOf { headerBeforeTrace := true } CT == some (0, 2) &&
  placeWords {} CT 0 0 == some [(true, 1), (true, 2)]

-- Without pairs `place` leaves no gap and agrees with `slots` (whatever the
-- start indices and the placement), and `strideOf` with `regOf`.
#guard placements.all fun o => fragTypes.all fun t =>
  (List.range 3).all fun s => (List.range 3).all fun r =>
    placeWords o t s r == slots t s r && strideOf o t == regOf t

/-- The trace indices of an object of `len` elements of type `t` (header
counts `Obj.counts`) that no unit uses: its trace fillers. -/
def traceFillers (o : ObjLayout) (t : Ty) (len : Nat) : Option (List Nat) := do
  let (n, m) ← counts o t
  let used ← (List.range len).flatMapM fun k => placeWords o t (k * n) (k * m)
  pure ((List.range (len * m)).filter fun j => !used.contains (true, j))

-- **The size formula covers the gaps.** For an object of `len ≤ 4` elements
-- with the header's counts `(n, m) = counts`, every word of every element
-- lies in its region of the `1 + len·(n + m)` words (scalar index `< len·n`,
-- trace index `< len·m`), no two elements share a word, and the words no
-- unit uses are exactly the gaps: `len·(n + m)` minus the elements' words.
#guard placements.all fun o => (pairTypes ++ fragTypes ++ sumTypes).all fun t =>
  match counts o t with
  | none => false
  | some (n, m) => (List.range 5).all fun len =>
      match (List.range len).flatMapM fun k => placeWords o t (k * n) (k * m) with
      | none => false
      | some ws =>
          ws.all (fun (tr, i) => if tr then i < len * m else i < len * n) &&
          ws.eraseDups.length == ws.length &&
          match (placeWords o t 0 0).map List.length, traceFillers o t len with
          | some w, some tf =>
              ws.length == len * w &&
              len * (n + m) - ws.length ==
                tf.length + ((List.range (len * n)).filter fun i => !ws.contains (false, i)).length
          | _, _ => false

-- The trace fillers lie inside the object (born null in the zero-filled
-- arena; no store targets them, since stores go to the words of units).
-- `CT` with the header at `base − 8` has trace fillers 0 and 3 in every
-- element; with the header before the trace region it has none.
#guard traceFillers {} CT 2 == some [0, 3, 4, 7] &&
  traceFillers { headerBeforeTrace := true } CT 2 == some [] &&
  placements.all fun o => fragTypes.all fun t => traceFillers o t 3 == some []

-- The allocator's gap makes the base `c + 8·(gap + M + 1)` a multiple of 16,
-- for every 8-aligned cursor and trace size.
#guard (List.range 8).all fun c => (List.range 6).all fun M =>
  (8 * c + 8 * (allocGap (8 * c) M + M + 1)) % 16 == 0 && allocGap (8 * c) M ≤ 1

/-! ## Headers -/

#guard wellFormed ({} : ObjLayout)

#guard (header0 {} .array 3 2).map (fun h => decode {} (h + 5 * 2 ^ lenShift {})) == some (1, 0, 3, 2, 5)

#guard header0 {} .obj (2 ^ 14) 0 == none

-- The self-identifying header (`Scc/LAYOUT.md` §2): tag `111`, kind at bit 3.  The TCB's header
-- (pinned, `n = 13`) and `hello1`'s array of one-scalar elements.
#guard header0 {} .pinned 13 0 == some 3359 && header0 {} .array 1 0 == some 271 &&
  header0 {} .obj 0 1 == some (7 + 2 ^ 22) && header0 {} .box 1 1 == some (7 + 16 + 2 ^ 8 + 2 ^ 22)
#guard [HeaderKind.obj, .array, .box, .pinned].all fun k =>
  (header0 {} k 3 2).all fun h => isHeader {} h && h % 8 == 7 && (decode {} h).1 == k.code
-- Arrays of zero-width elements are refused; an object of none is not (its length is 1).
#guard header0 {} .array 0 0 == none && header0 {} .obj 0 0 == some 7 &&
  isHeader {} (7 + 1 * 2 ^ lenShift {})
-- Trace words fail the test: 0, 8-aligned addresses, a niche slot of at most 6, an arm index.
#guard !isHeader {} 0 && !isHeader {} 0x7fff0008 && !isHeader {} (0x7fff0000 + 6) &&
  !isHeader {} 255 && !isHeader {} 7 && isHeader {} 0x107 && !isHeader {} 0x106
-- The old encoding's TCB header (kind in the low bits) is not a header under the new one.
#guard !isHeader {} 3331 && isHeader {} 3359

-- Niche sums: at most `nicheArmsMax` arms (a payload-free arm's word is its index).
def units : Nat → Ty
  | 0 => .unit
  | k + 1 => .sum .unit (units k)
#guard sumArms (units 254) == 255 && (units 254).tier == .niche && bigNiche (units 254) == none &&
  (reg (units 254)).isSome
#guard sumArms (units 255) == 256 && (units 255).tier == .niche &&
  bigNiche (units 255) == some 256 && reg (units 255) == none &&
  bigNiche (.prod .int (units 255)) == some 256


-- The kernel reduces the layout of a sum (`regE` is structural: a certificate's `frames_eq` and
-- `ir_eq` run the lowering in the kernel, and the lowering lays sums out through `slots`).
example : slots (.sum .int .unit) 0 0 = some [(false, 0), (false, 1)] := by decide
example : slots (.sum (.ptr .pub .int) .unit) 0 0 = some [(true, 0)] := by decide
example : slots (.sum .int (.ptr .pub .int)) 0 0 = some [(false, 0), (true, 0), (false, 1)] := by decide
example : slots (.sum (.loc .pub .int) .int) 0 0 = some [(false, 0), (true, 0), (false, 1)] := by decide
example : regE (.sum .unit (.sum (.ptr .pub .int) .unit)) = some (0, 1, 0) := by decide

/-! ## Mixed locatives (the kind split) and the sums that hold them

A locative to a mixed pointee (scalar and trace words; an array's element decides) is
`(base, sOff, tOff)`: `(2, 1, 2)`; every other locative stays `(1, 1, 1)`.  A niche sum with such
an arm has two offset words (`n = 2`), a wide sum with such a payload three scalar words
(`n = 3`). -/

/-- A record with a scalar and a trace word, and locatives to it. -/
def R : Ty := .prod .int P
def LM : Ty := .loc .pub R

#guard regE LM == some (2, 1, 2) && locMixed .pub R
#guard slots LM 0 0 == some [(true, 0), (false, 0), (false, 1)]
#guard regE (.loc .pub (.array (.lit 3) R)) == some (2, 1, 2)
-- scalar-only, trace-only and empty pointees, scalar arrays, and device memory keep two words
#guard regE L == some (1, 1, 1) && !locMixed .pub .int
#guard regE (.loc .pub P) == some (1, 1, 1)
#guard regE (.loc .pub .unit) == some (1, 1, 1)
#guard regE (.loc .pub (.array (.lit 3) .int)) == some (1, 1, 1)
#guard regE (.loc .dev (.prod .int .int)) == some (1, 1, 1)
-- the width law: one model word, two extra target words
#guard LM.rawWords == some 1
-- `place`: three single-word units, no pair
#guard placeWords {} LM 0 0 == slots LM 0 0
#guard counts {} (.prod LM .int) == some (3, 1)
-- a niche sum with a mixed `Loc` arm, and a wide sum with a mixed `Loc` payload
#guard regE (.sum LM .unit) == some (2, 1, 2)
#guard slots (.sum LM .unit) 0 0 == some [(true, 0), (false, 0), (false, 1)]
#guard regE (.sum LM .int) == some (3, 1, 2)
#guard slots (.sum LM .int) 0 0 == some [(false, 0), (true, 0), (false, 1), (false, 2)]
-- the narrower `Loc` arm beside a mixed one: the sum takes the widest
#guard slots (.sum LM (.sum L .unit)) 0 0 == some [(true, 0), (false, 0), (false, 1)]
-- a mixed locative is a mixed unit (refused in shared cells), as every locative
#guard inlineMixed LM && inlineMixed (.sum LM .unit)
-- the kind is the array element's under any refinements and packages of the pointee (`regP`)
#guard locMixed .pub (.refine (.array (.lit 3) R) (.ini (.lit 3)))
#guard locMixed .pub (.refine (.refine (.array (.lit 3) R) (.ini (.lit 3))) (.ini (.lit 2)))
#guard locMixed .pub (.iex (.array (.var 0) R))
#guard locMixed .pub (.tex {} (.array (.lit 3) R))
#guard locMixed .pub (.iex (.refine (.array (.var 0) R) (.ini (.var 0))))
#guard !locMixed .pub (.iex (.array (.var 0) .int)) && !locMixed .pub (.refine (.refine (.array (.lit 3) .int)
  (.ini (.lit 3))) (.ini (.lit 2)))
#guard regE (.loc .pub (.iex (.array (.var 0) R))) == some (2, 1, 2)
#guard slots (.loc .pub (.iex (.array (.var 0) R))) 0 0 == some [(true, 0), (false, 0), (false, 1)]
-- a pointee that is no array keeps its own kind under the same wrappers
#guard locMixed .pub (.iex R) && !locMixed .pub (.iex .int)
example : slots LM 0 0 = some [(true, 0), (false, 0), (false, 1)] := by decide
example : slots (.sum LM .int) 0 0 = some [(false, 0), (true, 0), (false, 1), (false, 2)] := by decide

end Scc.Test.LayoutTest
