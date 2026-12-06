import Scc.IR.Core

/-!
# Symbolic values for the back-end checker (untrusted)

The value domain of the reflective block checker (`Scc.Be.Check`): symbolic 64-bit words
over the entry values of machine locations (`atom`), the values of a block's memory events
(`ld`) and call results (`res`), built by smart constructors that keep every node in a normal
form, and **hash-consed**: a node is interned in a table (`Tab`) and denoted by its index, so
two values are equal exactly when their indices are (for the normal forms below), and a
comparison costs one `Nat` equality whatever the size of the term.

Normal forms (the invariants the smart constructors keep):

* Linear part: `lin c ts` is `c + Σ k·x` mod 2^64 with `ts` sorted by node index, no zero
  coefficient, no linear node as an atom.  `lin 0 [(x, 1)]` is `x` itself; a constant is
  `lin c []`.  Addition, subtraction, negation, `not` (`-1 - x`), multiplication by a constant
  and `shl` by a constant are linear.
* Extension: `ext false w x` is the low `w` bits; it is pushed through bitwise operations and
  `ite`, and absorbed by narrower extensions and loads (`ld i w'` with `w' ≤ w`);
  `and x (2^w - 1)` is `ext false w x`.
* Selects: `ite c t f` has a positive condition (`eq`, `ult`, `slt`, positive `carry`);
  `ite c t t` is `t`.
* Conditions: `cmp c a b` with `c` one of `eq ne ult ule slt sle` (the others swap their
  arguments), `eq`/`ne` with sorted arguments; constant comparisons fold.

Everything is structural recursion over lists or a fixed depth, so that `decide +kernel` can
evaluate it.  Immediates are `Nat`.
-/

namespace Scc.Be

/-- 2^64. -/
def M64 : Nat := 18446744073709551616
/-- 2^64 - 1. -/
def Ones : Nat := 18446744073709551615

/-! ## A trie keyed by `Nat` (fixed depth, least significant bit first) -/

inductive Trie (α : Type) where
  | nil
  | node (v : Option α) (l r : Trie α)
  deriving Inhabited

/-- The depth bound of the tables: keys below 2^`depth` (a key's path is its binary digits,
least significant first, ending where the rest is 0). -/
def depth : Nat := 24

def Trie.get? {α : Type} : Nat → Trie α → Nat → Option α
  | _, .nil, _ => none
  | 0, .node v _ _, _ => v
  | d + 1, .node v l r, k =>
    if k == 0 then v else if k % 2 == 0 then get? d l (k / 2) else get? d r (k / 2)

def Trie.set {α : Type} : Nat → Trie α → Nat → α → Trie α
  | 0, .nil, _, x => .node (some x) .nil .nil
  | 0, .node _ l r, _, x => .node (some x) l r
  | d + 1, .nil, k, x =>
    if k == 0 then .node (some x) .nil .nil
    else if k % 2 == 0 then .node none (set d .nil (k / 2) x) .nil
    else .node none .nil (set d .nil (k / 2) x)
  | d + 1, .node v l r, k, x =>
    if k == 0 then .node (some x) l r
    else if k % 2 == 0 then .node v (set d l (k / 2) x) r
    else .node v l (set d r (k / 2) x)

/-- A map from `Nat` keys to values: a trie on `key % hashPrime`, with buckets. -/
def hashPrime : Nat := 1021

abbrev NMap (β : Type) := Trie (List (Nat × β))

def NMap.get? {β : Type} (m : NMap β) (x : Nat) : Option β :=
  let rec go : List (Nat × β) → Option β
    | [] => none
    | (a, b) :: r => if a == x then some b else go r
  go ((Trie.get? depth m (x % hashPrime)).getD [])

def NMap.set {β : Type} (m : NMap β) (x : Nat) (v : β) : NMap β :=
  let h := x % hashPrime
  let b := (Trie.get? depth m h).getD []
  Trie.set depth m h ((x, v) :: b.filter (·.1 != x))

def NMap.ofList {β : Type} (l : List (Nat × β)) : NMap β := l.foldl (fun m (a, b) => m.set a b) .nil

/-! ## Nodes -/

/-- Uninterpreted binary operations (`Node.bop`); the first five are commutative. -/
def opAnd : Nat := 0
def opOr : Nat := 1
def opXor : Nat := 2
def opMul : Nat := 3
def opUmulh : Nat := 4
def opShl : Nat := 5
def opLshr : Nat := 6
def opAshr : Nat := 7

/-- Uninterpreted unary operations (`Node.uop`). -/
def opCtz : Nat := 0
def opPopcnt : Nat := 1

/-- Comparison codes of `Node.cmp`: `eq ne ult ule slt sle`. -/
def cEq : Nat := 0
def cNe : Nat := 1
def cUlt : Nat := 2
def cUle : Nat := 3
def cSlt : Nat := 4
def cSle : Nat := 5

inductive Node where
  /-- The entry value of a location (`Scc.Be.Loc.code`) or a special atom. -/
  | atom (a : Nat)
  /-- The value of the block's event `i` (a load or a read-modify-write), `w` bits
  zero-extended. -/
  | ld (i w : Nat)
  /-- Result `k` of the block's event `i` (a call or a system call), or a word it clobbered. -/
  | res (i k : Nat)
  /-- `c + Σ k·x` mod 2^64. -/
  | lin (c : Nat) (ts : List (Nat × Nat))
  | bop (o a b : Nat)
  /-- Right shifts by a constant (`o` = `opLshr`, `opAshr`), `0 < s < 64`. -/
  | sh (o a s : Nat)
  | uop (o a : Nat)
  /-- The low `w` bits of `a`, zero- or sign-extended (`w` = 8, 16, 32). -/
  | ext (sg : Bool) (w a : Nat)
  | ite (c a b : Nat)
  /-- The address of a symbol (its key, `Scc.Be.key`). -/
  | sym (k : Nat)
  /-- Conditions. -/
  | cmp (c a b : Nat)
  | carry (pos : Bool) (a b : Nat)
  | cconst (b : Bool)
  deriving DecidableEq, Repr, Inhabited

def mix (h x : Nat) : Nat := (h * 1000003 + x) % 4294967291

def Node.hash : Node → Nat
  | .atom a => mix 1 a
  | .ld i w => mix (mix 2 i) w
  | .res i k => mix (mix 3 i) k
  | .lin c ts => ts.foldl (fun h p => mix (mix h p.1) p.2) (mix 4 c)
  | .bop o a b => mix (mix (mix 5 o) a) b
  | .sh o a s => mix (mix (mix 6 o) a) s
  | .uop o a => mix (mix 7 o) a
  | .ext sg w a => mix (mix (mix 8 (if sg then 1 else 0)) w) a
  | .ite c a b => mix (mix (mix 9 c) a) b
  | .sym k => mix 10 k
  | .cmp c a b => mix (mix (mix 11 c) a) b
  | .carry p a b => mix (mix (mix 12 (if p then 1 else 0)) a) b
  | .cconst b => mix 13 (if b then 1 else 0)

/-- The hash-consing table: nodes by index, and indices by node (buckets by hash). -/
structure Tab where
  n : Nat := 0
  byId : Trie Node := .nil
  byHash : Trie (List (Node × Nat)) := .nil
  deriving Inhabited

def lookupNode : List (Node × Nat) → Node → Option Nat
  | [], _ => none
  | (y, i) :: r, x => if x == y then some i else lookupNode r x

/-- Buckets of the hash table. -/
def hashBuckets : Nat := 4093

def Tab.get (t : Tab) (i : Nat) : Node := (t.byId.get? depth i).getD (.atom 0)

def Tab.intern (t : Tab) (x : Node) : Tab × Nat :=
  let h := x.hash % hashBuckets
  let b := (t.byHash.get? depth h).getD []
  match lookupNode b x with
  | some i => (t, i)
  | none => ({ n := t.n + 1, byId := t.byId.set depth t.n x,
               byHash := t.byHash.set depth h ((x, t.n) :: b) }, t.n)

abbrev TM := StateM Tab

/-! ### Values

A value is a `Nat` with a tag in its two low bits: `4c` the constant `c`, `4a + 1` the atom
`a`, `4i + 2` the table's node `i`, `4e + 3` a leaf node coded in `e` (`ld`, `res`,
`cconst`). Constants, atoms and leaves need no table operation; the table never holds them,
so equal normal forms are equal values. -/

def leafCode : Node → Option Nat
  | .ld i w => if w < 128 then some ((i * 128 + w) * 4) else none
  | .res i k => if k < 128 then some ((i * 128 + k) * 4 + 1) else none
  | .cconst b => some ((if b then 1 else 0) * 4 + 2)
  | _ => none

def leafOf (e : Nat) : Node :=
  let x := (e / 4) % 128
  let i := e / 512
  match e % 4 with
  | 0 => .ld i x
  | 1 => .res i x
  | _ => .cconst (x == 1)

def node (v : Nat) : TM Node := do
  match v % 4 with
  | 0 => return .lin (v / 4) []
  | 1 => return .atom (v / 4)
  | 2 => return (← get).get (v / 4)
  | _ => return leafOf (v / 4)

def intern (x : Node) : TM Nat :=
  match x with
  | .lin c [] => pure (4 * c)
  | .atom a => pure (4 * a + 1)
  | x => match leafCode x with
    | some e => pure (4 * e + 3)
    | none => modifyGet fun t => let (t', i) := t.intern x; (4 * i + 2, t')

/-! ## Linear forms -/

/-- Insert `k·x` into a sorted linear form. -/
def insTerm (x k : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => if k % M64 == 0 then [] else [(x, k % M64)]
  | (y, j) :: r =>
    if x == y then (let s := (k + j) % M64; if s == 0 then r else (y, s) :: r)
    else if x < y then (if k % M64 == 0 then (y, j) :: r else (x, k % M64) :: (y, j) :: r)
    else (y, j) :: insTerm x k r

def addTerms (a : List (Nat × Nat)) : List (Nat × Nat) → List (Nat × Nat)
  | [] => a
  | (x, k) :: r => addTerms (insTerm x k a) r

def scaleTerms (m : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (x, k) :: r => let j := (k * m) % M64; if j == 0 then scaleTerms m r else (x, j) :: scaleTerms m r

/-- Coefficients mod 2^w (for the low `w` bits of a linear form). -/
def modTerms (p : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => []
  | (x, k) :: r => let j := k % p; if j == 0 then modTerms p r else (x, j) :: modTerms p r

def linOf (i : Nat) : TM (Nat × List (Nat × Nat)) := do
  if i % 4 == 0 then return (i / 4, [])
  if i % 4 != 2 then return (0, [(i, 1)])
  match ← node i with
  | .lin c ts => return (c, ts)
  | _ => return (0, [(i, 1)])

def mkLin (c : Nat) (ts : List (Nat × Nat)) : TM Nat :=
  match c % M64, ts with
  | 0, [(x, 1)] => pure x
  | c, ts => intern (.lin c ts)

def k (n : Nat) : TM Nat := pure (4 * (n % M64))

def constOf? (i : Nat) : TM (Option Nat) :=
  pure (if i % 4 == 0 then some (i / 4) else none)

def add (a b : Nat) : TM Nat := do
  let (c, s) ← linOf a
  let (d, t) ← linOf b
  mkLin (c + d) (addTerms s t)

def mulk (a m : Nat) : TM Nat := do
  let (c, s) ← linOf a
  mkLin (c * m) (scaleTerms m s)

def neg (a : Nat) : TM Nat := mulk a Ones

def sub (a b : Nat) : TM Nat := do add a (← neg b)

def notv (a : Nat) : TM Nat := do
  let (c, s) ← linOf a
  mkLin (Ones + c * Ones) (scaleTerms Ones s)

def addk (a n : Nat) : TM Nat := do add a (← k n)

/-! ## Extensions and bitwise operations -/

def pow2 (w : Nat) : Nat := 2 ^ w

/-- Sign-extend the low `w` bits of `n` to 64 bits. -/
def sext (w n : Nat) : Nat :=
  let m := n % pow2 w
  if m < pow2 (w - 1) then m else (M64 - pow2 w + m) % M64

def sortPair (a b : Nat) : Nat × Nat := if a ≤ b then (a, b) else (b, a)

def isAndMask (n : Nat) : Option Nat :=
  if n == 255 then some 8 else if n == 65535 then some 16 else if n == 4294967295 then some 32
  else none

/-! The smart constructors below are separate (not mutual) definitions: the kernel unfolds a
definition by instantiating its whole body, and a mutual block compiles to one large body that
every call would unfold. -/

/-- `ite c t e` with a positive condition. -/
def ite (c t e : Nat) : TM Nat := do
  if t == e then return t
  match ← node c with
  | .cconst true => return t
  | .cconst false => return e
  | .cmp cc x y =>
    if cc == cNe then intern (.ite (← intern (.cmp cEq x y)) e t)
    else if cc == cUle then intern (.ite (← intern (.cmp cUlt y x)) e t)
    else if cc == cSle then intern (.ite (← intern (.cmp cSlt y x)) e t)
    else intern (.ite c t e)
  | .carry false x y => intern (.ite (← intern (.carry true x y)) e t)
  | _ => intern (.ite c t e)

/-- An uninterpreted bitwise node, arguments sorted. -/
def bitNode (o a b : Nat) : TM Nat := let (x, y) := sortPair a b; intern (.bop o x y)

/-- `and`, `or`, `xor` with constant folding (no mask idiom). -/
def bitBase (o a b : Nat) : TM Nat := do
  match ← constOf? a, ← constOf? b with
  | some x, some y => k (if o == opAnd then x &&& y else if o == opOr then x ||| y else x ^^^ y)
  | some n, none | none, some n =>
    let v := if (← constOf? a).isSome then b else a
    if o == opAnd then
      if n == 0 then k 0 else if n == Ones then return v else bitNode o v (4 * n)
    else if o == opOr then
      if n == 0 then return v else if n == Ones then k Ones else bitNode o v (4 * n)
    else
      if n == 0 then return v else if n == Ones then notv v else bitNode o v (4 * n)
  | none, none => if a == b then (if o == opXor then k 0 else return a) else bitNode o a b

/-- `ext sg w a` (`w` = 8, 16, 32; 64 is the identity), with the rules of the module
docstring. The fuel bounds the descent through bitwise nodes and `ite`. -/
def extF : Nat → Bool → Nat → Nat → TM Nat
  | 0, sg, w, a => intern (.ext sg w a)
  | f + 1, sg, w, a => do
    if w ≥ 64 then return a
    match ← node a with
    | .lin c [] => k (if sg then sext w c else c % pow2 w)
    | .lin c ts =>
      if sg then intern (.ext true w a)
      else
        let ts' := modTerms (pow2 w) ts
        let c' := c % pow2 w
        if ts' == ts && c' == c then intern (.ext false w a)
        else do let a' ← mkLin c' ts'; extF f false w a'
    | .ext sg' w' x =>
      if !sg then
        if w ≤ w' then extF f false w x
        else if !sg' then return a
        else intern (.ext false w a)
      else
        if w ≤ w' then extF f true w x
        else return a
    | .ld _ w' => if !sg && w' ≤ w then return a
                  else if sg && w' < w then return a
                  else intern (.ext sg w a)
    | .ite c t e =>
      if sg then intern (.ext true w a)
      else do let t' ← extF f false w t; let e' ← extF f false w e; ite c t' e'
    | .bop o x y =>
      if !sg && (o == opAnd || o == opOr || o == opXor) then do
        let x' ← extF f false w x; let y' ← extF f false w y; bitBase o x' y'
      else intern (.ext sg w a)
    | .cmp .. | .carry .. | .cconst _ => return a
    | _ => intern (.ext sg w a)

def fuel : Nat := 64

def ext (sg : Bool) (w a : Nat) : TM Nat := extF fuel sg w a

/-- `and`, `or`, `xor`; `and` with `2^w - 1` (w = 8, 16, 32) is the zero extension. -/
def bit (o a b : Nat) : TM Nat := do
  if o == opAnd then
    let m := match ← constOf? a, ← constOf? b with
      | some x, none => (isAndMask x).map fun w => (w, b)
      | none, some y => (isAndMask y).map fun w => (w, a)
      | _, _ => none
    match m with
    | some (w, v) => ext false w v
    | none => bitBase o a b
  else bitBase o a b

def band (a b : Nat) : TM Nat := bit opAnd a b
def bor (a b : Nat) : TM Nat := bit opOr a b
def bxor (a b : Nat) : TM Nat := bit opXor a b

/-! ## Multiplication and shifts -/

def mulv (a b : Nat) : TM Nat := do
  match ← constOf? a, ← constOf? b with
  | some x, _ => mulk b x
  | _, some y => mulk a y
  | none, none => let (x, y) := sortPair a b; intern (.bop opMul x y)

def umulh (a b : Nat) : TM Nat := do
  match ← constOf? a, ← constOf? b with
  | some x, some y => k (x * y / M64)
  | _, _ => let (x, y) := sortPair a b; intern (.bop opUmulh x y)

def shlk (a s : Nat) : TM Nat := mulk a (pow2 (s % 64))

def lshrk (a s : Nat) : TM Nat := do
  let s := s % 64
  if s == 0 then return a
  match ← constOf? a with
  | some x => k (x / pow2 s)
  | none => intern (.sh opLshr a s)

def ashrk (a s : Nat) : TM Nat := do
  let s := s % 64
  if s == 0 then return a
  match ← constOf? a with
  | some x =>
    let q := x / pow2 s
    k (if x < pow2 63 then q else q + (M64 - pow2 (64 - s)))
  | none => intern (.sh opAshr a s)

/-- Shift by a value (amount mod 64). -/
def shv (o a b : Nat) : TM Nat := do
  match ← constOf? b with
  | some s => if o == opShl then shlk a s else if o == opLshr then lshrk a s else ashrk a s
  | none => intern (.bop o a b)

def uop (o a : Nat) : TM Nat := intern (.uop o a)

/-! ## Conditions -/

def ctrue : TM Nat := intern (.cconst true)
def cfalse : TM Nat := intern (.cconst false)

/-- Unsigned/signed comparison of constants. -/
def cmpConst (c x y : Nat) : Bool :=
  let sx : Int := if x < pow2 63 then x else (x : Int) - M64
  let sy : Int := if y < pow2 63 then y else (y : Int) - M64
  if c == cEq then x == y else if c == cNe then x != y
  else if c == cUlt then x < y else if c == cUle then x ≤ y
  else if c == cSlt then decide (sx < sy) else decide (sx ≤ sy)

/-- A canonical comparison (`c` one of `cEq … cSle`). -/
def cmpN (c a b : Nat) : TM Nat := do
  match ← constOf? a, ← constOf? b with
  | some x, some y => intern (.cconst (cmpConst c x y))
  | _, _ =>
    if c == cEq || c == cNe then
      if a == b then intern (.cconst (c == cEq))
      else let (x, y) := sortPair a b; intern (.cmp c x y)
    else if a == b then intern (.cconst (c == cUle || c == cSle))
    else intern (.cmp c a b)

/-- An IR comparison `a c b`. -/
def cmp (c : IR.Cond) (a b : Nat) : TM Nat :=
  match c with
  | .eq => cmpN cEq a b | .ne => cmpN cNe a b
  | .ult => cmpN cUlt a b | .ule => cmpN cUle a b
  | .ugt => cmpN cUlt b a | .uge => cmpN cUle b a
  | .slt => cmpN cSlt a b | .sle => cmpN cSle a b
  | .sgt => cmpN cSlt b a | .sge => cmpN cSle b a

/-- The carry out of `a + b`. -/
def carry (pos : Bool) (a b : Nat) : TM Nat := do
  match ← constOf? a, ← constOf? b with
  | some x, some y => intern (.cconst ((x + y ≥ M64) == pos))
  | some 0, _ | _, some 0 => intern (.cconst (!pos))
  | _, _ => let (x, y) := sortPair a b; intern (.carry pos x y)

/-- The negation of a condition. -/
def negC (c : Nat) : TM Nat := do
  match ← node c with
  | .cconst b => intern (.cconst (!b))
  | .cmp cc x y =>
    if cc == cEq then intern (.cmp cNe x y)
    else if cc == cNe then intern (.cmp cEq x y)
    else if cc == cUlt then intern (.cmp cUle y x)
    else if cc == cUle then intern (.cmp cUlt y x)
    else if cc == cSlt then intern (.cmp cSle y x)
    else intern (.cmp cSlt y x)
  | .carry p x y => intern (.carry (!p) x y)
  | _ => intern (.cconst false)

/-- Whether node `c` is a constant condition. -/
def condConst? (c : Nat) : TM (Option Bool) := do
  if c % 4 != 3 then return none
  match ← node c with
  | .cconst b => return some b
  | _ => return none

/-! ## Keys of strings

String comparisons are slow in the kernel (each literal is expanded and UTF-8 encoded); a
register, label or symbol name is turned into a `Nat` once (injective: base-257 digits of its
bytes, each digit ≥ 1) and compared as a number afterwards. -/

def key (s : String) : Nat := s.toUTF8.data.toList.foldl (fun n b => n * 257 + b.toNat + 1) 0

/-! ## Special atoms and location codes -/

/-- The frame base: `%rbp` in a function body (the address of the saved `%rbp`). -/
def aFB : Nat := 16
/-- The caller's `%rbp` (saved at frame offset 0). -/
def aCallerFp : Nat := 17
/-- The return address (frame offset 8). -/
def aRet : Nat := 18
/-- The thread's stack limit (`%fs:8`, read by the prologue check). -/
def aStkLim : Nat := 19
/-- The thread pointer (`%fs:0`). -/
def aTp : Nat := 20

/-- The code of a frame word at offset `o` from the frame base (zigzag, above 64). -/
def slotCode (o : Int) : Nat := 64 + (if o ≥ 0 then 2 * o.toNat else 2 * (-o).toNat - 1)

end Scc.Be
