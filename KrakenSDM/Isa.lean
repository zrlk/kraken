module

public import Std.Data.ExtHashMap

/-!
# The ISA language's values and effects

Hand-written Lean for the parts of Intel's ISA Specification Language that the spec does not
define in its own terms: bitvectors whose width is a runtime value, the standard-library functions
(published as signatures only), and the effects of a spec function (`UNSPECIFIED`, exceptions,
assertion failures). Everything here is trusted; see `TRUST.md`.

Widths are runtime values because spec code computes them (`Bits(operand_size)`), and Lean will
not identify a type `BitVec (15 - 0 + 1).toNat` with `BitVec 16` during elaboration. Proofs fix the
width per instruction form, after which `Bits` reduces to `BitVec`.
-/

@[expose] public section

namespace KrakenSDM

/-- A bitvector together with its width. -/
structure Bits where
  w : Nat
  v : BitVec w
  deriving DecidableEq

instance : Inhabited Bits := ⟨⟨0, 0⟩⟩

/-! ## Width checks

The spec language rejects operations on bitvectors of different widths, slices outside a value,
and division by zero or of negative numbers. The definitions below are total, so that proofs need
not carry width side conditions (the operands of every operation a proof reaches have literal
widths, and a mismatch there would be visible in the statement). Compiled and interpreted code,
which is what the differential tests and `#eval` run, checks instead: `checked` is implemented by
`checkedImpl`, which panics. Run with `LEAN_ABORT_ON_PANIC=1` to make a mismatch fatal. -/

def checkedImpl {α} (ok : Bool) (what : String) (r : α) : α :=
  if ok then r else
    have : Inhabited α := ⟨r⟩
    panic! s!"KrakenSDM: {what}"

/-- `r`, after checking `ok` in executable code. -/
@[implemented_by checkedImpl]
def checked {α} (_ok : Bool) (_what : String) (r : α) : α := r

@[simp] theorem checked_eq {α} (ok : Bool) (what : String) (r : α) : checked ok what r = r := rfl

namespace Bits

def same (op : String) (a b : Bits) (r : Bits) : Bits :=
  checked (a.w == b.w) s!"width mismatch in {op}: {a.w} and {b.w}" r

instance : HAdd Bits Bits Bits := ⟨fun a b => same "+" a b ⟨a.w, a.v + b.v.setWidth a.w⟩⟩
instance : HSub Bits Bits Bits := ⟨fun a b => same "-" a b ⟨a.w, a.v - b.v.setWidth a.w⟩⟩
instance : HAdd Bits Int Bits := ⟨fun a b => ⟨a.w, a.v + BitVec.ofInt a.w b⟩⟩
instance : HAdd Int Bits Bits := ⟨fun a b => ⟨b.w, BitVec.ofInt b.w a + b.v⟩⟩
instance : HSub Bits Int Bits := ⟨fun a b => ⟨a.w, a.v - BitVec.ofInt a.w b⟩⟩
instance : HMul Bits Int Bits := ⟨fun a b => ⟨a.w, a.v * BitVec.ofInt a.w b⟩⟩
/-- `x ++ y`, with `x` as the most significant part. -/
instance : HAppend Bits Bits Bits := ⟨fun a b => ⟨a.w + b.w, a.v ++ b.v⟩⟩

def and (a b : Bits) : Bits := same "and" a b ⟨a.w, a.v &&& b.v.setWidth a.w⟩
def or (a b : Bits) : Bits := same "or" a b ⟨a.w, a.v ||| b.v.setWidth a.w⟩
def xor (a b : Bits) : Bits := same "xor" a b ⟨a.w, a.v ^^^ b.v.setWidth a.w⟩

end Bits

/-- Bit slices `x[lo +: w]` of bitvectors and of integers (in two's complement). -/
class Sliceable (α : Type) where
  slice : α → Int → Int → Bits

instance : Sliceable Bits := ⟨fun x lo w =>
  checked (0 ≤ lo && 0 ≤ w && lo + w ≤ x.w) s!"slice [{lo} +: {w}] of a {x.w}-bit value"
    ⟨w.toNat, (x.v >>> lo.toNat).setWidth w.toNat⟩⟩
instance : Sliceable Int := ⟨fun x lo w => ⟨w.toNat, BitVec.ofInt w.toNat (x >>> lo.toNat)⟩⟩

/-- `and`, `or`, `xor` and `not`, which apply to both `Boolean` and `Bits`. -/
class Logic (α : Type) where
  and : α → α → α
  or : α → α → α
  xor : α → α → α
  not : α → α

instance : Logic Bool := ⟨(· && ·), (· || ·), Bool.xor, (! ·)⟩
instance : Logic Bits := ⟨Bits.and, Bits.or, Bits.xor, fun a => ⟨a.w, ~~~a.v⟩⟩

/-- `==` and `!=`. Comparing bitvectors of different widths is a width error. -/
class IsaEq (α : Type) where
  eq : α → α → Bool

instance (priority := low) {α} [DecidableEq α] : IsaEq α := ⟨fun a b => decide (a = b)⟩
instance : IsaEq Bits :=
  ⟨fun a b => checked (a.w == b.w) s!"width mismatch in ==: {a.w} and {b.w}" (decide (a = b))⟩

/-- What a spec function can do besides return a value. -/
inductive Outcome (α : Type) where
  | ok (a : α)
  /-- An architectural exception with the given vector. -/
  | exc (vector : Int)
  /-- A failure of the spec itself: a failed `assert`, a `case` with no matching arm,
  `Std::Unreachable`, or a construct the environment does not model. -/
  | fail (msg : String)
  /-- `UNSPECIFIED : Bits(w)`: any value. -/
  | choose (w : Nat) (k : BitVec w → Outcome α)

namespace Outcome

def bind {α β} : Outcome α → (α → Outcome β) → Outcome β
  | .ok a, f => f a
  | .exc v, _ => .exc v
  | .fail m, _ => .fail m
  | .choose w k, f => .choose w (fun x => (k x).bind f)

instance : Monad Outcome where
  pure := .ok
  bind := bind

/-- Every behaviour is a normal return satisfying `P`: no exception, no spec failure, whatever
values `UNSPECIFIED` takes. -/
def All {α} (P : α → Prop) : Outcome α → Prop
  | .ok a => P a
  | .exc _ => False
  | .fail _ => False
  | .choose _ k => ∀ x, (k x).All P

/-- Run with `pick` supplying the value of each `UNSPECIFIED`. -/
def eval {α} (pick : (w : Nat) → BitVec w) : Outcome α → Except String α
  | .ok a => .ok a
  | .exc v => .error s!"exception {v}"
  | .fail m => .error m
  | .choose w k => (k (pick w)).eval pick

end Outcome

namespace Isa

def bv (w v : Nat) : Bits := ⟨w, BitVec.ofNat w v⟩

/-- Match against a bitmask literal such as `01xx` (most significant digit first). -/
def matchMask (x : Bits) (mask : String) : Bool :=
  let digits := mask.toList.reverse
  digits.length == x.w &&
    (digits.zipIdx.all fun (c, i) => c == 'x' || x.v.getLsbD i == (c == '1'))

def setSlice (x : Bits) (lo w : Int) (v : Bits) : Bits :=
  checked (0 ≤ lo && v.w == w && lo + w ≤ x.w)
    s!"assignment of a {v.w}-bit value to slice [{lo} +: {w}] of a {x.w}-bit value" <|
  let mask : BitVec x.w := (BitVec.allOnes w.toNat).setWidth x.w <<< lo.toNat
  ⟨x.w, (x.v &&& ~~~mask) ||| ((v.v.setWidth w.toNat).setWidth x.w <<< lo.toNat)⟩

/-- `for i := a to b`: the integers from `a` to `b` inclusive, empty when `a > b`. -/
def intRange (a b : Int) : List Int :=
  (List.range (b - a + 1).toNat).map (fun (i : Nat) => a + (i : Int))

/-- The most iterations a `repeat` loop runs; one that has not ended by then is a model failure,
so proofs must show it ends sooner. The only `repeat` in scope, `Decode_Legacy_Prefixes`, fetches
one byte per iteration, and `Mem_Fetch` faults on the 16th byte of an instruction. -/
def repeatFuel : Nat := 16

def pow (a b : Int) : Int := checked (0 ≤ b) s!"negative exponent {b}" (a ^ b.toNat)

def unspec (w : Int) : Outcome Bits := .choose w.toNat (fun x => .ok ⟨w.toNat, x⟩)
def unspecBool : Outcome Bool := .choose 1 (fun x => .ok (x == 1))
def raise {α} (vector : Int) : Outcome α := .exc vector
def fail {α} (msg : String) : Outcome α := .fail msg
/-- `x / y`: an error unless `x ≥ 0` and `y > 0` (language reference, "Integer operators"). -/
def div (x y : Int) : Outcome Int := if 0 ≤ x ∧ 0 < y then .ok (x / y) else .fail s!"{x} / {y}"
/-- `x % y`, under the same conditions as `div`. -/
def mod (x y : Int) : Outcome Int := if 0 ≤ x ∧ 0 < y then .ok (x % y) else .fail s!"{x} % {y}"
def assert (c : Bool) (msg : String) : Outcome Unit := if c then pure () else .fail msg
/-- `Std::Unreachable()`. -/
def unreachable {α} : Outcome α := .fail "unreachable"

-- The standard library, as specified in prose in the language reference.

def Unsigned (a : Bits) : Int := a.v.toNat
def Signed (a : Bits) : Int := a.v.toInt
def Zero (n : Int) : Bits := ⟨n.toNat, 0⟩
def All_Ones (n : Int) : Bits := ⟨n.toNat, BitVec.allOnes n.toNat⟩
def Zero_Extend (a : Bits) (n : Int) : Bits := ⟨n.toNat, a.v.setWidth n.toNat⟩
def Sign_Extend (a : Bits) (n : Int) : Bits := ⟨n.toNat, a.v.signExtend n.toNat⟩
def Is_Zero (a : Bits) : Bool := a.v == 0
def Is_All_Ones (a : Bits) : Bool := a.v == BitVec.allOnes a.w
def Is_Parity_Even (a : Bits) : Bool := (List.range a.w).countP (a.v.getLsbD ·) % 2 == 0
def Min (a b : Int) : Int := min a b
def Max (a b : Int) : Int := max a b
/-- Convert a `Boolean` to a `Bit`. -/
def Bit (b : Bool) : Bits := bv 1 (if b then 1 else 0)

end Isa

end KrakenSDM
