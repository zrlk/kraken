import WeakCore.CoreTerm
/-! # WinBoard: the two start checks on a package's words.

Both read the start words by the start type's layout (one word per leaf; a window value is the pair
`WinD[..] × Int[_]` = [base, length]). They are separate exported checks, not fields of `BoardOK`.
The `Board` wrappers come with the build (they need `TermStartD`).
- `pkgWordsOKT`: every package window pair [b0, A0] has `b0 + A0 < 2^64`.
- `winDisjOKT`: every two distinct ranges are disjoint, where a range is a window (b, A) or a register named by a
  start `Reg`/`Blk` handle (address, byte width); register-register pairs are NOT checked (T-S1); disjoint means `A = 0 ∨ A' = 0 ∨ b + A ≤ b' ∨ b' + A' ≤ b`.
  An empty window is disjoint from everything. -/
namespace WinBoard
open CoreLang CoreTerm

/-- A range read off the start words: a window `(base, length)` or a register `(address, bytes)`. -/
inductive Rng
  | win (b A : Nat)
  | reg (a n : Nat)
  deriving DecidableEq, Repr

def Rng.lo : Rng → Nat
  | .win b _ | .reg b _ => b
def Rng.len : Rng → Nat
  | .win _ A | .reg _ A => A

/-- The ranges a start value of type `t` holds, reading words `ws` by layout; with the words left over.
`none` when the words run out or a leaf's width is not a literal. -/
def ranges : Ty → List Nat → Option (List Rng × List Nat)
  | .prod (.opq (.winD _ _ _ _ _)) (.intS _), b :: A :: ws => some ([.win b A], ws)
  | .opq (.regD _ w _), a :: ws => some ([.reg a (Wd.bits w / 8)], ws)
  | .opq (.blkD _ n w _ st _), a :: ws =>
      some ((List.range n).map (fun k => Rng.reg (a + k * st) (Wd.bits w / 8)), ws)
  | .opq (.reg w _), a :: ws => some ([.reg a (Wd.bits w / 8)], ws)
  | .opq (.blk n w _ st _), a :: ws =>
      some ((List.range n).map (fun k => Rng.reg (a + k * st) (Wd.bits w / 8)), ws)
  | .prod s t, ws => do
      let (r1, ws1) ← ranges s ws
      let (r2, ws2) ← ranges t ws1
      pure (r1 ++ r2, ws2)
  | .iex t, ws => ranges t ws
  | t, ws => do
      let n ← (Ty.width t).bind Idx.closed
      if n ≤ ws.length then pure ([], ws.drop n) else none

/-- The disjointness of two ranges: an empty range is disjoint from everything. -/
def disj (r s : Rng) : Bool :=
  match r, s with
  | .reg _ _, .reg _ _ => true   -- register vs register stays T-S1 trust (same address + width may coincide): not checked here
  | _, _ => r.len == 0 || s.len == 0 || r.lo + r.len ≤ s.lo || s.lo + s.len ≤ r.lo

/-- Every two distinct entries (by position) are disjoint. -/
def pairwiseDisj : List Rng → Bool
  | [] => true
  | r :: rs => rs.all (disj r) && pairwiseDisj rs

/-- Words below 2^64 for every window pair: `b0 + A0 < 2^64`. -/
def winLt : Rng → Bool
  | .win b A => b + A < 2 ^ 64
  | .reg _ _ => true

/-- §10: the start words' window pairs are below 2^64, and the layout reads exactly `ws`. -/
def pkgWordsOKT (t : Ty) (ws : List Nat) : Bool :=
  match ranges t ws with
  | some (rs, []) => rs.all winLt
  | _ => false

/-- §12: every two distinct ranges among the start's windows and start registers are disjoint. -/
def winDisjOKT (t : Ty) (ws : List Nat) : Bool :=
  match ranges t ws with
  | some (rs, []) => pairwiseDisj rs
  | _ => false

end WinBoard
