/-
**The walk fields at every allocation of an `Accepted3a` program** (AArch64):
`allocPt_of_accepted2`'s statement (`AllocPtStmtA`) for `Accepted3a`, from
the allocation count's facts `newBufK_of_accepted3a`,
`newBufKv_of_accepted3a` (`Spike/Lib/Src/G1NewBufK3.lean`).

- `AllocPtStmt3A`: `AllocPtStmtA` at `Accepted3a`;
- `allocPt_of_accepted3a`: its proof.
-/
import Spike.Lib.LowerA64.G1AllocPt
import Spike.Lib.Src.G1NewBufK3

namespace Spike.Lib.LowerA64

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Scc.Sem Scc.Sem.A64 Scc.Cert.WideA64
open Spike.Lib (Region FrameRun MemSide)
open Spike.Lib.Consumer1 Spike.Lib.A64Consumer Spike.Lib.A64ConsumerS Spike.Lib.A64ConsumerA
open Spike.Lib.A64.Flow (BlkW At FStable CKept Abs AS blD)
open Spike.Lib.A64.Rt (InstOk)
open Spike.Lib.A64.Flow.Ret0 (StackOff TakeK CallerCells)
open Spike.Lib.A64.Flow.NewBuf (AllocCtx nbJc)
open Spike.Lib.A64.WriteAb (Ab abPcs)
open Spike.Lib.LowerNode (FrOk2 ZBad)
open Spike.Lib.A64.Alloc (Call AllocW)
open Spike.Lib.A64.AllocG (allocPhOk allocAbOkR)
open Spike.Lib.A64.KeepTP (TP)
open Spike.Lib.AllocReach (Reach IN)
open Scc.Emit.A64 (FnCtx directives)
open Scc.Lower.InvA64 (FrameOk)
open Spike.Lib.LowerNode (GrpL InLits EnvLit IsNum sevalAt_ofEnv2G_one)
open Scc.Lower (LitV litAt)
open Scc.Lower.Inv (atomV)

/-- **`AllocPtStmtA` for an `Accepted3a` program.** -/
def AllocPtStmt3A : Prop :=
  ∀ (Λ Λ' : Scc.Sem.Layout) (p : Prog), Scc.Lower.Accepted3a p = true →
  ∀ (j : Nat) (d : Decl), (Spike.Lib.LowerNode.compiled2 p)[j]? = some d →
  ∀ (lcx : Scc.Lower.Ctx) (cx : FnCtx) (Cd : Int64 → List Directive → Prop) (Bl : Int64 → Label → Nat → Prop)
    (lab : Label → Int64) (Lk : Expr × List (String × Scc.Lower.LitV) → Prop) (kk : Nat) (pc : Int64)
    (env : Scc.Lower.Env) (n : Nat) (lits : List (String × Scc.Lower.LitV)) (cs bufs : List (String × Nat))
    (x : String) (cn : At) (τ : Ty) (e : Expr) (tk : Ty) (kv : UInt64) (en em : Nat) (fs : List TermRun.Frame),
    Scc.Lower.Inv.atomV env cn = some (tk, [.imm kv]) →
    Spike.Lib.LowerShape.countsO lcx.obj τ = some (en, em) →
    PtC2 lcx cx Cd Bl lab (Spike.Lib.LowerNode.imms2Me Λ p) (Spike.Lib.LowerNode.TailAt2 p j) Lk kk pc env n lits
      cs bufs (.let_ x (.newBuf cn τ) e) →
    fs ≠ [] →
    AllocPtWk (Spike.Lib.A64.Rt.arOf Λ').units cx fs e τ kv
      (Spike.Lib.LowerShape.unitsOf ((Scc.Frontend.words τ).getD (en + em)) kv)

/-- **The walk fields at every allocation of an `Accepted3a` program**
(`allocPt_of_accepted2`'s proof at `newBufK_of_accepted3a`,
`newBufKv_of_accepted3a`). -/
theorem allocPt_of_accepted3a : AllocPtStmt3A := by
  intro Λ Λ' p hp j d hd lcx cx Cd Bl lab Lk kk pc env n lits cs bufs x cn τ e tk kv en em fs hat _hco hpt hfs
  obtain ⟨-, -, himm, hg, -, -, -, -⟩ := PtC2.newBufW hpt
  have hT : Spike.Lib.LowerNode.TailAt2 p j (.let_ x (.newBuf cn τ) e) := by
    obtain ⟨-, -, -, -, -, -, hWs, -, -, -⟩ := hpt
    exact (Spike.Lib.LowerNode.walk2_head hWs).2.1
  have he2 := (Spike.Lib.LowerNode.newBufK_of_accepted3a hp hd hT).1
  obtain ⟨hk1, hk2⟩ := Spike.Lib.LowerNode.newBufKv_of_accepted3a hp hd hT hg himm hat
  obtain ⟨hw, us, hus, hn⟩ := elem2_words_accs he2
  refine ⟨fun sl => ?_, ⟨us, hus⟩, fun h => absurd h hfs⟩
  have hu : (Spike.Lib.A64.Rt.arOf Λ').units kv.toNat τ = kv.toNat + 1 := by
    simp only [Spike.Lib.A64.Rt.arOf, Spike.Lib.Arena.ofWords, hus, hn]
    split <;> omega
  rw [hu, hw]
  have h64 : kv.toNat + 1 < 2 ^ 64 := by omega
  simp [Spike.Lib.LowerShape.unitsOf, Spike.Lib.Form.opdVal, Scc.Lower.imm, Nat.mod_eq_of_lt h64]

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.allocPt_of_accepted3a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.allocPt_of_accepted3a
