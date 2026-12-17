/-
**The walk fields at every allocation of an `Accepted3a` program** (x86-64):
`allocPt_of_accepted2`'s statement (`AllocPtStmt`) for `Accepted3a`, from
the allocation count's facts `newBufK_of_accepted3a`,
`newBufKv_of_accepted3a` (`Spike/Lib/Src/G1NewBufK3.lean`).

- `AllocPtStmt3`: `AllocPtStmt` at `Accepted3a`;
- `allocPt_of_accepted3a`: its proof.
-/
import Spike.Lib.LowerX64.G1AllocPt
import Spike.Lib.Src.G1NewBufK3

namespace Spike.Lib.LowerX64

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Scc.Sem Scc.Sem.X64 Scc.Cert.WideX64

/-- **`AllocPtStmt` for an `Accepted3a` program.** -/
def AllocPtStmt3 : Prop :=
  ∀ (Λ Λ' : Scc.Sem.Layout) (p : Prog), Scc.Lower.Accepted3a p = true →
  ∀ (j : Nat) (d : Decl), (Spike.Lib.LowerNode.compiled2 p)[j]? = some d →
  ∀ (lcx : Scc.Lower.Ctx) (fr : Scc.Emit.X64.Frame) (Cd : Int64 → List (Directive × Nat) → Prop)
    (Bl : Int64 → Nat → Label → Nat → Prop) (lab : Label → Int64)
    (Lk : Expr × List (String × Scc.Lower.LitV) → Prop) (kk : Nat) (pc : Int64)
    (env : Scc.Lower.Env) (n : Nat) (lits : List (String × Scc.Lower.LitV)) (cs bufs : List (String × Nat))
    (x : String) (cn : At) (τ : Ty) (e : Expr) (tk : Ty) (kv : UInt64) (en em : Nat) (fs : List TermRun.Frame),
    Scc.Lower.Inv.atomV env cn = some (tk, [.imm kv]) →
    Spike.Lib.LowerShape.countsO lcx.obj τ = some (en, em) →
    PtC2 lcx fr Cd Bl lab (Spike.Lib.LowerNode.imms2Me Λ p) (Spike.Lib.LowerNode.TailAt2 p j) Lk kk pc env n lits
      cs bufs (.let_ x (.newBuf cn τ) e) →
    fs ≠ [] →
    AllocPtWk (Spike.Lib.X64.Rt.arOf Λ').units fr fs e τ kv
      (Spike.Lib.LowerShape.unitsOf ((Scc.Frontend.words τ).getD (en + em)) kv)

/-- **The walk fields at every allocation of an `Accepted3a` program**
(`allocPt_of_accepted2`'s proof at `newBufK_of_accepted3a`,
`newBufKv_of_accepted3a`). -/
theorem allocPt_of_accepted3a : AllocPtStmt3 := by
  intro Λ Λ' p hp j d hd lcx fr Cd Bl lab Lk kk pc env n lits cs bufs x cn τ e tk kv en em fs hat _hco hpt hfs
  obtain ⟨-, -, himm, hg, -, -, -, -⟩ := PtC2.newBufW hpt
  have hT : Spike.Lib.LowerNode.TailAt2 p j (.let_ x (.newBuf cn τ) e) := by
    obtain ⟨-, -, -, -, -, -, hWs, -, -, -⟩ := hpt
    exact (Spike.Lib.LowerNode.walk2_head hWs).2.1
  have he2 := (Spike.Lib.LowerNode.newBufK_of_accepted3a hp hd hT).1
  obtain ⟨hk1, hk2⟩ := Spike.Lib.LowerNode.newBufKv_of_accepted3a hp hd hT hg himm hat
  obtain ⟨hw, us, hus, hn⟩ := elem2_words_accs he2
  refine ⟨fun sl => ?_, ⟨us, hus⟩, fun h => absurd h hfs⟩
  have hu : (Spike.Lib.X64.Rt.arOf Λ').units kv.toNat τ = kv.toNat + 1 := by
    simp only [Spike.Lib.X64.Rt.arOf, Spike.Lib.Arena.ofWords, hus, hn]
    split <;> omega
  rw [hu, hw]
  have h64 : kv.toNat + 1 < 2 ^ 64 := by omega
  simp [Spike.Lib.LowerShape.unitsOf, Spike.Lib.Form.opdVal, Scc.Lower.imm, Nat.mod_eq_of_lt h64]

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.allocPt_of_accepted3a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.allocPt_of_accepted3a
