import WeakCore.TermCohNPCore
import WeakCore.TermPinPoolL
import WeakCore.TermA4P
import WeakCore.TermOwnCLoad
/-! `PinPoolA`: `PinPool` with the antecedent
`Piece q U ∧ affine U ∧ q ≤ o` replaced by `AffAt cl.ty o`. -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermPool
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

def PinPoolA (Eg : GEnv) (c : Cfg) (pl : Nat → Ts → Res) : Prop :=
  ∀ j thj (S : AllocLabel → Prop), c.ths[j]? = some thj → ∀ l cl, (Cut Eg j S).sto l = some cl →
    cl.owner = some j → Eg.pfr l ≠ none →
    ∃ Gs : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool)),
      (∀ t, Res.sum ((Gs.filter fun x => decide (x.1 = t)).map (·.2.2.2.2.1)) ≤ pl j t) ∧
      (∀ x ∈ Gs, TermOverCr.CrItemQ (Cut Eg j S) (stOf c.mem c.pairs thj) (pl j) l cl x) ∧
      ∀ o tw, AffAt cl.ty o →
        ¬ WordUnit (Cut Eg j S) ⟨l, o⟩ →
        TermPlant.LowOwn (stOf c.mem c.pairs thj) ⟨l, o⟩ tw →
        (∀ t m, c.mem[t]? = some m → m.loc = ⟨l, o⟩ → t ≤ tw → t ∈ thj.promises ∨
            t ≤ (stOf c.mem c.pairs thj).vs.coh m.loc) →
        ¬ (∀ t m, t ∈ FpAt (Cut Eg j S) ⟨l, 0⟩ → c.mem[t]? = some m → m.loc = ⟨l, o⟩ → tw < t) →
        TermPlant.OverT (Cut Eg j S) (stOf c.mem c.pairs thj) ⟨l, o⟩ tw →
        ∃ x ∈ Gs, ∃ usS ii, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS ii (o - x.2.1) ∧
          x.2.2.2.2.2 ii = true

/-- `PinPool` implies `PinPoolA` (the `PinPoolA` antecedent is narrower). -/
theorem pinPoolA_of_pinPool {Eg : GEnv} {c : Cfg} {pl : Nat → Ts → Res} (h : PinPool Eg c pl) :
    PinPoolA Eg c pl := by
  intro j thj S hj l cl hs ho hp
  obtain ⟨Gs, h1, h2, h3⟩ := h j thj S hj l cl hs ho hp
  refine ⟨Gs, h1, h2, fun o tw hA => ?_⟩
  obtain ⟨q, U, _, hP, _, hq, _, ha⟩ := hA
  exact h3 o tw q U hP ha hq

/-- Init. -/
theorem pinPoolA_noProm {Eg : GEnv} {c : Cfg} {pl : Nat → Ts → Res}
    (h : ∀ (j : Nat) (thj : TTh), c.ths[j]? = some thj → thj.promises = []) : PinPoolA Eg c pl :=
  pinPoolA_of_pinPool (pinPool_noProm h)

/-- **Consumer check (HWbRUp, TermFreeQW:454).** At its piece data (`Piece cl.ty b U`, `accs U`,
`b ≤ o < b + nWords us`), whenever the `FreeP U` disjunct is unavailable for a closed piece
(`tb 0 U = true`), the unit is `AffAt`: the narrower pin suffices for the item disjunct. -/
theorem affAt_of_hwb {T U : Ty} {b o : Nat} {us : List Acc} (hP : TermPiece.Piece T b U)
    (hu : accs U = some us) (hb : b ≤ o) (ho : o < b + nWords us) (htb : tb 0 U = true)
    (hF : ¬ TermA4.FreeP U) : AffAt T o := by
  cases ha : Ty.affine U with
  | false => exact absurd ⟨htb, .inl ha⟩ hF
  | true => exact ⟨b, U, us, hP, hu, hb, ho, ha⟩

/-- The same at a closed cell type (`tb` of the piece from `TermOwnCLoad.atOff_tb`). -/
theorem affAt_of_hwbC {T U : Ty} {b o : Nat} {us : List Acc} (hP : TermPiece.Piece T b U)
    (hu : accs U = some us) (hb : b ≤ o) (ho : o < b + nWords us) (hT : tb 0 T = true)
    (hF : ¬ TermA4.FreeP U) : AffAt T o :=
  affAt_of_hwb hP hu hb ho (TermOwnCLoad.atOff_tb hP.1 hT) hF

end TermGuardA
#print axioms TermGuardA.affAt_of_hwbC
#print axioms TermGuardA.pinPoolA_of_pinPool
#print axioms TermGuardA.pinPoolA_noProm
#print axioms TermGuardA.affAt_of_hwb
