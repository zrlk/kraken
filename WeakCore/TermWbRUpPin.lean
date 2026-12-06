import WeakCore.TermPinPoolA
import WeakCore.TermHWbRWrap
/-! consumer, stoW-free part (namespace TermGuardA).
* R2: a (¬B) witness at the label refutes a plant credit (`PlantCr`), so `QC` and `δc` vanish there.
* `HWbRUpX`: `TermFreeQW.HWbRUp` with the pre-step `OverT` added to the lost-unit antecedent
  (`foreign_overCrPZOG`'s `hWbO` supplies it, TermOverCrY:213).
* `hWbRUpX_of_pin`: `HWbRUpX` from `Ante`, the pre-step `PinPoolA` and an explicit merge hypothesis
  (`PinMerge`), with NO `PfrWrapTop`/`SysInvN.stoW`.  Non-affine pieces: `FreeP` from closedness. -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain
  TermInterf TermStepper TermPool TermOverCrW TermPoolStaging TermPoolFgnCov
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-! ## R2 -/

/-- A footprint promise `fq ≤ t` at the label refutes a plant credit at `t`. -/
theorem not_plantCr_of_fp {E : TEnv} {s : St} {m : Msg} {t : Ts} {R : Res} {fq : Ts} {mf : Msg}
    (hfq : fq ∈ FpAt E ⟨m.loc.label, 0⟩) (hmf : s.mem[fq]? = some mf) (hl : mf.loc.label = m.loc.label)
    (hle : fq ≤ t) : ¬ PlantCr E s m t R := by
  rintro ⟨_, _, _, _, _, _, wb, -, -, -, -, -, -, -, -, -, -, -, htw, -, hfp, -⟩
  exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hfp fq mf hfq hmf hl) (Nat.le_trans hle htw))

/-- The (¬B) witness at the target's label, at some cut of the target's owner. -/
def FpBelow (Eg' : GEnv) (c' : Cfg) (j : Nat) (t : Ts) : Prop :=
  ∀ m, c'.mem[t]? = some m → ∃ S : AllocLabel → Prop, ∃ fq mf, fq ∈ FpAt (Cut Eg' j S) ⟨m.loc.label, 0⟩ ∧
    c'.mem[fq]? = some mf ∧ mf.loc.label = m.loc.label ∧ fq ≤ t

/-- **R2**: no plant credit (`QC`) at a target with a footprint promise below it at its label. -/
theorem not_QC_of_fp {Eg' : GEnv} {c' : Cfg} {j : Nat} {thj' : TTh} {t : Ts} {V : Res}
    (hj : c'.ths[j]? = some thj') (hw : FpBelow Eg' c' j t) : ¬ QC Eg' c' j t V := by
  rintro ⟨m, hm, hq⟩
  obtain ⟨S, fq, mf, h1, h2, h3, h4⟩ := hw m hm
  exact not_plantCr_of_fp (s := stOf c'.mem c'.pairs thj') h1 h2 h3 h4 (hq S thj' hj).1

/-- **R2, transfer split**: at such a target the credited part `δc` is zero (the whole transfer is
pool-side, `δh`). -/
theorem δc_zero_of_fp {δ : Ts → Res} {cr : Nat → Ts → Res} {c c' : Cfg} {Eg' : GEnv} {i : Nat} {t : Ts}
    (hw : ∀ j thj, j ≠ i → c.ths[j]? = some thj → t ∈ thj.promises →
      (∃ thj', c'.ths[j]? = some thj') ∧ FpBelow Eg' c' j t) :
    δc δ cr c c' Eg' i t = .zero := by
  unfold δc
  refine if_neg ?_
  rintro ⟨j, thj, hji, hj, ht, hq⟩
  obtain ⟨⟨thj', hj'⟩, hb⟩ := hw j thj hji hj ht
  exact not_QC_of_fp hj' hb hq.1

/-! ## The consumer -/

/-- `HWbRUp` with the pre-step `OverT` in the lost-unit antecedent. -/
def HWbRUpX (c c' : Cfg) (Eg Eg' : GEnv) (cv : Nat → Ts → Res) (j : Nat) (thj : TTh) (Sj : AllocLabel → Prop)
    (l : AllocLabel) (cl : Cell) : Prop :=
  ∃ Gs : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool)),
    TermOverCr.OverCrL (Cut Eg j Sj) (stOf c.mem c.pairs thj) (cv j) l cl
      (TermOverCr.WinG (Cut Eg j Sj) (stOf c.mem c.pairs thj) l) Gs ∧
    TermOverCr.HolderLow (stOf c.mem c.pairs thj) l Gs ∧
    ∀ o tw b U us, ¬ VisU (Cut Eg' j Sj) ⟨l, o⟩ →
      TermPlant.LowOwn (stOf c.mem c.pairs thj) ⟨l, o⟩ tw →
      TermOverCr.WinG (Cut Eg' j Sj) (stOf c'.mem c'.pairs thj) l o tw →
      (∃ t m, c'.mem[t]? = some m ∧ m.loc = ⟨l, o⟩ ∧ t ≤ tw ∧ t ∈ (Cut Eg j Sj).fp ∧
        t ∉ (Cut Eg' j Sj).fp ∧ t ∉ thj.promises ∧ c.mem[t]? = some m) →
      TermPlant.OverT (Cut Eg j Sj) (stOf c.mem c.pairs thj) ⟨l, o⟩ tw →
      TermPiece.Piece cl.ty b U → accs U = some us → b ≤ o → o < b + nWords us →
      TermA4.FreeP U ∨ TermOverCr.WinG (Cut Eg j Sj) (stOf c.mem c.pairs thj) l o tw ∨
      ∃ x ∈ Gs, ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS i (o - x.2.1) ∧
        x.2.2.2.2.2 i = true

/-- (Not shown; assumed by `hWbRUpX_of_pin`, which is off the headline path) An owner cover list and a pin list at the same cell combine into one owner
cover list (at the same credit) that also covers every unit the pin list covers. -/
def PinMerge (E : TEnv) (s : St) (cv pl : Ts → Res) (l : AllocLabel) (cl : Cell) : Prop :=
  ∀ Gs Gp : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool)),
    TermOverCr.OverCrL E s cv l cl (TermOverCr.WinG E s l) Gs → TermOverCr.HolderLow s l Gs →
    (∀ t, Res.sum ((Gp.filter fun x => decide (x.1 = t)).map (·.2.2.2.2.1)) ≤ pl t) →
    (∀ x ∈ Gp, TermOverCr.CrItemQ E s pl l cl x) →
    ∃ Gs' : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool)),
      TermOverCr.OverCrL E s cv l cl (TermOverCr.WinG E s l) Gs' ∧ TermOverCr.HolderLow s l Gs' ∧
      ∀ o, (∃ x ∈ Gp, ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS i (o - x.2.1) ∧
        x.2.2.2.2.2 i = true) →
        ∃ x ∈ Gs', ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS i (o - x.2.1) ∧
          x.2.2.2.2.2 i = true

/-- **Lost-unit dispatch, stoW-free**: at a closed cell, a piece around a unit that loses a
footprint promise is `FreeP` (non-affine) or meets `PinPoolA`'s antecedent before the step
(affine: `AffAt`, no word unit, window (A), not (B)). -/
theorem lost_dispatch {E E' : TEnv} {s s' : St} {P : List Ts}
    {l : AllocLabel} {cl : Cell} {o b : Nat} {tw : Ts} {U : Ty} {us : List Acc}
    (hclo : Clo cl.ty) (hstoE : E'.sto l = E.sto l) (hV : Vis E l) (hV' : Vis E' l)
    (hpre : ∀ t, t < s.mem.size → s'.mem[t]? = s.mem[t]?) (hpr : s'.promises = s.promises) (hvs : s'.vs = s.vs)
    (hv : ¬ VisU E' ⟨l, o⟩) (hw : TermOverCr.WinG E' s' l o tw)
    (hlost : ∃ t m, s'.mem[t]? = some m ∧ m.loc = ⟨l, o⟩ ∧ t ≤ tw ∧ t ∈ E.fp ∧ t ∉ E'.fp ∧
      t ∉ P ∧ s.mem[t]? = some m)
    (hP : TermPiece.Piece cl.ty b U) (hus : accs U = some us) (hb : b ≤ o) (ho : o < b + nWords us) :
    TermA4.FreeP U ∨ (AffAt cl.ty o ∧ ¬ WordUnit E ⟨l, o⟩ ∧
      (∀ t m, s.mem[t]? = some m → m.loc = ⟨l, o⟩ → t ≤ tw → t ∈ s.promises ∨ t ≤ s.vs.coh m.loc) ∧
      ¬ (∀ t m, t ∈ FpAt E ⟨l, 0⟩ → s.mem[t]? = some m → m.loc = ⟨l, o⟩ → tw < t)) := by
  cases ha : Ty.affine U with
  | false => exact .inl ⟨TermOwnCLoad.atOff_tb hP.1 hclo.1, .inl ha⟩
  | true =>
    refine .inr ⟨⟨b, U, us, hP, hus, hb, ho, ha⟩, fun hwu => hv ⟨(WordUnit_congr (a := ⟨l, o⟩) hstoE).2 hwu, hV'⟩,
      fun t m hm hl hle => ?_, fun hB => ?_⟩
    · have hlt : t < s.mem.size := (Array.getElem?_eq_some_iff.1 hm).1
      have := hw.1 t m (by rw [hpre t hlt]; exact hm) hl hle
      rw [hpr, hvs] at this
      exact this
    · obtain ⟨t, m, -, hl, hle, hfp, -, -, hm⟩ := hlost
      have e : FpAt E ⟨l, 0⟩ = E.fp := by unfold FpAt; simp only [hV, ↓reduceIte]
      exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (hB t m (by rw [e]; exact hfp) hm hl) hle)

section
variable {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop} {c0 : Cfg}
variable {Sp : TermRun.Cfg → TermRun.Cfg → Prop}

/-- **`HWbRUpX` without `stoW`**: from `Ante` (pre cover at `crPl`), the pre-step `PinPoolA` and the
merge `PinMerge` of the two lists at the cell. -/
theorem hWbRUpX_of_pin {c c' : Cfg} {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db pl : Nat → Ts → Res}
    {i : Nat} {th : TTh} {r : Memory × List Ts × TTh} {S : AllocLabel → Prop} {ρ : Nat → Nat} {η : TEnv}
    {cx : Cx} {Rf Rs : Res} {E' : TEnv} {Tot' HP' HS' C F : Res} {cr' db' δ : Ts → Res}
    {Gd : List TermPiece.GdE} {tg : TermPiece.GdE → Option Ts} {j : Nat} {thj : TTh}
    {Sj : AllocLabel → Prop} {l : AllocLabel} {cl : Cell}
    (hA : Ante p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db pl i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F
      cr' db' δ Gd tg j thj Sj l cl)
    (hPin : PinPoolA Eg c pl)
    (hM : PinMerge (Cut Eg j Sj) (stOf c.mem c.pairs thj) (crPl cr pl j) (pl j) l cl) :
    HWbRUpX c c' Eg (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') (crPl cr pl) j thj Sj l cl := by
  obtain ⟨X, Y, Z, hOC, -, -, -, -, hji, hj, hc2, hown, hpf2⟩ := hA
  have hgf := gfoot_of X Y Z
  have hfr := X.inv.gfresh X.hth r.2.2.nalloc
  obtain ⟨hpre_c, hs, -, -, -, hpfr2⟩ := own_agree hgf hfr hji Sj hc2 hown
  have hpf : Eg.pfr l ≠ none := by rw [← hpfr2]; exact hpf2
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hpf
  have hstoE : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj).sto l =
      (Cut Eg j Sj).sto l := hc2.trans hpre_c.symm
  have hpf2' : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj).pfr l = some f :=
    hpfr2.trans hf
  obtain ⟨Gs, hL, hHL⟩ := hOC j thj Sj hj l cl hpre_c hown hpf
  obtain ⟨Gp, hp1, hp2, hp3⟩ := hPin j thj Sj hj l cl hpre_c hown hpf
  obtain ⟨Gs', hL', hHL', hcov⟩ := hM Gs Gp hL hHL hp1 hp2
  refine ⟨Gs', hL', hHL', fun o tw b U us hv hl hw hlost hov hP hus hb ho => ?_⟩
  rcases lost_dispatch (s := stOf c.mem c.pairs thj) (s' := stOf c'.mem c'.pairs thj) (X.inv.clo l cl hs) hstoE (Vis_pfr hf) (Vis_pfr hpf2') (tctx_pre X)
      rfl rfl hv hw hlost hP hus hb ho with hF | ⟨haf, hnw, hwa, hnb⟩
  · exact .inl hF
  · exact .inr (.inr (hcov o (hp3 o tw haf hnw hl hwa hnb hov)))

end
end TermGuardA
#print axioms TermGuardA.not_plantCr_of_fp
#print axioms TermGuardA.not_QC_of_fp
#print axioms TermGuardA.δc_zero_of_fp
#print axioms TermGuardA.lost_dispatch
#print axioms TermGuardA.hWbRUpX_of_pin
