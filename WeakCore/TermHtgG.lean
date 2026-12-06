import WeakCore.TermFreeQW
import WeakCore.TermHtgW1
import WeakCore.TermPoolStaging
import WeakCore.TermDepositA
/-! (namespace TermGuardA) `htg` at an arbitrary guard `Gw` (so at
`Gw := WinA`).  `htgW_of1` (TermFreeQW:799-830) with its `WinG` antecedent generalised to `Gw`;
its body never uses the guard, and its source `HtgW1At` (TermPoolStaging:241, supplied by
`TermHtgW1.htgW1_sup`) has no guard antecedent.  The body is the original text verbatim with the guard hypothesis unused. -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain
  TermInterf TermStepper TermOverCrW TermFreeQW
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

section
variable {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop} {c0 : Cfg}
variable {Sp : TermRun.Cfg → TermRun.Cfg → Prop}

/-- **`htg` at any guard** from the guard-free `HtgW1At` (`htgW_of1`, guard generic). -/
theorem htgG_of1 {c c' : Cfg} {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db : Nat → Ts → Res}
    {i : Nat} {th : TTh} {r : Memory × List Ts × TTh} {S : AllocLabel → Prop} {ρ : Nat → Nat} {η : TEnv}
    {cx : Cx} {Rf Rs : Res} {E' : TEnv} {Tot' HP' HS' C F : Res} {cr' db' δ : Ts → Res}
    (X : TCtxX p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r) (Y : EnvAt p Eg i th (Tot i) S ρ η cx Rf Rs)
    (Z : TOutC p (gOf p k arch c i) η (stOf c.mem c.pairs th) th r E' Tot' HP' HS' C F cr' db' Rf Rs (HP i + HS)
      (cr i) (db i) δ)
    {j : Nat} {thj : TTh} {Sj : AllocLabel → Prop} (hji : j ≠ i) (hj : c.ths[j]? = some thj)
    {l : AllocLabel} {cl : Cell}
    (hc2 : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj).sto l = some cl)
    (hown : cl.owner = some j) (hpf2 : (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').pfr l ≠ none)
    {tg : TermPiece.GdE → Option Ts} {Gd : List TermPiece.GdE} (Gw : Nat → Ts → Prop)
    (htgW1 : TermPoolStaging.HtgW1At c Eg j thj Sj l cl Gd tg) :
    ∀ g ∈ Gd, g.l = l → ∀ o tw, TermPlant.LowOwn (stOf c.mem c.pairs thj) ⟨l, o⟩ tw → Gw o tw →
      ¬ VisU (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj) ⟨l, o⟩ →
      ∀ us, accs g.S = some us → g.b ≤ o → o < g.b + nWords us → ∃ t, tg g = some t := by
  obtain ⟨-, hs, -⟩ := own_agree (gfoot_of X Y Z) (X.inv.gfresh X.hth r.2.2.nalloc) hji Sj hc2 hown
  have hpf : Eg.pfr l ≠ none := by
    obtain ⟨-, -, -, -, -, hpfr2⟩ := own_agree (gfoot_of X Y Z) (X.inv.gfresh X.hth r.2.2.nalloc) hji Sj hc2 hown
    rw [← hpfr2]; exact hpf2
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hpf
  obtain ⟨hpre_c, -⟩ := own_agree (gfoot_of X Y Z) (X.inv.gfresh X.hth r.2.2.nalloc) hji Sj hc2 hown
  obtain ⟨S0, -, -, hmi, -⟩ := X.inv.thr j thj hj
  have hlay : LayT cl.ty := (hmi.2.2.2.2.2.2.2.2.1.2.2.1 l cl f hpre_c hf).1
  intro g hg hgl o tw hl _ hv us hus h1 h2
  have hstoE : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj).sto l = (Cut Eg j Sj).sto l := hc2.trans hpre_c.symm
  have hpfp : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj).pfr l = some f := (own_agree (gfoot_of X Y Z) (X.inv.gfresh X.hth r.2.2.nalloc) hji Sj hc2 hown).2.2.2.2.2.trans hf
  refine htgW1 g hg hgl o tw hl (fun hW => hv ⟨(WordUnit_congr (a := ⟨l, o⟩) hstoE).2 hW, Vis_pfr hpfp⟩) us hus h1 h2 (fun hat jj htw => ⟨fun e => ?_, fun e => ?_⟩)
  · exact (noLowOwn_two X.inv.promNoTwo hj hs hlay hat hus htw tw).1 (by rw [← e]; exact hl)
  · exact (noLowOwn_two X.inv.promNoTwo hj hs hlay hat hus htw tw).2 (by rw [← e]; exact hl)

end
end TermGuardA
#print axioms TermGuardA.htgG_of1
