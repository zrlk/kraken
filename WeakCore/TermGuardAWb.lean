import WeakCore.TermWbRUpPin
import WeakCore.TermCohNPProm
import WeakCore.TermKPinA
import WeakCore.TermPoolSupp
import WeakCore.TermGuardADefs
/-! The owner's credited cover at the guard `WinGA := WinG ∨ (AffAt ∧ (A))` (namespace TermGuardA), as carried
by `SysInvN`'s pool field (`OverCrGA`).  Consumer: `hWbRUpA_of`. -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain
  TermInterf TermStepper TermPool TermOverCrW TermPoolStaging TermPoolFgnCov
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- A cover with a guard is one with any narrower guard. -/
theorem overCrL_guard {E : TEnv} {s : St} {cr : Ts → Res} {l : AllocLabel} {c : Cell} {G G2 : Nat → Ts → Prop}
    {Gs : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool))} (h : TermOverCr.OverCrL E s cr l c G Gs)
    (hG : ∀ o tw, G2 o tw → G o tw) : TermOverCr.OverCrL E s cr l c G2 Gs :=
  ⟨h.1, h.2.1, fun o tw h1 h2 h3 h4 h5 => h.2.2.1 o tw h1 h2 h3 (hG o tw h4) h5, h.2.2.2.1, h.2.2.2.2⟩

/-- `OverCrGA` gives `OverCrG` (the `WinG` disjunct). -/
theorem overCrG_of_GA {Eg : GEnv} {c : Cfg} {cv : Nat → Ts → Res} (h : OverCrGA Eg c cv) :
    TermOverCr.OverCrG Eg c cv := fun i th S hi l cl hs ho hp => by
  obtain ⟨Gs, hL, hH⟩ := h i th S hi l cl hs ho hp
  exact ⟨Gs, overCrL_guard hL fun o tw hw => .inl hw, hH⟩

/-- `HWbRUp` with the post `CovU` and the pre `OverT` in the lost-unit antecedent (the form
`foreign_overCrPZOG`'s `hWbO` supplies). -/
def HWbRUpA (c c' : Cfg) (Eg Eg' : GEnv) (cv : Nat → Ts → Res) (j : Nat) (thj : TTh) (Sj : AllocLabel → Prop)
    (l : AllocLabel) (cl : Cell) : Prop :=
  ∃ Gs : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool)),
    TermOverCr.OverCrL (Cut Eg j Sj) (stOf c.mem c.pairs thj) (cv j) l cl
      (TermOverCr.WinG (Cut Eg j Sj) (stOf c.mem c.pairs thj) l) Gs ∧
    TermOverCr.HolderLow (stOf c.mem c.pairs thj) l Gs ∧
    ∀ o tw b U us, TermOverCr.CovU (Cut Eg' j Sj) cl l o → ¬ VisU (Cut Eg' j Sj) ⟨l, o⟩ →
      TermPlant.LowOwn (stOf c.mem c.pairs thj) ⟨l, o⟩ tw →
      TermOverCr.WinG (Cut Eg' j Sj) (stOf c'.mem c'.pairs thj) l o tw →
      (∃ t m, c'.mem[t]? = some m ∧ m.loc = ⟨l, o⟩ ∧ t ≤ tw ∧ t ∈ (Cut Eg j Sj).fp ∧
        t ∉ (Cut Eg' j Sj).fp ∧ t ∉ thj.promises ∧ c.mem[t]? = some m) →
      TermPlant.OverT (Cut Eg j Sj) (stOf c.mem c.pairs thj) ⟨l, o⟩ tw →
      TermPiece.Piece cl.ty b U → accs U = some us → b ≤ o → o < b + nWords us →
      TermA4.FreeP U ∨ TermOverCr.WinG (Cut Eg j Sj) (stOf c.mem c.pairs thj) l o tw ∨
      ∃ x ∈ Gs, ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS i (o - x.2.1) ∧
        x.2.2.2.2.2 i = true

section
variable {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop} {c0 : Cfg}
variable {Sp : TermRun.Cfg → TermRun.Cfg → Prop}

/-- **(a)'s consumer, merge-free and stoW-free**: the `WinGA` cover's own list is the pre-cover; a lost
unit is `FreeP` (non-affine) or meets `WinGA` by (A) before the step, so the list's coverage covers it. -/
theorem hWbRUpA_of {c c' : Cfg} {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db pl : Nat → Ts → Res}
    {i : Nat} {th : TTh} {r : Memory × List Ts × TTh} {S : AllocLabel → Prop} {ρ : Nat → Nat} {η : TEnv}
    {cx : Cx} {Rf Rs : Res} {E' : TEnv} {Tot' HP' HS' C F : Res} {cr' db' δ : Ts → Res}
    {Gd : List TermPiece.GdE} {tg : TermPiece.GdE → Option Ts} {j : Nat} {thj : TTh}
    {Sj : AllocLabel → Prop} {l : AllocLabel} {cl : Cell}
    (hA : Ante p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db pl i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F
      cr' db' δ Gd tg j thj Sj l cl)
    (hGA : OverCrGA Eg c (crPl cr pl)) :
    HWbRUpA c c' Eg (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') (crPl cr pl) j thj Sj l cl := by
  obtain ⟨X, Y, Z, -, -, -, -, -, hji, hj, hc2, hown, hpf2⟩ := hA
  have hgf := gfoot_of X Y Z
  have hfr := X.inv.gfresh X.hth r.2.2.nalloc
  obtain ⟨hpre_c, hs, -, hini2, hrini2, hpfr2⟩ := own_agree hgf hfr hji Sj hc2 hown
  have hpf : Eg.pfr l ≠ none := by rw [← hpfr2]; exact hpf2
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hpf
  have hstoE : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj).sto l =
      (Cut Eg j Sj).sto l := hc2.trans hpre_c.symm
  have hpfE : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj).pfr l =
      (Cut Eg j Sj).pfr l := hpfr2
  have hiniE : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj).ini l =
      (Cut Eg j Sj).ini l := hini2
  have hrcE : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj).rc l =
      (Cut Eg j Sj).rc l := by
    show min ((Eg.post (gOf p k arch c i) th.nalloc r.2.2.nalloc E').ini l)
        ((Eg.post (gOf p k arch c i) th.nalloc r.2.2.nalloc E').rini l) = min (Eg.ini l) (Eg.rini l)
    rw [hini2, hrini2]
  have hpf2' : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj).pfr l = some f :=
    hpfr2.trans hf
  obtain ⟨Gs, hL, hHL⟩ := hGA j thj Sj hj l cl hpre_c hown hpf
  refine ⟨Gs, overCrL_guard hL fun o tw hw => .inl hw, hHL,
    fun o tw b U us hcu hv hl hw hlost hov hP hus hb ho => ?_⟩
  rcases lost_dispatch (s := stOf c.mem c.pairs thj) (s' := stOf c'.mem c'.pairs thj) (X.inv.clo l cl hs) hstoE
      (Vis_pfr hf) (Vis_pfr hpf2') (tctx_pre X) rfl rfl hv hw hlost hP hus hb ho with hF | ⟨haf, -, hwa, -⟩
  · exact .inl hF
  · have hv0 : ¬ VisU (Cut Eg j Sj) ⟨l, o⟩ := fun h => hv ((VisU_congr (a := ⟨l, o⟩) hstoE rfl hpfE).2 h)
    have hcu0 : TermOverCr.CovU (Cut Eg j Sj) cl l o := by
      rcases hcu with hI | hq
      · exact .inl fun N e us0 h1 h2 => by have := hI N e us0 h1 h2; rwa [hrcE] at this
      · exact .inr ((predU_congr (a := ⟨l, o⟩) hstoE hpfE hiniE hrcE).1 hq)
    exact .inr (.inr (hL.2.2.1 o tw hcu0 hv0 hl (.inr ⟨haf, hwa⟩) hov))

end

/-! ## (2) The multi-unit step after a foreign store: (A) after ⇒ (A) before at an idle owner. -/

/-- Window (A) transports back along memory growth with the same promises and view. -/
theorem winA_back {s s' : St} {a : Address} {tw : Ts} (hpre : ∀ t, t < s.mem.size → s'.mem[t]? = s.mem[t]?)
    (hpr : s'.promises = s.promises) (hvs : s'.vs = s.vs) (h : WinA s' a tw) : WinA s a tw := by
  intro t m hm hl hle
  have := h t m (by rw [hpre t (TermLiveProps.lt_of_get hm)]; exact hm) hl hle
  rw [hpr, hvs] at this
  exact this

section
variable {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop} {c0 : Cfg}
variable {Sp : TermRun.Cfg → TermRun.Cfg → Prop}

/-- (2) **The gap-2 support at ANY guard** (in particular `WinGA`): every item of a post cover
list at `crPl + δ` exceeding `crPl` sits at a drop target where `δ` lands in `QCr` or the post pool
tag.  `suppAll_of`'s argument (TermPoolSupp:187-210) with the guard generalised: `tgtSupp_of` has no
window premise. -/
theorem suppAt_anyGuard {c c' : Cfg} {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db pl : Nat → Ts → Res}
    {i : Nat} {th : TTh} {r : Memory × List Ts × TTh} {S : AllocLabel → Prop} {ρ : Nat → Nat} {η : TEnv}
    {cx : Cx} {Rf Rs : Res} {E' : TEnv} {Tot' HP' HS' C F : Res} {cr' db' δ : Ts → Res}
    {Gd : List TermPiece.GdE} {tg : TermPiece.GdE → Option Ts} {j : Nat} {thj : TTh}
    {Sj : AllocLabel → Prop} {l : AllocLabel} {cl : Cell} {G : Nat → Ts → Prop}
    {Gs : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool))}
    (hA : Ante p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db pl i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F
      cr' db' δ Gd tg j thj Sj l cl)
    (hL : TermOverCr.OverCrL (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj)
      (stOf c'.mem c'.pairs thj) (fun t => crPl cr pl j t + δ t) l cl G Gs) :
    SuppAt cr pl δ c' (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j thj Gs := by
  have hδ := hA.2.2.2.2.2.2.1
  intro x hx hn
  obtain ⟨mh, usS, hmh, hlab, hlow, hnw, -, -, -, -, -, -, -, hR, -⟩ := hL.2.1 x hx
  have hδn : δ x.1 ≠ .zero := by
    intro h0
    apply hn
    intro k'
    have h1 : x.2.2.2.2.1 k' ≤ crPl cr pl j x.1 k' + δ x.1 k' := hR k'
    rw [h0, Res.zero_apply] at h1
    exact h1
  rcases TermPlant.plantD1_cases Gd TermPiece.GdE.R tg x.1 with h0 | ⟨g, hg, htg, hgR⟩
  · exact absurd ((hδ x.1).trans h0) hδn
  exact TermPoolSupp.tgtSupp_of hA hg htg ((hδ x.1).trans hgR) hmh hlab hlow hnw

end

end TermGuardA
#print axioms TermGuardA.overCrL_guard
#print axioms TermGuardA.overCrG_of_GA
#print axioms TermGuardA.hWbRUpA_of
#print axioms TermGuardA.winA_back
#print axioms TermGuardA.suppAt_anyGuard
