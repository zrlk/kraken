import WeakCore.TermCohNPCore
import WeakCore.TermOverCrC
import WeakCore.TermReadCls
import WeakCore.TermGuardADefs
/-! OwnCohNoPromAny glue (namespace TermGuardA).  Route-independent: the
statements mention neither `PinPool` nor the `OverCrL` guard, and read no `SysInvN.stoW`.
* `OwnCohNoProm`: `OwnCohNoPromAny` with one more antecedent, `¬ EPairUnit` at the unit.  Why: the stepper's
  "coherence rises to an old non-own message" case is refuted by `ReadClsFE`, which needs
  `¬ EPairUnit` there; nothing else in `OwnCohNoPromAny`'s antecedent gives it.  The consumers (`hK_bundle`)
  sit at units with a lowest own promise, where `promNoTwo` + `epairUnit_twoAtT` give it.
* `cohNPE_idleT`: idle owners `j ≠ i` across a thread step of `i`.
* `cohNPE_stepT`: the stepper `i` at an already published cell (`Eg.pfr l ≠ none`). -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain
  TermInterf TermStepper TermPool TermOverCrW
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- The old form gives the new one (narrower antecedent); in particular at init. -/
theorem cohNPE_of {Eg : GEnv} {c : Cfg} (h : OwnCohNoPromAny Eg c) : OwnCohNoProm Eg c :=
  fun j thj S l cl o m hj hs ho hp hw _ ha hm hl => h j thj S l cl o m hj hs ho hp hw ha hm hl

/-- A coherence index outside pre memory is no pre promise. -/
theorem notProm_of_ge {c : Cfg} (hlt : AllPromLt c) {t : Ts} (hge : c.mem.size ≤ t) : t ∉ allProms c := by
  intro hin
  obtain ⟨k0, thk, hk, ht⟩ := TermStepper.mem_allProms.1 hin
  exact absurd (hlt k0 thk _ hk ht) (Nat.not_lt.2 hge)

section
variable {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop} {c0 : Cfg}
variable {Sp : TermRun.Cfg → TermRun.Cfg → Prop}

/-- **Idle owners.**  The owner's coherence is unchanged; its message is old (pre `OwnCohNoProm` at the
agreeing old cell) or new (above every pre promise); a thread step adds no promise (`tctx_sub`). -/
theorem cohNPE_idleT {c c' : Cfg} {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db : Nat → Ts → Res}
    {i : Nat} {th : TTh} {r : Memory × List Ts × TTh} {S : AllocLabel → Prop} {ρ : Nat → Nat} {η : TEnv}
    {cx : Cx} {Rf Rs : Res} {E' : TEnv} {Tot' HP' HS' C F : Res} {cr' db' δ : Ts → Res}
    (X : TCtxX p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r) (Y : EnvAt p Eg i th (Tot i) S ρ η cx Rf Rs)
    (Z : TOutC p (gOf p k arch c i) η (stOf c.mem c.pairs th) th r E' Tot' HP' HS' C F cr' db' Rf Rs (HP i + HS)
      (cr i) (db i) δ)
    (hco : OwnCohNoProm Eg c)
    {j : Nat} {thj : TTh} {Sj : AllocLabel → Prop} {l : AllocLabel} {cl : Cell} {o : Nat} {m : Msg}
    (hji : j ≠ i) (hj' : c'.ths[j]? = some thj)
    (hc2 : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj).sto l = some cl)
    (hown : cl.owner = some j) (hpf2 : (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').pfr l ≠ none)
    (hnw : ¬ WordUnit (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj) ⟨l, o⟩)
    (hne : ¬ TermReadCls.EPairUnit (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj) ⟨l, o⟩)
    (haf : AffAt cl.ty o) (hm : c'.mem[thj.vs.coh ⟨l, o⟩]? = some m) (hl : m.loc = ⟨l, o⟩) :
    thj.vs.coh ⟨l, o⟩ ∉ allProms c' := by
  have hgf := gfoot_of X Y Z
  have hfr := X.inv.gfresh X.hth r.2.2.nalloc
  obtain ⟨hpre_c, -, -, -, -, hpfr2⟩ := own_agree hgf hfr hji Sj hc2 hown
  have hpf : Eg.pfr l ≠ none := by rw [← hpfr2]; exact hpf2
  have hstoE : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj).sto l =
      (Cut Eg j Sj).sto l := hc2.trans hpre_c.symm
  have hj : c.ths[j]? = some thj := by rw [← X.ho j hji]; exact hj'
  have hpre : thj.vs.coh ⟨l, o⟩ ∉ allProms c := by
    rcases Nat.lt_or_ge (thj.vs.coh ⟨l, o⟩) c.mem.size with hlt | hge
    · have hm0 : c.mem[thj.vs.coh ⟨l, o⟩]? = some m := by rw [← tctx_pre X _ hlt]; exact hm
      exact hco j thj Sj l cl o m hj hpre_c hown hpf
        (fun hw => hnw ((WordUnit_congr (a := ⟨l, o⟩) hstoE).2 hw))
        (fun he => hne ((TermReadCls.EPairUnit_congr (a := ⟨l, o⟩) hstoE).2 he)) haf hm0 hl
    · exact notProm_of_ge X.inv.plt hge
  exact cohNP_idle_core X.hth X.e3 X.ho (tctx_sub X) hpre

/-- **The stepper at an already published cell.**  `cohNP_stepper_core` with: post `PromAbove` from
the certificate, monotone coherence (`threadSteps_coh`), the pre `OwnCohNoProm` when the coherence did not
move, and the read case refuted by `ReadClsFE` (a read there lies in a non-affine piece) against
`AffAt` (`affAt_read`). -/
theorem cohNPE_stepT {c c' : Cfg} {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db : Nat → Ts → Res}
    {i : Nat} {th : TTh} {r : Memory × List Ts × TTh} {S : AllocLabel → Prop} {ρ : Nat → Nat} {η : TEnv}
    {cx : Cx} {Rf Rs : Res} {E' : TEnv} {Tot' HP' HS' C F : Res} {cr' db' δ : Ts → Res}
    (hsc : StepScopeF p k arch Sp Init MintOK c0)
    (X : TCtxX p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r) (Y : EnvAt p Eg i th (Tot i) S ρ η cx Rf Rs)
    (Z : TOutC p (gOf p k arch c i) η (stOf c.mem c.pairs th) th r E' Tot' HP' HS' C F cr' db' Rf Rs (HP i + HS)
      (cr i) (db i) δ)
    (hco : OwnCohNoProm Eg c)
    {Si : AllocLabel → Prop} {l : AllocLabel} {cl : Cell} {o : Nat} {m : Msg}
    (hc2 : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') i Si).sto l = some cl)
    (hown : cl.owner = some i) (hpf0 : Eg.pfr l ≠ none)
    (hnw : ¬ WordUnit (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') i Si) ⟨l, o⟩)
    (hne : ¬ TermReadCls.EPairUnit (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') i Si) ⟨l, o⟩)
    (haf : AffAt cl.ty o) (hm : c'.mem[r.2.2.vs.coh ⟨l, o⟩]? = some m) (hl : m.loc = ⟨l, o⟩) :
    r.2.2.vs.coh ⟨l, o⟩ ∉ allProms c' := by
  have hgf := gfoot_of X Y Z
  -- the cell is old (a fresh label has no frontier before the step)
  have hsE : Eg.sto l = some cl := by
    have h1 := cutSto_sub hc2
    rcases hgf.2.1 l with e | ⟨-, -, hp0, -⟩
    · exact e ▸ h1
    · exact absurd hp0 hpf0
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hpf0
  have hstok : (Cut Eg i S).sto l = some cl := cutSto_some.2 ⟨hsE, Or.inr ⟨f, hf⟩⟩
  have hstoE : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') i Si).sto l =
      (Cut Eg i S).sto l := hc2.trans hstok.symm
  have hnw0 : ¬ WordUnit (Cut Eg i S) ⟨l, o⟩ := fun hw => hnw ((WordUnit_congr (a := ⟨l, o⟩) hstoE).2 hw)
  have hne0 : ¬ TermReadCls.EPairUnit (Cut Eg i S) ⟨l, o⟩ :=
    fun he => hne ((TermReadCls.EPairUnit_congr (a := ⟨l, o⟩) hstoE).2 he)
  have hPA' : PromAbove (stOf c'.mem c'.pairs r.2.2) := TermTyped.certified_promAboveSt X.cert X.e3
  have hPA : PromAbove (stOf r.1 r.2.1 r.2.2) := by rw [← X.e1, ← X.e2]; exact hPA'
  have hle := (TermLiveProps.threadSteps_coh X.hc' X.inv.cfgCoh).2
  refine cohNP_stepper_core X.hth X.e3 X.ho X.inv.plt X.inv.disj (fun t ht m hm => hPA' t ht m hm) hm hl
    (hle.2 i th r.2.2 X.hth X.e3 _) (fun heq => ?_) (fun h1 h2 h3 => ?_)
  · rcases Nat.lt_or_ge (th.vs.coh ⟨l, o⟩) c.mem.size with hlt | hge
    · have hm0 : c.mem[th.vs.coh ⟨l, o⟩]? = some m := by
        rw [← tctx_pre X _ hlt, heq]; exact hm
      exact hco i th S l cl o m X.hth hstok hown hpf0 hnw0 hne0 haf hm0 hl
    · exact notProm_of_ge X.inv.plt hge
  · have hsC : (CE η).sto (⟨l, o⟩ : Address).label = some cl := by rw [Y.1]; exact hstok
    have hpC : (CE η).pfr (⟨l, o⟩ : Address).label ≠ none := by
      rw [Y.1]; exact hpf0
    exact affAt_read haf (TermReadCls.tctx_readCls hsc X Y hPA ⟨l, o⟩ cl hsC hown hpC
      (by rw [Y.1]; exact hnw0) (by rw [Y.1]; exact hne0) h1 h2 h3)

/-- **The stepper at a cell unpublished before the step** (private, or a fresh label).  No foreign
promise lies at the label: an old private cell of `i` is in no other cut (`promInCut`); a fresh label
carries only `i`'s own promises (`fresh`), disjoint from the others' (`disj`).  An own post promise is
above the post coherence (certificate). -/
theorem cohNPE_stepPriv {c c' : Cfg} {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db : Nat → Ts → Res}
    {i : Nat} {th : TTh} {r : Memory × List Ts × TTh} {S : AllocLabel → Prop} {ρ : Nat → Nat} {η : TEnv}
    {cx : Cx} {Rf Rs : Res} {E' : TEnv} {Tot' HP' HS' C F : Res} {cr' db' δ : Ts → Res}
    (X : TCtxX p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r) (Y : EnvAt p Eg i th (Tot i) S ρ η cx Rf Rs)
    (Z : TOutC p (gOf p k arch c i) η (stOf c.mem c.pairs th) th r E' Tot' HP' HS' C F cr' db' Rf Rs (HP i + HS)
      (cr i) (db i) δ)
    {Si : AllocLabel → Prop} {l : AllocLabel} {cl : Cell} {o : Nat} {m : Msg}
    (hc2 : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') i Si).sto l = some cl)
    (hown : cl.owner = some i) (hpf0 : Eg.pfr l = none)
    (hm : c'.mem[r.2.2.vs.coh ⟨l, o⟩]? = some m) (hl : m.loc = ⟨l, o⟩) :
    r.2.2.vs.coh ⟨l, o⟩ ∉ allProms c' := by
  have hgf := gfoot_of X Y Z
  have hPA' : PromAbove (stOf c'.mem c'.pairs r.2.2) := TermTyped.certified_promAboveSt X.cert X.e3
  intro h
  rcases (TermStepper.mem_allProms_upd X.e3 X.ho).1 h with hin | ⟨k0, thk, hki, hk, ht⟩
  · have := hPA' _ hin m hm
    rw [hl] at this
    exact Nat.lt_irrefl _ this
  · have hm0 : c.mem[r.2.2.vs.coh ⟨l, o⟩]? = some m := by
      rw [← tctx_pre X _ (X.inv.plt k0 thk _ hk ht)]; exact hm
    have hlab : m.loc.label = l := by rw [hl]
    rcases hgf.2.1 l with e | ⟨hfr0, -, -, -⟩
    · have hsE : Eg.sto m.loc.label = some cl := by rw [hlab, ← e]; exact cutSto_sub hc2
      rcases X.inv.promInCut k0 thk _ m hk ht hm0 cl hsE with ho | ⟨f, hf⟩
      · rw [hown] at ho; exact hki (Option.some.inj ho).symm
      · rw [hlab, hpf0] at hf; cases hf
    · obtain ⟨j0, hj0, -, rfl⟩ := hfr0
      have hown0 := (X.inv.fresh i th X.hth j0 hj0).2.2.2.2 _ m hm0 hlab
      exact X.inv.disj i k0 th thk _ (Ne.symm hki) X.hth hk hown0 ht

/-- **The stepper, every own published-after cell**: by the frontier before the step. -/
theorem cohNPE_stepper {c c' : Cfg} {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db : Nat → Ts → Res}
    {i : Nat} {th : TTh} {r : Memory × List Ts × TTh} {S : AllocLabel → Prop} {ρ : Nat → Nat} {η : TEnv}
    {cx : Cx} {Rf Rs : Res} {E' : TEnv} {Tot' HP' HS' C F : Res} {cr' db' δ : Ts → Res}
    (hsc : StepScopeF p k arch Sp Init MintOK c0)
    (X : TCtxX p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r) (Y : EnvAt p Eg i th (Tot i) S ρ η cx Rf Rs)
    (Z : TOutC p (gOf p k arch c i) η (stOf c.mem c.pairs th) th r E' Tot' HP' HS' C F cr' db' Rf Rs (HP i + HS)
      (cr i) (db i) δ)
    (hco : OwnCohNoProm Eg c)
    {Si : AllocLabel → Prop} {l : AllocLabel} {cl : Cell} {o : Nat} {m : Msg}
    (hc2 : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') i Si).sto l = some cl)
    (hown : cl.owner = some i)
    (hnw : ¬ WordUnit (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') i Si) ⟨l, o⟩)
    (hne : ¬ TermReadCls.EPairUnit (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') i Si) ⟨l, o⟩)
    (haf : AffAt cl.ty o) (hm : c'.mem[r.2.2.vs.coh ⟨l, o⟩]? = some m) (hl : m.loc = ⟨l, o⟩) :
    r.2.2.vs.coh ⟨l, o⟩ ∉ allProms c' := by
  cases hp : Eg.pfr l with
  | none => exact cohNPE_stepPriv X Y Z hc2 hown hp hm hl
  | some f => exact cohNPE_stepT hsc X Y Z hco hc2 hown (by rw [hp]; exact Option.some_ne_none f) hnw hne haf hm hl

/-- **`OwnCohNoProm` after a thread step** (every owner: the stepper or idle). -/
theorem cohNPE_threadT {c c' : Cfg} {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db : Nat → Ts → Res}
    {i : Nat} {th : TTh} {r : Memory × List Ts × TTh} {S : AllocLabel → Prop} {ρ : Nat → Nat} {η : TEnv}
    {cx : Cx} {Rf Rs : Res} {E' : TEnv} {Tot' HP' HS' C F : Res} {cr' db' δ : Ts → Res}
    (hsc : StepScopeF p k arch Sp Init MintOK c0)
    (X : TCtxX p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r) (Y : EnvAt p Eg i th (Tot i) S ρ η cx Rf Rs)
    (Z : TOutC p (gOf p k arch c i) η (stOf c.mem c.pairs th) th r E' Tot' HP' HS' C F cr' db' Rf Rs (HP i + HS)
      (cr i) (db i) δ)
    (hco : OwnCohNoProm Eg c) : OwnCohNoProm (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') c' := by
  intro jj thj Sj l cl o m hj' hc2 hown hpf2 hnw hne haf hm hl
  cases Nat.decEq jj i with
  | isFalse e => exact cohNPE_idleT X Y Z hco e hj' hc2 hown hpf2 hnw hne haf hm hl
  | isTrue e =>
    subst e
    rw [X.e3] at hj'
    cases hj'
    exact cohNPE_stepper hsc X Y Z hco hc2 hown hnw hne haf hm hl

end
end TermGuardA
#print axioms TermGuardA.cohNPE_of
#print axioms TermGuardA.cohNPE_idleT
#print axioms TermGuardA.cohNPE_stepT
#print axioms TermGuardA.cohNPE_stepPriv
#print axioms TermGuardA.cohNPE_stepper
#print axioms TermGuardA.cohNPE_threadT
