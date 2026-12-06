import WeakCore.TermCohNPStep
/-! OwnCohNoPromAny glue at promise steps (namespace TermGuardA).
Route-independent, no `stoW`.  A promise step changes no thread's view and no cell (`EgP` only
plants frontiers at unpublished cells and adds the new footprint promise). -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain
  TermStepper TermPool
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- Every post thread of a promise step is a pre thread with the same view. -/
theorem promise_vs {c : Cfg} {j jj : Nat} {th thjj : TTh} {a : Address} {v : WeakMem.Val} {w : Ts}
    (hth : c.ths[j]? = some th) (h : (promise c j a v w).ths[jj]? = some thjj) :
    ∃ th0, c.ths[jj]? = some th0 ∧ thjj.vs = th0.vs := by
  cases Nat.decEq jj j with
  | isFalse e =>
    rw [promise_other hth e] at h
    exact ⟨thjj, h, rfl⟩
  | isTrue e =>
    subst e
    rw [(promise_inv (a := a) (v := v) (w := w) hth).2.1] at h
    cases h
    exact ⟨th, hth, rfl⟩

/-- **`OwnCohNoProm` across a promise step.**  The coherence index is an old message (`CfgCoh`; at `0`,
memory is non-empty since `w < size`).  Published before: the pre `OwnCohNoProm` and
`cohNP_promise_core`.  Unpublished before: an outstanding promise at the label is the owner's
(`promInCut`), and the owner's promises lie above its coherence (`promAbove`). -/
theorem cohNPE_promise {c : Cfg} {Eg : GEnv} {P : AllocLabel → Option Ts} {N : AllocLabel → Nat} {j : Nat}
    {th : TTh} {a : Address} {v : WeakMem.Val} {w : Ts}
    (hco : OwnCohNoProm Eg c) (hth : c.ths[j]? = some th) (hw : w < c.mem.size) (hCoh : TermLiveProps.CfgCoh c)
    (hPA : TermOverCr.PromAboveG c) (hPC : TermPtrStab.PromInCut Eg c) :
    OwnCohNoProm (EgP Eg P N j c.mem.size) (promise c j a v w) := by
  intro jj thjj S l cl o m hjj hs ho hpf hnw hne haf hm hl
  obtain ⟨th0, h0, hvs⟩ := promise_vs hth hjj
  rw [hvs] at hm ⊢
  have hsE : Eg.sto l = some cl := cutSto_sub (Eg := EgP Eg P N j c.mem.size) hs
  have hs0 : (Cut Eg jj S).sto l = some cl := cutSto_some.2 ⟨hsE, .inl ho⟩
  have hstoE : (Cut (EgP Eg P N j c.mem.size) jj S).sto l = (Cut Eg jj S).sto l := hs.trans hs0.symm
  have hmem : (promise c j a v w).mem = c.mem.push ⟨a, v, w⟩ := by
    rw [(promise_inv (a := a) (v := v) (w := w) hth).1]
  have hlt : th0.vs.coh ⟨l, o⟩ < c.mem.size := by
    rcases hCoh jj th0 h0 ⟨l, o⟩ with e | ⟨m1, hm1, -⟩
    · rw [e]; exact Nat.lt_of_le_of_lt (Nat.zero_le _) hw
    · exact TermLiveProps.lt_of_get hm1
  have hm0 : c.mem[th0.vs.coh ⟨l, o⟩]? = some m := by
    rw [← (Promises.Sim.MemExt.push c.mem ⟨a, v, w⟩).get _ hlt, ← hmem]; exact hm
  cases hp : Eg.pfr l with
  | some f =>
    exact cohNP_promise_core hth hm0 (hco jj th0 S l cl o m h0 hs0 ho (by rw [hp]; exact Option.some_ne_none f)
      (fun hw0 => hnw ((WordUnit_congr (a := ⟨l, o⟩) hstoE).2 hw0))
      (fun he => hne ((TermReadCls.EPairUnit_congr (a := ⟨l, o⟩) hstoE).2 he)) haf hm0 hl)
  | none =>
    intro hin
    rcases (TermStepper.allProms_promise hth).1 hin with hin | e
    · obtain ⟨k0, thk, hk, ht⟩ := TermStepper.mem_allProms.1 hin
      have hlab : m.loc.label = l := by rw [hl]
      rcases hPC k0 thk _ m hk ht hm0 cl (by rw [hlab]; exact hsE) with hok | ⟨f, hf⟩
      · rw [ho] at hok
        cases hok
        have e2 : thk = th0 := Option.some.inj (hk.symm.trans h0)
        subst e2
        have := hPA jj thk hk _ ht m hm0
        rw [hl] at this
        exact Nat.lt_irrefl _ this
      · rw [hlab, hp] at hf; cases hf
    · exact Nat.lt_irrefl _ (e ▸ hlt)

/-- With no outstanding promise (init; the post state of `spawnS`, whose threads carry none,
cf. `TermSpawn`'s `promInCut` field) `OwnCohNoProm` holds. -/
theorem cohNPE_noProm {Eg : GEnv} {c : Cfg} (h : TermMain.AllNoProm c) : OwnCohNoProm Eg c :=
  cohNPE_of (cohNP_init h)

end TermGuardA
#print axioms TermGuardA.promise_vs
#print axioms TermGuardA.cohNPE_promise
#print axioms TermGuardA.cohNPE_noProm
