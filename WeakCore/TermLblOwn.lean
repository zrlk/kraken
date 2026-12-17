import WeakCore.TermExtStep
import WeakCore.TermNoHold
import WeakCore.TermSpawnMid
import WeakCore.TermLiveHeld
import WeakCore.TermStepper
/-! A thread's labels do not depend
on what other threads allocate.  Along every run (machine steps, spawns, extern steps) the label base is constant, and a
label a thread step allocates is `freshLabel` of that base, the thread's own index and one of its own counts. -/

namespace TermLblOwn
open CoreLang CoreTerm TermRun TermSpawnStep TermExtStep TermStep
open WeakMem (Arch)

/-- (c) Thread `0`'s first label is the base. -/
theorem freshLabel_zero_zero (b n : Nat) : freshLabel b n 0 0 = b := by
  have h : (freshLabel b n 0 0 : Nat) = b + 2 * 0 := freshLabel_zero_next b n 0
  exact h.trans (Nat.add_zero b)

/-- **The main thread's first label**: the main thread's first allocation at a start `c0` is `c0.lbase` (the code labels
`[0, c0.lbase)` lie below it; at `startW p` that is `p.length`). -/
theorem freshLabel_main (c0 : Cfg) (n : Nat) : freshLabel c0.lbase n 0 0 = c0.lbase := freshLabel_zero_zero _ _

/-- A machine step keeps the label base. -/
theorem step_lbase {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} (h : Step p k arch c c') :
    c'.lbase = c.lbase := by
  cases h with
  | thread i h1 _ => exact (TermStep.threadSteps_lbase h1).1
  | prom i a v w _ _ _ => exact TermNoHold.promise_lbase c i a v w
  | havoc i _ hh _ => obtain ⟨_, _, rfl⟩ := hh.cfg; rfl

/-- A spawn keeps the label base. -/
theorem trustedStep_lbase {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg}
    (h : TrustedStep p k arch c c') : c'.lbase = c.lbase := by
  rcases h.elim with ⟨_, _, _, _, _, _, _, _, _, _, -, -, -, -, -, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, -, -, -, -, rfl⟩ <;> rfl

/-- **The label base is constant along every `StepsE` run.** -/
theorem stepsE_lbase {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg}
    (h : StepsE p k arch c c') : c'.lbase = c.lbase :=
  stepsG_pres (P := fun x => x.lbase = c.lbase)
    (fun _ _ hs e => (step_lbase hs).trans e)
    (fun _ _ hs e => (hs.elim (fun h => trustedStep_lbase h) (fun h => (Ext.frame h).2.2.1)).trans e)
    h rfl

/-- **A thread's count-range labels are its own**: a label in thread `i`'s range `FreshIn (gOf … c i) n n'` (an
arithmetic condition: `freshLabel` of the base, `i` and a count `n ≤ j < n'`) does not depend on the stripe argument [`n` is the retired constant 1: no bound on threads or labels]
(`freshLabel_n`).  What a step allocates is `threadStep_new_label` below. -/
theorem freshIn_own {p : Prog} {k : Promises.Knobs} {arch : Arch} {c : Cfg} {i n n' : Nat} {l : WeakMem.AllocLabel}
    (h : FreshIn (gOf p k arch c i) n n' l) : ∃ j, n ≤ j ∧ j < n' ∧ ∀ m, l = freshLabel c.lbase m i j := by
  obtain ⟨j, h1, h2, e⟩ := h
  exact ⟨j, h1, h2, fun m => e.trans (freshLabel_n _ _ _ _ _)⟩

/-- **Whole runs**: on a run from `c0`, a label in thread `i`'s count range at `c` is
`freshLabel c0.lbase _ i j` for one of `i`'s own counts `j` (the base never changes along a run). -/
theorem run_label_own {p : Prog} {k : Promises.Knobs} {arch : Arch} {c0 c : Cfg} {i n n' : Nat}
    {l : WeakMem.AllocLabel} (hr : StepsE p k arch c0 c) (h : FreshIn (gOf p k arch c i) n n' l) :
    ∃ j, n ≤ j ∧ j < n' ∧ ∀ m, l = freshLabel c0.lbase m i j := by
  obtain ⟨j, h1, h2, e⟩ := freshIn_own h
  exact ⟨j, h1, h2, fun m => (stepsE_lbase hr) ▸ e m⟩

/-- **Every label in a thread's count range on a run from `c0` is at or above `c0.lbase`** (with
`run_new_label`: no step allocates below the base, so with `c0.lbase = p.length` no allocation hits a code label). -/
theorem run_label_ge {p : Prog} {k : Promises.Knobs} {arch : Arch} {c0 c : Cfg} {i n n' : Nat}
    {l : WeakMem.AllocLabel} (hr : StepsE p k arch c0 c) (h : FreshIn (gOf p k arch c i) n n' l) :
    c0.lbase ≤ l := by
  obtain ⟨j, -, -, e⟩ := run_label_own hr h
  rw [e 0]
  exact Nat.le_trans (Nat.le_add_right _ j) (le_freshLabel c0.lbase 0 i j)

/-- **The main thread's first label at any start whose base is the number of declarations.** -/
theorem freshLabel_main_of {p : Prog} {c0 : Cfg} (h : c0.lbase = p.length) (n : Nat) :
    freshLabel c0.lbase n 0 0 = p.length := (freshLabel_main c0 n).trans h

/-- **A start constructor**: any configuration `c`, with its base set to the number of declarations of `p`. -/
def withCodeBase (p : Prog) (c : Cfg) : Cfg := { c with lbase := p.length }

theorem withCodeBase_lbase (p : Prog) (c : Cfg) : (withCodeBase p c).lbase = p.length := rfl

/-- **The link: what a thread step allocates.**  A step of thread `i` that is not a store-like step (`AppTerm`:
`store`, `xchg*`, `bufInit`, `stl*`, `fetch`, `stp`, `cas`, `casp`, the steps that may append at an existing cell)
appends memory messages only at the thread's next label `freshLabel c.lbase _ i th.nalloc`. -/
theorem threadStep_new_label {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {i : Nat} {th : TTh}
    (hth : c.ths[i]? = some th) (hA : ¬ TermLiveHeld.AppTerm th.term) (hpl : PromLt (stOf c.mem c.pairs th))
    (hs : c' ∈ threadSteps p k arch c i) {t : WeakMem.Ts} {m : WeakMem.Msg} (hn : TermLiveHeld.NewAt c.mem c'.mem t m)
    (n : Nat) : m.loc.label = freshLabel c.lbase n i th.nalloc := by
  unfold threadSteps at hs
  rw [hth] at hs
  obtain ⟨⟨mem', pairs', th'⟩, hr, rfl⟩ := List.mem_map.1 hs
  exact (TermLiveHeld.tstep_new_label hA hpl hr hn).trans (freshLabel_n _ _ _ _ _)

/-- **The link along a run**: on a run from `c0`, such a step appends only at `freshLabel c0.lbase _ i th.nalloc`,
a label at or above `c0.lbase` (so, with `c0.lbase = p.length`, never a code label). -/
theorem run_new_label {p : Prog} {k : Promises.Knobs} {arch : Arch} {c0 c c' : Cfg} {i : Nat} {th : TTh}
    (hr : StepsE p k arch c0 c) (hth : c.ths[i]? = some th) (hA : ¬ TermLiveHeld.AppTerm th.term)
    (hpl : PromLt (stOf c.mem c.pairs th)) (hs : c' ∈ threadSteps p k arch c i) {t : WeakMem.Ts} {m : WeakMem.Msg}
    (hn : TermLiveHeld.NewAt c.mem c'.mem t m) :
    (∀ n, m.loc.label = freshLabel c0.lbase n i th.nalloc) ∧ c0.lbase ≤ m.loc.label := by
  have h := threadStep_new_label hth hA hpl hs hn
  rw [stepsE_lbase hr] at h
  refine ⟨h, ?_⟩
  rw [h 0]
  exact Nat.le_trans (Nat.le_add_right _ _) (le_freshLabel c0.lbase 0 i th.nalloc)

/-! ## `PromLt` along every run from a start with no promises (untyped) -/

open TermSys (AllPromLt)

/-- A machine step keeps `AllPromLt`: a thread step's promises shrink and memory grows (`tstep_ext`). -/
theorem allPromLt_step {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} (h : Step p k arch c c')
    (hl : AllPromLt c) : AllPromLt c' := by
  cases h with
  | thread i h1 _ =>
      obtain ⟨th, r, hth, hr, e1, -, e3, ho⟩ := TermStepper.threadSteps_upd h1
      have hx := TermLiveProps.tstep_ext _ _ _ _ r hr
      exact TermStepper.AllPromLt_thread hl hth e3 ho (fun t ht => hx.prom t ht) (by rw [e1]; exact hx.mem.size)
  | prom i a v w hi _ _ =>
      exact TermStepper.AllPromLt_promise hl (Array.getElem?_eq_getElem hi)
  | havoc i _ hh _ =>
      obtain ⟨th, -, hth, -, -, -, hoth, -⟩ := hh.stF
      -- same proof as `TermPairLayout.havoc_grow` (not imported here); merge into `TermCert` at the rebase
      obtain ⟨th', hth', hm, hsub⟩ := TermCert.havoc_keep
        (fun m _ P => TermCert.MemExt c.mem m ∧ ∀ t ∈ P, t ∈ th.promises) hh hth
        ⟨TermCert.MemExt.rfl' _, fun _ h => h⟩ (fun _ _ _ _ _ _ hs hq =>
          ⟨hq.1.trans (TermFul.stepStore_ful hs).1, fun t ht => hq.2 t ((TermFul.stepStore_ful hs).2.1.subset ht)⟩)
        fun _ _ _ _ _ => ⟨TermCert.memExt_allocBufL _ _ _, fun _ h => by simp at h⟩
      exact TermStepper.AllPromLt_thread hl hth hth' hoth hsub (TermFul.memExt_size hm)

/-- Replacing thread `i` by a thread with its promises and appending one with none keeps `AllPromLt`. -/
theorem allPromLt_spawnT {c : Cfg} {i : Nat} {th par kid : TTh} (hl : AllPromLt c) (hth : c.ths[i]? = some th)
    (hp : par.promises = th.promises) (hk : kid.promises = []) : AllPromLt (spawnT c i par kid) := by
  intro j x t hj ht
  rcases TermSpawnMid.spawnT_get_cases (TermLiveProps.lt_of_get hth) hj with ⟨-, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, hj'⟩
  · rw [hp] at ht; exact hl _ _ _ hth ht
  · rw [hk] at ht; cases ht
  · exact hl _ _ _ hj' ht

/-- A spawn keeps `AllPromLt`. -/
theorem allPromLt_trusted {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg}
    (h : TrustedStep p k arch c c') (hl : AllPromLt c) : AllPromLt c' := by
  rcases h.elim with ⟨_, _, _, _, _, _, _, _, _, _, hth, -, -, -, -, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, _, _, _, _, hth, -, -, -, -, -, rfl⟩ <;> exact allPromLt_spawnT hl hth rfl rfl

/-- Same memory and every thread's promises unchanged keeps `AllPromLt`. -/
theorem allPromLt_of_proms {c c' : Cfg} (hl : AllPromLt c) (hm : c'.mem = c.mem)
    (hp : ∀ j : Nat, c'.ths[j]?.map (fun t : TTh => t.promises) = c.ths[j]?.map (fun t : TTh => t.promises)) : AllPromLt c' := by
  intro j x t hj ht
  have e := hp j
  rw [hj] at e
  cases hc : c.ths[j]? with
  | none => rw [hc] at e; cases e
  | some z =>
      rw [hc] at e
      have ez : x.promises = z.promises := Option.some.inj e
      rw [hm]; exact hl j z t hc (ez ▸ ht)

/-- `wake` keeps every thread's promises. -/
theorem wake_proms (c : Cfg) (i : Nat) (v : WeakMem.Ts) (n : ExtName) (ws : List Word) (j : Nat) :
    (wake c i v n ws).ths[j]?.map (fun t : TTh => t.promises) = c.ths[j]?.map (fun t : TTh => t.promises) := by
  have h := congrArg (Option.map Prod.snd) (wake_termProm c i v n ws j)
  simpa [Option.map_map, Function.comp_def] using h

/-- `extCfg` keeps every thread's promises. -/
theorem extCfg_proms {c : Cfg} {i : Nat} {th : TTh} (hth : c.ths[i]? = some th) (x : String) (n : ExtName)
    (e : Expr) (ws rs : List Word) (j : Nat) :
    (extCfg c i th x n e ws rs).ths[j]?.map (fun t : TTh => t.promises) = c.ths[j]?.map (fun t : TTh => t.promises) := by
  have hi := TermLiveProps.lt_of_get hth
  by_cases hij : j = i
  · subst hij
    have he : c.ths[j] = th := Option.some.inj ((Array.getElem?_eq_getElem hi).symm.trans hth)
    unfold extCfg curCfg; split <;> (try split) <;> simp [Array.set!, hi, he]
  · unfold extCfg curCfg; split <;> (try split) <;> simp [Array.set!, Ne.symm hij]

/-- An extern step keeps `AllPromLt`. -/
theorem allPromLt_ext {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} (h : Ext p k arch c c')
    (hl : AllPromLt c) : AllPromLt c' := by
  have hm := (Ext.frame h).1
  obtain ⟨i, x, n, a, e, th, rt, ws, rs, hth, -, -, -, -, -, rfl⟩ := h.elim
  exact allPromLt_of_proms hl hm (fun j => (wake_proms _ _ _ _ _ j).trans (extCfg_proms hth x n e ws rs j))

/-- **`PromLt` along every run from a start with no promises** (machine steps, spawns, extern steps; no typing). -/
theorem run_promLt {p : Prog} {k : Promises.Knobs} {arch : Arch} {c0 c : Cfg}
    (hr : StepsE p k arch c0 c) (h0 : ∀ (i : Nat) (th : TTh), c0.ths[i]? = some th → th.promises = []) :
    AllPromLt c :=
  stepsG_pres (P := AllPromLt) (fun _ _ hs hl => allPromLt_step hs hl)
    (fun _ _ hs hl => hs.elim (fun h => allPromLt_trusted h hl) (fun h => allPromLt_ext h hl))
    hr (TermStepper.AllPromLt_init h0)

/-- `run_new_label` from a start with no promises: no `PromLt` hypothesis. -/
theorem run_new_label0 {p : Prog} {k : Promises.Knobs} {arch : Arch} {c0 c c' : Cfg} {i : Nat} {th : TTh}
    (hr : StepsE p k arch c0 c) (h0 : ∀ (j : Nat) (tj : TTh), c0.ths[j]? = some tj → tj.promises = [])
    (hth : c.ths[i]? = some th) (hA : ¬ TermLiveHeld.AppTerm th.term) (hs : c' ∈ threadSteps p k arch c i)
    {t : WeakMem.Ts} {m : WeakMem.Msg} (hn : TermLiveHeld.NewAt c.mem c'.mem t m) :
    (∀ n, m.loc.label = freshLabel c0.lbase n i th.nalloc) ∧ c0.lbase ≤ m.loc.label :=
  run_new_label hr hth hA (fun t ht => run_promLt hr h0 i th t hth ht) hs hn

end TermLblOwn

#print axioms TermLblOwn.step_lbase
#print axioms TermLblOwn.trustedStep_lbase
#print axioms TermLblOwn.stepsE_lbase
#print axioms TermLblOwn.freshIn_own
#print axioms TermLblOwn.run_label_own
#print axioms TermLblOwn.freshLabel_zero_zero
#print axioms TermLblOwn.freshLabel_main
#print axioms TermLblOwn.run_label_ge
#print axioms TermLblOwn.freshLabel_main_of
#print axioms TermLblOwn.withCodeBase_lbase
#print axioms TermLblOwn.threadStep_new_label
#print axioms TermLblOwn.run_new_label
#print axioms TermLblOwn.allPromLt_step
#print axioms TermLblOwn.allPromLt_trusted
#print axioms TermLblOwn.allPromLt_ext
#print axioms TermLblOwn.run_promLt
#print axioms TermLblOwn.run_new_label0
