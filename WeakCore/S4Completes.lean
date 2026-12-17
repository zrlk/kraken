import WeakCore.S4OfCheck
import WeakCore.TermProgress
import WeakCore.TermLiveCertRun
/-! # S4Completes: restricted invocations return (`handler_completes`, `handler_completes_of_check`).
Fair runs only (`FairS`, `LiveS`); the invoking thread makes no promise step.  The proof: if the invocation never
returned, the thread would stay inside it and enabled, so fairness schedules it infinitely often and its own steps
exceed the fuel, against `handler_fuel`'s bound (`S4Hand.fuel_le`).  `step_back` is a copy of
`TermLiveC.g2_step_back` (TermLiveG2, which does not ship), with its split on `j = i` done by `Nat.decEq`. -/
namespace S4Comp
open CoreLang CoreTerm TermRun TermSpawnStep TermExtStep TermLiveMach TermLiveL3 TermLiveCert TermMain TermProgress TermLiveC
open S4Fuel S4Run S4Hand HandlerS4
open TermSound (StartCallsOK)
open WeakMem (Arch Address)

variable {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : TermSound.Res} {c0 : Cfg}

/-- A non-promise `machineE` step never adds a promise: every promise after the step was already held by the same
thread index before it. -/
theorem step_back {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {l : Nat × Lbl}
    (h : mstepE p k arch c l c') (hl : l.2 ≠ .prom) :
    ∀ (j : Nat) (th' : TTh) (t : WeakMem.Ts), c'.ths[j]? = some th' → t ∈ th'.promises →
      ∃ th : TTh, c.ths[j]? = some th ∧ t ∈ th.promises := by
  have hext : TermExtStep.Ext p k arch c c' →
      ∀ (j : Nat) (th' : TTh) (t : WeakMem.Ts), c'.ths[j]? = some th' → t ∈ th'.promises →
      ∃ th : TTh, c.ths[j]? = some th ∧ t ∈ th.promises := by
    intro he j th' t hj ht
    obtain ⟨i0, th0, th1, tr, wn, wws, wv, hth0, -, hp, -, -, -, -, -, rfl⟩ := ExtArmZ.ext_shape he
    rcases TermExtStep.wake_get (TermSetTh.setC c i0 th1 tr) i0 wv wn wws j with hw | ⟨u, v, hu, hv⟩
    · rw [hw] at hj
      rcases TermSetTh.setC_get hth0 hj with ⟨rfl, rfl⟩ | ⟨-, hc⟩
      · exact ⟨th0, hth0, hp ▸ ht⟩
      · exact ⟨th', hc, ht⟩
    · rw [hv] at hj
      obtain rfl := Option.some.inj hj
      rcases TermSetTh.setC_get hth0 hu with ⟨rfl, rfl⟩ | ⟨-, hc⟩
      · exact ⟨th0, hth0, hp ▸ ht⟩
      · exact ⟨u, hc, ht⟩
  obtain ⟨i, lb⟩ := l
  cases lb with
  | thr =>
    unfold mstepE at h
    rcases h with ⟨hc', -⟩ | hsp | hex
    · intro j th' t hj ht
      obtain ⟨th, r, hth, hr, -, -, e3, ho⟩ := TermStepper.threadSteps_upd hc'
      match Nat.decEq j i with
      | isTrue hji =>
        subst hji
        rw [e3] at hj
        obtain rfl := Option.some.inj hj
        have hu := TermCert.tstep_appUp hr
        unfold TermCert.AppUp TermCert.AppUpM at hu
        exact ⟨th, hth, hu.2.2.1 t ht⟩
      | isFalse hji =>
        rw [ho j hji] at hj
        exact ⟨th', hj, ht⟩
    · intro j th' t hj ht
      rcases hsp with ⟨x, f, a, T, ts, e, th, rt, ws, hth, -, -, -, -, rfl⟩ |
          ⟨x, f, is, a, T, ts, e, th, d, rt, ws, hth, -, -, -, -, -, rfl⟩
      · rcases TermSpawnMid.spawnT_get_cases (TermSpawn.lt_of_get hth) hj with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, hc⟩
        · rw [(TermSpawnMidZ.spawnPar_hpar c j th x e).2.1] at ht
          exact ⟨th, hth, ht⟩
        · have h0 : (TermSpawnStep.spawnKid c i th f ts T ws).promises = [] := rfl
          rw [h0] at ht
          exact absurd ht (by simp)
        · exact ⟨th', hc, ht⟩
      · rcases TermSpawnMid.spawnT_get_cases (TermSpawn.lt_of_get hth) hj with ⟨rfl, rfl⟩ | ⟨-, rfl⟩ | ⟨-, -, hc⟩
        · rw [(TermSpawnMidZ.spawnPar_hpar c j th x e).2.1] at ht
          exact ⟨th, hth, ht⟩
        · have h0 : (TermSpawnStep.spawnKidI c i th d ts ws).promises = [] := rfl
          rw [h0] at ht
          exact absurd ht (by simp)
        · exact ⟨th', hc, ht⟩
    · exact hext (extBy_ext hex)
  | prom => exact absurd rfl hl
  | env => exact hext (env_ext h)

/-- `step_back` for `machineH` moves: a havoc move keeps every other thread and only shrinks the mover's
promises (unchanged, or those of a `stepStore`, `TermMem.stepStore_promSub`). -/
theorem step_backH {c c' : Cfg} {l : Nat × Lbl} (h : mstepH p k arch c l c') (hl : l.2 ≠ .prom) :
    ∀ (j : Nat) (th' : TTh) (t : WeakMem.Ts), c'.ths[j]? = some th' → t ∈ th'.promises →
      ∃ th : TTh, c.ths[j]? = some th ∧ t ∈ th.promises := by
  rcases mstepH_cases h with h | ⟨-, hh, -⟩
  · exact step_back h hl
  · intro j th' t hj ht
    rcases hh.st with hA | ⟨th0, th1, h0, h1, -, -, ho, -, -, hm⟩
    · obtain ⟨_, th1, -, h1, -, -, ho, -, -, -, hp1, -⟩ := hA.st
      match Nat.decEq j l.1 with
      | isTrue hji =>
        subst hji
        rw [h1] at hj
        obtain rfl := Option.some.inj hj
        rw [hp1] at ht; simp at ht
      | isFalse hji =>
        rw [ho j hji] at hj
        exact ⟨th', hj, ht⟩
    match Nat.decEq j l.1 with
    | isTrue hji =>
      subst hji
      rw [h1] at hj
      obtain rfl := Option.some.inj hj
      refine ⟨th0, h0, ?_⟩
      rcases hm with ⟨-, -, hp⟩ | ⟨pw, nw, b, ex, rel, th'', hs, -, hp⟩
      · exact hp ▸ ht
      · exact TermMem.stepStore_promSub hs t (hp ▸ ht)
    | isFalse hji =>
      rw [ho j hji] at hj
      exact ⟨th', hj, ht⟩

/-- `SpawnT` by cases on the term (no classical split). -/
theorem spawnT_or (t : Expr) : TermStep.SpawnT t ∨ ¬ TermStep.SpawnT t := by
  unfold TermStep.SpawnT
  split
  · exact .inl trivial
  · exact .inl trivial
  · exact .inr id

/-- (b) The bridge: inside a restricted body (no allocation/spawn, no `park`/`current`), a promise-free unfinished
thread can take a `machineE` thread move. -/
theorem thr_enabled
    (O : TermMain.ObligationsFX p k arch (fun c c' => TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0) (hk : k.storeDepRts = true) (h0 : TermMain.InitOK p k arch Init (fun _ => True) c0)
    {c : Cfg} (hreach : StepsE p k arch c0 c) {i : Nat} {th : TTh} (hth : c.ths[i]? = some th)
    (hnp : th.promises = []) (hnd : isDone th = false)
    {self : String} {kof : String → Option DeclKind} {tbl : List (String × Ty)}
    (hcore : restrictedCoreOK self kof tbl th.term = true) :
    ∃ c', mstepE p k arch c (i, .thr) c' := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN, -⟩ := ExtArmZ.machine_tokens_main_em0 O hk h0 hreach
  rcases spawnT_or th.term with hs | hs
  · obtain ⟨ρ, η, cx, hT, hi⟩ := thr_typed hN hth
    rcases spawnT_cases hT hs with ⟨x, f, a, T, ts, e, hterm⟩ | ⟨x, f, is, a, T, ts, e, hterm⟩ | ⟨x, n, a, e, hterm⟩
    · rw [hterm] at hcore; simp [restrictedCoreOK, opAllocates] at hcore
    · rw [hterm] at hcore; simp [restrictedCoreOK, opAllocates] at hcore
    · have hpk : n ≠ .park := by rintro rfl; rw [hterm] at hcore; simp [restrictedCoreOK] at hcore
      obtain ⟨rt, ws, hev⟩ := site_eval hterm hT hi a (.inr (.inr ⟨n, rfl⟩))
      -- a restricted body does not allocate: `restrictedCoreOK` refuses `isMapping` ⊇ `isAlloc`
      have hna : n.isAlloc = false := by
        cases hal : n.isAlloc
        · rfl
        · rw [hterm] at hcore
          simp [restrictedCoreOK, opAllocates, ExtName.isMapping_of_isAlloc hal] at hcore
      obtain ⟨rs, hadm⟩ := exists_admits n hna i ws c.trace
      exact ⟨_, .inr (.inr ⟨x, n, a, e, th, rt, ws, rs, hth, hterm, fun _ => hnp, .inl hpk, hev, hadm,
        ⟨_, .refl _, by rw [extCfg_noPromises hth, hnp]; rfl⟩, rfl⟩)⟩
  · have hPSc : TermScope.ProgScopeOK p = true := TermScope.ProgScopeOKW.scope O.progScope
    haveI : TermTv.ProgRetIall p :=
      ⟨fun _ hd => TermScope.noIallV_of_drf1L _ (TermScope.drf1L_of_drf1 _ (TermScope.ProgScopeOK.decl hPSc hd).2.1),
        O.dyClean⟩
    have hrs : TermScope.RunScopeI c :=
      TermScope.runDRFR_of hPSc (ExtArmZ.spLeafArms_em0 (k := k) (arch := arch) hPSc).runDRF O.runDRF0 hreach
    haveI : TermA4.ProgCkWC p := ⟨TermA4.progCkW_of_scopeW O.progScope, O.dyClean⟩
    have hne := pf_progress O.typed hN hrs hth hnd hnp hs
    obtain ⟨c', hc'⟩ := List.exists_mem_of_ne_nil _ hne
    exact ⟨c', .inl ⟨hc', c', .refl _, threadStep_promFree hth hnp hc'⟩⟩

/-! ### The invoking thread stays promise-free (no own promise step; others' steps never add one to it) -/
theorem own_noProm (h0 : InitOK p k arch Init (fun _ => True) c0) {r : LRun (machineH p k arch).L}
    (hr : (machineH p k arch).Run r) (hs : r.cfg 0 = c0) {i : Nat} (hpi : ∀ t, r.lbl t ≠ some (i, .prom)) :
    ∀ u th, (r.cfg u).ths[i]? = some th → th.promises = [] := by
  intro u
  induction u with
  | zero => intro th hth; rw [hs] at hth; exact h0.2.1 i th hth
  | succ u ih =>
    intro th' hth'
    have hmv := hr u
    cases hl : r.lbl u with
    | none =>
      rw [hl] at hmv
      have he : r.cfg (u + 1) = r.cfg u := hmv
      rw [he] at hth'; exact ih th' hth'
    | some l =>
      rw [hl] at hmv
      obtain ⟨j, lb⟩ := l
      have hm : mstepH p k arch (r.cfg u) (j, lb) (r.cfg (u + 1)) := hmv
      cases lb with
      | prom =>
        match Nat.decEq j i with
        | isTrue hj => subst hj; exact absurd hl (hpi u)
        | isFalse hj =>
          obtain ⟨a, v, w, -, -, -, he⟩ := hm
          rw [he, promise_ths_ne a v w (Ne.symm hj)] at hth'
          exact ih th' hth'
      | thr | env =>
        refine List.eq_nil_iff_forall_not_mem.2 fun t ht => ?_
        obtain ⟨th, hth, ht'⟩ := step_backH hm (fun e => by cases e) i th' t hth' ht
        rw [ih th hth] at ht'
        exact List.not_mem_nil ht'

/-! ### Counting -/
theorem ownStepsD_mono' {r : LRun (machineH p k arch).L} {i n : Nat} (d : Nat) :
    ∀ e, TermLiveRel.ownStepsDH r i n d ≤ TermLiveRel.ownStepsDH r i n (d + e)
  | 0 => Nat.le_refl _
  | e + 1 => Nat.le_trans (ownStepsD_mono' d e) (Nat.le_add_right _ _)

theorem ownSteps_unbounded' {r : LRun (machineH p k arch).L} {h n₀ : Nat}
    (ho : Often (fun n => r.lbl n = some (h, .thr))) : ∀ K, ∃ n, n₀ ≤ n ∧ K ≤ TermLiveRel.ownStepsH r h n₀ n := by
  intro K
  induction K with
  | zero => exact ⟨n₀, Nat.le_refl _, Nat.zero_le _⟩
  | succ K ih =>
    obtain ⟨n, hn, hK⟩ := ih
    obtain ⟨m, hm, hlm⟩ := ho n
    refine ⟨m + 1, by omega, ?_⟩
    have h1 := own_thr (Nat.le_trans hn hm) hlm
    have h2 : TermLiveRel.ownStepsH r h n₀ n ≤ TermLiveRel.ownStepsH r h n₀ m := by
      unfold TermLiveRel.ownStepsH
      rw [show m - n₀ = (n - n₀) + (m - n) by omega]; exact ownStepsD_mono' _ _
    omega

/-! ### The return point: decidable `OverAt`, and the first one -/
theorem overAt_or {L : Type} (r : LRun L) (i n u : Nat) : OverAt r i n u ∨ ¬ OverAt r i n u := by
  unfold OverAt doneAt
  match Nat.decLt (depthAt (r.cfg u) i) (depthAt (r.cfg (n + 1)) i) with
  | isTrue h => exact .inl (.inl h)
  | isFalse h =>
    cases ht : (r.cfg u).ths[i]? with
    | none => exact .inr fun hc => hc.elim h (fun ⟨_, h1, _⟩ => by cases h1)
    | some th =>
      cases hd : isDone th with
      | true => exact .inl (.inr ⟨th, rfl, hd⟩)
      | false => exact .inr fun hc => hc.elim h (fun ⟨_, h1, h2⟩ => by cases h1; rw [hd] at h2; cases h2)

/-- Up to `N`: still inside, or the invocation has returned at a first point. -/
theorem inside_or_returns {L : Type} (r : LRun L) (i n : Nat) :
    ∀ N, (∀ v, n < v → v ≤ N → ¬ OverAt r i n v) ∨ ∃ m, ReturnsAt r i n m
  | 0 => .inl fun v h1 h2 => absurd h1 (by omega)
  | N + 1 => by
    rcases inside_or_returns r i n N with hin | hret
    · rcases overAt_or r i n (N + 1) with ho | ho
      · match Nat.decLt n (N + 1) with
        | isTrue hlt => exact .inr ⟨N + 1, hlt, fun u h1 h2 => hin u h1 (by omega), ho⟩
        | isFalse hge => exact .inl fun v h1 h2 => absurd h1 (by omega)
      · refine .inl fun v h1 h2 => ?_
        rcases Nat.lt_or_ge v (N + 1) with hv | hv
        · exact hin v h1 (by omega)
        · obtain rfl : v = N + 1 := by omega
          exact ho
    · exact .inr hret

end S4Comp

namespace HandlerS4
open CoreLang CoreTerm TermRun TermSpawnStep TermExtStep TermLiveMach TermLiveL3 TermLiveCert TermMain TermProgress
open S4Fuel S4Run S4Hand S4Comp
open TermSound (StartCallsOK)
open WeakMem (Arch)

/-- The companion of `handler_completes` over `machineH` runs (`machineE` plus havoc moves of device cells). -/
theorem handler_completes_H {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : TermSound.Res} {c0 : Cfg}
    (O : TermMain.ObligationsFX p k arch (fun c c' => TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0) (hk : k.storeDepRts = true) (h0 : TermMain.InitOK p k arch Init (fun _ => True) c0)
    (hR : RestrictedCoreProg p) (hS : StartCallsOK p c0)
    {h : Decl} (hh : h ∈ p) {f s : Nat} {ro : Bool} {lp : Option Nat} (hkd : h.kind = .restricted f s ro lp)
    (r : LRun (machineH p k arch).L) (D : Nat → Option Nat) (hr : (machineH p k arch).Run r) (hs : r.cfg 0 = c0)
    {i n : Nat} (hpi : ∀ t, r.lbl t ≠ some (i, .prom)) (hf : FairS (machineE p k arch) r D)
    (hl : LiveS r D i) (he : InvokesH p r i h n) :
    ∃ m, ReturnsAt r i n m ∧ TermLiveRel.ownStepsH r i (n + 1) m ≤ f := by
  -- `P N`: no return point in `(n, N]`
  let P : Nat → Prop := fun N => ∀ v, n < v → v ≤ N → ¬ OverAt r i n v
  have hnP : ¬ Often P := by
    intro hP
    have hall : ∀ m, InsideUntil r i n m := fun m u h1 _ => by
      obtain ⟨N, hN, hPN⟩ := hP u; exact hPN u h1 hN
    have hE := entry O hk h0 hR hS hh hkd hr hs he
    have hen : Ev (fun u => ∃ c', (machineE p k arch).S (r.cfg u) ((machineE p k arch).thr i) c') := by
      refine ⟨n + 1, fun u hu => ?_⟩
      obtain ⟨th, D', cc, ds, hth, hI, -, -⟩ :=
        (core O hk h0 hR hr hs hE (hall (u + 1)) (u - (n + 1)) (by omega)).2 (by omega)
      rw [show n + 1 + (u - (n + 1)) = u by omega] at hth
      have hreach := machineH_run_stepsE hr u
      rw [hs] at hreach
      have hnd : isDone th = false := by
        cases hd : isDone th
        · rfl
        · exact absurd (.inr ⟨th, hth, hd⟩) (hall (u + 1) u (by omega) (by omega))
      obtain ⟨c', hc'⟩ := thr_enabled O hk h0 hreach hth (own_noProm h0 hr hs hpi u th hth) hnd hI.1.2.1
      exact ⟨c', hc'⟩
    obtain ⟨N, hN, hK⟩ := ownSteps_unbounded' (n₀ := n + 1) (hf.weak i hl hen) (f + 1)
    have := fuel_le O hk h0 hR hS hh hkd hr hs he N (hall N)
    omega
  obtain ⟨N, hN⟩ := not_often hnP
  rcases inside_or_returns r i n N with hin | ⟨m, hm⟩
  · exact absurd hin (hN N (Nat.le_refl _))
  · exact ⟨m, hm, fuel_le O hk h0 hR hS hh hkd hr hs he m hm.2.1⟩


/-- The companion of `handler_completes_of_check` over `machineH` runs (`machineE` plus havoc moves of device cells). -/
theorem handler_completes_of_check_H {p k arch Init c0}
  (O : TermMain.ObligationsFX p k arch (fun c c' => TermSpawnStep.TrustedStep p k arch c c' ∨ Ext p k arch c c') Init (fun _ => True) c0)
  (hk : k.storeDepRts = true) (h0 : TermMain.InitOK p k arch Init (fun _ => True) c0) (hc : checkProg p = .ok ())
  (hS : StartCallsOK p c0)
  {h : Decl} (hh : h ∈ p) {f s ro lp} (hkd : h.kind = .restricted f s ro lp)
  (r : LRun (machineH p k arch).L) (D : Nat → Option Nat) (hr : (machineH p k arch).Run r) (hs : r.cfg 0 = c0)
  {i n} (hpi : ∀ t, r.lbl t ≠ some (i, .prom)) (hf : FairS (machineE p k arch) r D) (hl : LiveS r D i)
  (he : InvokesH p r i h n) : ∃ m, ReturnsAt r i n m ∧ TermLiveRel.ownStepsH r i (n + 1) m ≤ f :=
  handler_completes_H O hk h0 (TermSound.RestrictedProg.core (Complete.checkProg_restricted hc ⟨h, hh, f, s, ro, lp, hkd⟩)) hS hh
    hkd r D hr hs hpi hf hl he


/-- **Handler completion.** Every invocation of a restricted function `h` (declared `restricted[fuel f, …]`) — a
`call` of `h`, a `callc` of a code value naming `h`, or, when `h` has no batch loop, a tail call of `h` (also the first
move of a thread spawned on `h`) — returns, and it does so within `f` moves of its own thread after the invoking move
(moves of other threads, promise steps and environment moves are not counted), on every fair run of a checked program
in which the invoking thread stays live and makes no promise step; other threads may promise. A run is fair if every
live thread that can move from some point on is scheduled infinitely often, and a thread that can make progress
infinitely often does so infinitely often (`FairS`; `LiveS`: the thread exists and is not crashed). NOT covered: a
tail call of a function with a batch loop (`loop B`), and a thread that starts inside `h` without an invoking move. No
bound on the `stack` budget is proved. On the real machine: the invocation returns within `f` own steps, or the
execution aborts first; the model never aborts on a checked program, and the abort source is the compiler's lowering
(e.g. checked `Int` addition overflow, or a stack overflow). Holds for starts whose threads obey the checker's
call-site rule for `loop` functions in their own code (`StartCallsOK`; the checker sees only declaration bodies; the
shipped starts satisfy it when `main` and `setup` are not `loop` functions). -/
theorem handler_completes {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : TermSound.Res} {c0 : Cfg}
    (O : TermMain.ObligationsFX p k arch (fun c c' => TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0) (hk : k.storeDepRts = true) (h0 : TermMain.InitOK p k arch Init (fun _ => True) c0)
    (hR : RestrictedCoreProg p) (hS : StartCallsOK p c0)
    {h : Decl} (hh : h ∈ p) {f s : Nat} {ro : Bool} {lp : Option Nat} (hkd : h.kind = .restricted f s ro lp)
    (r : LRun (machineE p k arch).L) (D : Nat → Option Nat) (hr : (machineE p k arch).Run r) (hs : r.cfg 0 = c0)
    {i n : Nat} (hpi : ∀ t, r.lbl t ≠ some (i, .prom)) (hf : FairS (machineE p k arch) r D)
    (hl : LiveS r D i) (he : Invokes p r i h n) :
    ∃ m, ReturnsAt r i n m ∧ TermLiveRel.ownSteps r i (n + 1) m ≤ f :=
  by simp only [TermLiveRel.ownSteps_eq_H]; exact handler_completes_H O hk h0 hR hS hh hkd r D (TermLiveCert.machineH_run_of_E hr) hs hpi hf hl he

/-- Handler completion, for checked programs: as `handler_completes`, with the restricted-rules hypothesis replaced by
the checker's verdict. Holds for starts whose threads obey the checker's call-site rule for `loop` functions in their
own code (`StartCallsOK`; the checker sees only declaration bodies; the shipped starts satisfy it when `main` and
`setup` are not `loop` functions). -/
theorem handler_completes_of_check {p k arch Init c0}
  (O : TermMain.ObligationsFX p k arch (fun c c' => TermSpawnStep.TrustedStep p k arch c c' ∨ Ext p k arch c c') Init (fun _ => True) c0)
  (hk : k.storeDepRts = true) (h0 : TermMain.InitOK p k arch Init (fun _ => True) c0) (hc : checkProg p = .ok ())
  (hS : StartCallsOK p c0)
  {h : Decl} (hh : h ∈ p) {f s ro lp} (hkd : h.kind = .restricted f s ro lp)
  (r : LRun (machineE p k arch).L) (D : Nat → Option Nat) (hr : (machineE p k arch).Run r) (hs : r.cfg 0 = c0)
  {i n} (hpi : ∀ t, r.lbl t ≠ some (i, .prom)) (hf : FairS (machineE p k arch) r D) (hl : LiveS r D i)
  (he : Invokes p r i h n) : ∃ m, ReturnsAt r i n m ∧ TermLiveRel.ownSteps r i (n + 1) m ≤ f :=
  by simp only [TermLiveRel.ownSteps_eq_H]; exact handler_completes_of_check_H O hk h0 hc hS hh hkd r D (TermLiveCert.machineH_run_of_E hr) hs hpi hf hl he

end HandlerS4

#print axioms HandlerS4.handler_completes
#print axioms HandlerS4.handler_completes_of_check
#print axioms HandlerS4.handler_completes_H
#print axioms HandlerS4.handler_completes_of_check_H
