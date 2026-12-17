/-
# TermLiveX — liveness over the spawn machine `StepX` (2c, step 2)

`TermLiveMach.machine` is the promise machine (`TermRun.Step`) as a labelled
system, and every liveness statement of `TermLiveMach`/`TermLiveProps` is
about it; **those statements are unchanged**.  This module is new: it puts
the spawn step (`TermSpawnStep.Spawn`, `StepX := Step ∨ Spawn`) into a
labelled system and instantiates `TermLiveGrow`'s growing-system lifts.

* **Labels.**  `machineX` has the machine's labels; a spawn by parent `i` is
  labelled `(i, true)`, i.e. it is one of thread `i`'s moves, so F4's weak
  fairness covers a parent waiting at a spawn site.  Every lemma of the form
  "`(i, true)` is a thread step" therefore needs the spawn split
  (`mstepX_thr`; `SoundX.thr`).
* **`mstepX_StepX`/`StepX_mstepX`** (the analogue of `mstep_Step`/`Step_mstep`): the labelled
  steps are exactly `StepX` but a havoc move; `reachS_stepsX`: reachability gives `StepsX`.
* **`machineX_sound`**: the spawn machine is a growing sound system with
  growing step `SpawnBy` (a spawn keeps memory, keeps `CfgCoh`: parent and
  child sit at the parent's coherence views, which the barrier does not move;
  it adds exactly one thread; there is no thread maximum).
* **Consequences**: the thread count of a `StepX` run is monotone
  (`machineX_size_mono`); every infinite run with **finitely many spawns**
  (`FinGrow`: an explicit hypothesis, no longer implied by a thread bound) is
  eventually spawn-free (`machineX_ev_spawnFree`), and from that point on it
  is a run of the original `machine` (`machineX_eventually_machine`), so the
  `Step`-based results apply to the suffix as they stand.
-/
import WeakCore.TermLiveGrow
import WeakCore.TermSpawnStep

namespace TermLiveX
open CoreLang CoreTerm TermRun TermLiveProps TermLiveMach TermLiveGrow TermSpawnStep
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)
open Promises.Sim (MemExt)

/-! ## §1 The spawn step of a given parent -/

/-- Thread `i` of `c` spawns, giving `c'` (`Spawn` with the parent named). -/
def SpawnBy (p : Prog) (_k : Promises.Knobs) (_arch : Arch) (c : Cfg) (i : Nat)
    (c' : Cfg) : Prop :=
  (∃ (x f : String) (a : At) (T : Ty) (ts : List Ty) (e : Expr) (th : TTh) (rt : Ty)
    (ws : List Word), c.ths[i]? = some th ∧ th.term = .let_ x (.tcall .spawn f [] a T ts) e ∧
    th.promises = [] ∧ evalAt th.env a = some (rt, ws) ∧
    c' = spawnCfg c i th x e f ts T ws) ∨
  ∃ (x f : String) (is : List String) (a : At) (T : Ty) (ts : List Ty) (e : Expr) (th : TTh) (d : Decl)
    (rt : Ty) (ws : List Word), c.ths[i]? = some th ∧ th.term = .let_ x (.tcall .spawnI f is a T ts) e ∧
    th.promises = [] ∧ p.find? (·.name == f) = some d ∧ evalAt th.env a = some (rt, ws) ∧
    c' = spawnT c i (spawnPar c i th x e) (spawnKidI c i th d ts ws)

section Spawn
variable {p : Prog} {k : Promises.Knobs} {arch : Arch}

theorem spawn_iff {c c' : Cfg} : TrustedStep p k arch c c' ↔ ∃ i, SpawnBy p k arch c i c' := by
  constructor
  · intro h
    rcases TrustedStep.elim h with ⟨i, x, f, a, T, ts, e, th, rt, ws, h1, h2, h3, h5, h6⟩ |
        ⟨i, x, f, is, a, T, ts, e, th, d, rt, ws, h1, h2, h3, h5, h6, h7⟩
    · exact ⟨i, .inl ⟨x, f, a, T, ts, e, th, rt, ws, h1, h2, h3, h5, h6⟩⟩
    · exact ⟨i, .inr ⟨x, f, is, a, T, ts, e, th, d, rt, ws, h1, h2, h3, h5, h6, h7⟩⟩
  · rintro ⟨i, ⟨x, f, a, T, ts, e, th, rt, ws, h1, h2, h3, h5, rfl⟩ |
        ⟨x, f, is, a, T, ts, e, th, d, rt, ws, h1, h2, h3, h5, h6, rfl⟩⟩
    · exact TrustedStep.ofSpawn i x f a T ts e th rt ws h1 h2 h3 h5
    · exact TrustedStep.ofSpawnI i x f is a T ts e th d rt ws h1 h2 h3 h5 h6

/-- The barrier does not move coherence views. -/
theorem spawnS_coh (c : Cfg) (th : TTh) : (spawnS c th).vs.coh = th.vs.coh := by
  simp only [spawnS, fenceS]
  exact stepFence_coh _ _

theorem spawnCfg_size (c : Cfg) (i : Nat) (th : TTh) (x : String) (e : Expr)
    (f : String) (ts : List Ty) (T : Ty) (ws : List Word) :
    (spawnCfg c i th x e f ts T ws).ths.size = c.ths.size + 1 := by
  simp [spawnCfg, spawnT]

theorem spawnCfg_get {c : Cfg} {i : Nat} (hi : i < c.ths.size) (th : TTh) (x : String) (e : Expr)
    (f : String) (ts : List Ty) (T : Ty) (ws : List Word) (j : Nat) :
    (spawnCfg c i th x e f ts T ws).ths[j]? =
      if j = c.ths.size then some (spawnKid c i th f ts T ws)
      else if i = j then some (spawnPar c i th x e) else c.ths[j]? := by
  simp only [spawnCfg, spawnT, Array.getElem?_push, Array.set!_eq_setIfInBounds,
    Array.size_setIfInBounds, Array.getElem?_setIfInBounds, hi, ↓reduceIte]

theorem spawnTI_size (c : Cfg) (i : Nat) (th : TTh) (x : String) (e : Expr) (d : Decl) (ts : List Ty)
    (ws : List Word) : (spawnT c i (spawnPar c i th x e) (spawnKidI c i th d ts ws)).ths.size = c.ths.size + 1 := by
  simp [spawnT]

theorem spawnTI_get {c : Cfg} {i : Nat} (hi : i < c.ths.size) (th : TTh) (x : String) (e : Expr) (d : Decl)
    (ts : List Ty) (ws : List Word) (j : Nat) :
    (spawnT c i (spawnPar c i th x e) (spawnKidI c i th d ts ws)).ths[j]? =
      if j = c.ths.size then some (spawnKidI c i th d ts ws)
      else if i = j then some (spawnPar c i th x e) else c.ths[j]? := by
  simp only [spawnT, Array.getElem?_push, Array.set!_eq_setIfInBounds,
    Array.size_setIfInBounds, Array.getElem?_setIfInBounds, hi, ↓reduceIte]

/-- **What a spawn does to the lifts' quantities.** -/
theorem spawnBy_sound {c c' : Cfg} {i : Nat} (h : SpawnBy p k arch c i c') :
    MemExt c.mem c'.mem ∧ (CfgCoh c → CfgCoh c' ∧ CohLeX c c') ∧
      c.ths.size < c'.ths.size := by
  rcases h with ⟨x, f, a, T, ts, e, th, rt, ws, hth, -, -, -, rfl⟩ |
      ⟨x, f, is, a, T, ts, e, th, d, rt, ws, hth, -, -, -, -, rfl⟩
  · have hi := lt_of_get hth
    have hsz := spawnCfg_size c i th x e f ts T ws
    refine ⟨Promises.Sim.MemExt.refl _, fun hc => ⟨fun j t hj => ?_, ⟨by omega, ?_⟩⟩,
      by omega⟩
    · rw [spawnCfg_get hi] at hj
      show CohAt c.mem t.vs
      split at hj
      · cases hj
        intro b
        show (spawnS c th).vs.coh b = 0 ∨ ∃ m, c.mem[(spawnS c th).vs.coh b]? = some m ∧ m.loc = b
        rw [spawnS_coh]
        exact hc i th hth b
      · split at hj
        · cases hj
          intro b
          show (spawnS c th).vs.coh b = 0 ∨ ∃ m, c.mem[(spawnS c th).vs.coh b]? = some m ∧ m.loc = b
          rw [spawnS_coh]
          exact hc i th hth b
        · exact hc j t hj
    · intro j t t' h1 h2 b
      rw [spawnCfg_get hi] at h2
      have hj : j ≠ c.ths.size := Nat.ne_of_lt (lt_of_get h1)
      simp only [hj, ↓reduceIte] at h2
      split at h2
      · rename_i hij
        subst hij
        cases h2
        rw [hth] at h1
        cases h1
        show th.vs.coh b ≤ (spawnS c th).vs.coh b
        rw [spawnS_coh]
        exact Nat.le_refl _
      · rw [h1] at h2
        cases h2
        exact Nat.le_refl _
  · have hi := lt_of_get hth
    have hsz := spawnTI_size c i th x e d ts ws
    refine ⟨Promises.Sim.MemExt.refl _, fun hc => ⟨fun j t hj => ?_, ⟨by omega, ?_⟩⟩,
      by omega⟩
    · rw [spawnTI_get hi] at hj
      show CohAt c.mem t.vs
      split at hj
      · cases hj
        intro b
        show (spawnS c th).vs.coh b = 0 ∨ ∃ m, c.mem[(spawnS c th).vs.coh b]? = some m ∧ m.loc = b
        rw [spawnS_coh]
        exact hc i th hth b
      · split at hj
        · cases hj
          intro b
          show (spawnS c th).vs.coh b = 0 ∨ ∃ m, c.mem[(spawnS c th).vs.coh b]? = some m ∧ m.loc = b
          rw [spawnS_coh]
          exact hc i th hth b
        · exact hc j t hj
    · intro j t t' h1 h2 b
      rw [spawnTI_get hi] at h2
      have hj : j ≠ c.ths.size := Nat.ne_of_lt (lt_of_get h1)
      simp only [hj, ↓reduceIte] at h2
      split at h2
      · rename_i hij
        subst hij
        cases h2
        rw [hth] at h1
        cases h1
        show th.vs.coh b ≤ (spawnS c th).vs.coh b
        rw [spawnS_coh]
        exact Nat.le_refl _
      · rw [h1] at h2
        cases h2
        exact Nat.le_refl _

/-! ## §2 The labelled spawn machine -/

/-- The machine's labelled steps, with a spawn by parent `i` under label `(i, true)`. -/
def mstepX (p : Prog) (k : Promises.Knobs) (arch : Arch) (c : Cfg) :
    Nat × Bool → Cfg → Prop
  | (i, true), c' => mstep p k arch c (i, true) c' ∨ SpawnBy p k arch c i c'
  | (i, false), c' => mstep p k arch c (i, false) c'

/-- The spawn machine as a labelled system. -/
def machineX (p : Prog) (k : Promises.Knobs) (arch : Arch) : LSys where
  L := Nat × Bool
  S := mstepX p k arch
  actor l := some l.1
  thr i := (i, true)

/-- **The spawn split.**  A move under thread `i`'s label is a certified thread
step or a spawn by `i`. -/
theorem mstepX_thr {c c' : Cfg} {i : Nat} :
    mstepX p k arch c (i, true) c' ↔
      (c' ∈ threadSteps p k arch c i ∧ Certified p k arch c' i) ∨ SpawnBy p k arch c i c' :=
  Iff.rfl

/-- **The labelled steps are `StepX`s**; (Dev) the converse holds for every `StepX` but a havoc move (`machineX` has no
havoc label). -/
theorem mstepX_StepX {c c' : Cfg} : (∃ l, mstepX p k arch c l c') → StepX p k arch c c' := by
  rintro ⟨⟨i, (_ | _)⟩, h⟩
  · exact Or.inl (mstep_Step ⟨(i, false), h⟩)
  · rcases h with h | h
    · exact Or.inl (mstep_Step ⟨(i, true), h⟩)
    · exact Or.inr (spawn_iff.2 ⟨i, h⟩)

theorem StepX_mstepX {c c' : Cfg} (h : StepX p k arch c c') (hn : ∀ i, ¬ HavocStep k arch c i c') :
    ∃ l, mstepX p k arch c l c' := by
  rcases h with h | h
  · obtain ⟨⟨i, b⟩, hm⟩ := Step_mstep h hn
    cases b with
    | false => exact ⟨(i, false), hm⟩
    | true => exact ⟨(i, true), Or.inl hm⟩
  · obtain ⟨i, hs⟩ := spawn_iff.1 h
    exact ⟨(i, true), Or.inr hs⟩

/-- (Dev) **The labelled steps are exactly the havoc-free `StepX`s**: for a step pair with no havoc move between them
(`hn`), a labelled `machineX` step and a `StepX` are the same thing (`mstepX_StepX`, `StepX_mstepX`). -/
theorem mstepX_iff_StepX {c c' : Cfg} (hn : ∀ i, ¬ HavocStep k arch c i c') :
    (∃ l, mstepX p k arch c l c') ↔ StepX p k arch c c' :=
  ⟨mstepX_StepX, fun h => StepX_mstepX h hn⟩

/-- Reachability in `machineX` gives `StepsX`. -/
theorem reachS_stepsX {c c' : Cfg} (h : ReachS (machineX p k arch) c c') : StepsX p k arch c c' := by
  induction h with
  | refl => exact StepsG.refl _
  | step l hS _ ih => exact StepsG.step (mstepX_StepX ⟨l, hS⟩) ih

/-- (Dev) Runs of havoc-free `StepX` steps: every step is a `StepX` with no havoc move between its two configurations
(`StepsG` is not used here: its `Step` disjunct admits havoc moves). The condition is on the pair of configurations, not
on how the step was taken: an ordinary load from a device cell that reads an initial word (timestamp and view 0, a
number in range) and leaves the thread's views unchanged gives the same pair as a havoc load, so a run with such a step
is not a `StepsXN` run. `StepsXN` therefore covers fewer runs than all the behaviour without havoc moves. -/
inductive StepsXN (p : Prog) (k : Promises.Knobs) (arch : Arch) : Cfg → Cfg → Prop
  | refl (c : Cfg) : StepsXN p k arch c c
  | step {c c' c'' : Cfg} : StepX p k arch c c' → (∀ i, ¬ HavocStep k arch c i c') → StepsXN p k arch c' c'' →
      StepsXN p k arch c c''

/-- (Dev) **A havoc-free `StepX` run is a `machineX` run**: the converse of `reachS_stepsX` for runs with no havoc move
(`StepsXN`); a run with a havoc move is not a `machineX` run (`machineX` has no havoc label). It does not cover runs
with an ordinary device load that gives the same pair as a havoc load (see `StepsXN`). -/
theorem stepsXN_reachS {c c' : Cfg} (h : StepsXN p k arch c c') : ReachS (machineX p k arch) c c' := by
  induction h with
  | refl => exact ReachS.refl _
  | step hs hn _ ih =>
    obtain ⟨l, hl⟩ := StepX_mstepX hs hn
    exact ReachS.step l hl ih

/-- (Dev) The thread count never goes down along `StepsX` (a machine step keeps it, a spawn adds one). -/
theorem stepsX_size {c c' : Cfg} (h : StepsX p k arch c c') : c.ths.size ≤ c'.ths.size := by
  induction h with
  | refl => exact Nat.le_refl _
  | step hs _ ih =>
    rcases hs with hs | hs
    · cases hs with
      | thread i h1 _ => have := threadSteps_size h1; omega
      | prom i a v w _ _ _ => simpa [promise_size] using ih
      | havoc i _ h1 _ => obtain ⟨-, -, -, -, -, hsz, -⟩ := h1.stF; omega
    · obtain ⟨i, hb⟩ := spawn_iff.1 hs
      have := (spawnBy_sound hb).2.2
      omega

/-- **The spawn machine is a growing sound system.** -/
theorem machineX_sound (p : Prog) (k : Promises.Knobs) (arch : Arch) :
    SoundX (machineX p k arch) p k arch (SpawnBy p k arch) where
  mem := by
    rintro c ⟨i, (_ | _)⟩ c' h
    · exact (machine_sound p k arch).mem c (i, false) c' h
    · rcases h with h | h
      · exact (machine_sound p k arch).mem c (i, true) c' h
      · exact (spawnBy_sound h).1
  coh := by
    rintro c ⟨i, (_ | _)⟩ c' h hc
    · have h' := (machine_sound p k arch).coh c (i, false) c' h hc
      exact ⟨h'.1, CohLeX.ofCohLe h'.2⟩
    · rcases h with h | h
      · have h' := (machine_sound p k arch).coh c (i, true) c' h hc
        exact ⟨h'.1, CohLeX.ofCohLe h'.2⟩
      · exact (spawnBy_sound h).2.1 hc
  mono := by
    rintro c ⟨i, (_ | _)⟩ c' h
    · exact Nat.le_of_eq ((machine_sound p k arch).size c (i, false) c' h).symm
    · rcases h with h | h
      · exact Nat.le_of_eq ((machine_sound p k arch).size c (i, true) c' h).symm
      · exact Nat.le_of_lt (spawnBy_sound h).2.2
  thr _ _ _ := Iff.rfl
  grow _ _ _ h := (spawnBy_sound h).2.2
  actor_thr _ := rfl

/-- The size-preserving part of the spawn machine is the machine. -/
theorem restrict_machineX {c c' : Cfg} {l : Nat × Bool} :
    (restrict (machineX p k arch)).S c l c' ↔ (machine p k arch).S c l c' := by
  obtain ⟨i, b⟩ := l
  constructor
  · rintro ⟨h, hsz⟩
    cases b with
    | false => exact h
    | true =>
        rcases h with h | h
        · exact h
        · have := (spawnBy_sound h).2.2
          omega
  · intro h
    have hsz := (machine_sound p k arch).size c (i, b) c' h
    cases b with
    | false => exact ⟨h, hsz⟩
    | true => exact ⟨Or.inl h, hsz⟩

/-! ## §3 Runs of the spawn machine -/

/-- **`Run_size` for `StepX`: monotone …** -/
theorem machineX_size_mono {r : LRun (Nat × Bool)} (hr : (machineX p k arch).Run r)
    {n m : Nat} (h : n ≤ m) : (r.cfg n).ths.size ≤ (r.cfg m).ths.size :=
  runX_size_mono (machineX_sound p k arch) hr h

/-- **Every infinite `StepX` run is eventually spawn-free.** -/
theorem machineX_ev_spawnFree {r : LRun (Nat × Bool)} (hr : (machineX p k arch).Run r)
    (hF : FinGrow r) :
    Ev (fun n => ∀ i, ¬ SpawnBy p k arch (r.cfg n) i (r.cfg (n + 1))) :=
  ev_noGrow (machineX_sound p k arch) hr hF

/-- **… and from then on it is a run of the promise machine**, to which the
`Step`-based liveness results apply unchanged. -/
theorem machineX_eventually_machine {r : LRun (Nat × Bool)} (hr : (machineX p k arch).Run r)
    (hF : FinGrow r) :
    ∃ n₀, (machine p k arch).Run (shift r n₀) := by
  obtain ⟨n₀, h, -⟩ := eventually_restrict (machineX_sound p k arch) hr hF
  refine ⟨n₀, fun n => ?_⟩
  have hm : (restrict (machineX p k arch)).Move (r.cfg (n₀ + n)) (r.lbl (n₀ + n))
      (r.cfg (n₀ + n + 1)) := h n
  show (machine p k arch).Move (r.cfg (n₀ + n)) (r.lbl (n₀ + n)) (r.cfg (n₀ + n + 1))
  cases e : r.lbl (n₀ + n) with
  | none => rw [e] at hm; exact hm
  | some l => rw [e] at hm; exact restrict_machineX.1 hm

end Spawn

#print axioms spawn_iff
#print axioms spawnBy_sound
#print axioms mstepX_StepX
#print axioms StepX_mstepX
#print axioms reachS_stepsX
#print axioms stepsX_size
#print axioms mstepX_iff_StepX
#print axioms stepsXN_reachS
#print axioms machineX_sound
#print axioms restrict_machineX
#print axioms machineX_size_mono
#print axioms machineX_ev_spawnFree
#print axioms machineX_eventually_machine

end TermLiveX

/-! Axiom reports (auditor, every theorem). -/
#print axioms TermLiveX.spawnS_coh
#print axioms TermLiveX.spawnCfg_size
#print axioms TermLiveX.spawnCfg_get
#print axioms TermLiveX.mstepX_thr
