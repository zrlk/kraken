/-
# TermLiveXM0

There is no thread maximum and no `Cfg.cap`; `machineXC` is now the spawn machine `machineX` itself (kept, with its
headlines, for the `ULive` statements that name it):

* `machineXC`: the spawn machine (`mstepX p k arch`); `machineXC_sound`: a growing sound system, every field from
  `machineX_sound`.
* `reachS_stepsXC`: reachability gives `StepsX p k arch` (`reachS_stepsX`).
* `exploreGXC`/`spGraphC` are retired: the explorer's thread limit is the search knob `maxThreads` of
  `TermLiveXE.exploreGX`, not a configuration field.
-/
import WeakCore.TermLiveXE
import WeakCore.TermLiveM0

namespace TermLiveXM0
open CoreLang CoreTerm TermRun TermSmoke TermLiveProps TermLiveMach TermLiveGrow TermSpawnStep
open TermLiveX TermLiveXE TermLive
open WeakMem (Arch)

/-- The spawn machine: the same as `machineX`, with no thread maximum to read off. -/
def machineXC (p : Prog) (k : Promises.Knobs) (arch : Arch) : LSys where
  L := Nat × Bool
  S c l c' := mstepX p k arch c l c'
  actor l := some l.1
  thr i := (i, true)

section M0
variable {p : Prog} {k : Promises.Knobs} {arch : Arch}

/-- **The spawn machine is a growing sound system.** -/
theorem machineXC_sound (p : Prog) (k : Promises.Knobs) (arch : Arch) :
    SoundX (machineXC p k arch) p k arch (fun c i c' => SpawnBy p k arch c i c') where
  mem c l c' h := (machineX_sound p k arch).mem c l c' h
  coh c l c' h := (machineX_sound p k arch).coh c l c' h
  mono c l c' h := (machineX_sound p k arch).mono c l c' h
  thr c i c' := (machineX_sound p k arch).thr c i c'
  grow c i c' h := (machineX_sound p k arch).grow c i c' h
  actor_thr _ := rfl

/-- Reachability in `machineXC` gives `StepsX` ((Dev) not conversely: `machineXC` has no havoc label). -/
theorem reachS_stepsXC {c c' : Cfg} (h : ReachS (machineXC p k arch) c c') : StepsX p k arch c c' :=
  reachS_stepsX h

/-- (Dev) **A havoc-free `StepX` run is a `machineXC` run** (`stepsXN_reachS`; `machineXC` has the steps of
`machineX`). The same restriction as `stepsXN_reachS`: runs with an ordinary device load that gives the same pair as a
havoc load are not covered (see `StepsXN`). -/
theorem stepsXN_reachSC {c c' : Cfg} (h : StepsXN p k arch c c') : ReachS (machineXC p k arch) c c' :=
  stepsXN_reachS h

end M0


#print axioms machineXC_sound
#print axioms reachS_stepsXC
#print axioms stepsXN_reachSC

end TermLiveXM0
