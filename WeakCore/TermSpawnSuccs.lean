import WeakCore.TermSpawnStep

/-! # TermSpawnSuccs: explorer successors for the `Spawn` step (E3)

The bounded explorer (`TermRun.successorsAll`) takes thread steps, promises and extern steps, but no
`Spawn` (a configuration step beside `Step`, `TermSpawnStep.Spawn`).  This module adds the missing
successors as a separate function, **not** wired into `successorsAll`:

* `spawnSuccs p c`: for every thread at `let x = spawn f a T ts in e` with no promises, while
  the configuration `spawnCfg …` (exactly `Spawn.mk`'s side conditions; there is no thread maximum).
* `spawnSuccs_sound`: every such successor is a `Spawn` step.
* `exploreMS`: `TermRun.exploreM`'s breadth-first search over `successors ++ spawnSuccs` (same keys,
  same bound), returning the finals, the number of configurations seen, and whether the bound cut it.

Programs that spawn (EM0, `EM0.lean`) are explored with `exploreMS`.
-/

namespace TermSpawnSuccs

open CoreLang CoreTerm TermRun TermSpawnStep
open WeakMem (Arch)

/-- The `TrustedStep` moves of thread `i` (`Trusted.Step`'s side conditions). -/
def spawnSuccsAt (p : Prog) (c : Cfg) (i : Nat) : List Cfg :=
  match c.ths[i]? with
  | some th => match th.term with
    | .let_ x (.tcall .spawn f [] a T ts) e =>
        if th.promises.isEmpty then
          match evalAt th.env a with
          | some (_, ws) => [spawnCfg c i th x e f ts T ws]
          | none => []
        else []
    | .let_ x (.tcall .spawnI f is a T ts) e =>
        if th.promises.isEmpty then
          match p.find? (·.name == f) with
          | some d =>
              match evalAt th.env a with
              | some (_, ws) => [spawnT c i (spawnPar c i th x e) (spawnKidI c i th d ts ws)]
              | none => []
          | none => []
        else []
    | _ => []
  | none => []

/-- The `Spawn` moves of every thread. -/
def spawnSuccs (p : Prog) (c : Cfg) : List Cfg :=
  (List.range c.ths.size).flatMap (spawnSuccsAt p c)

/-- **Every `spawnSuccs` successor is a `Spawn` step** (the rule has no thread maximum). -/
theorem spawnSuccs_sound {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg}
    (h : c' ∈ spawnSuccs p c) : TrustedStep p k arch c c' := by
  obtain ⟨i, -, hi⟩ := List.mem_flatMap.1 h
  unfold spawnSuccsAt at hi
  split at hi
  · rename_i th hth
    split at hi
    · rename_i x f a T ts e hterm
      split at hi
      · rename_i hc
        simp only [List.isEmpty_iff] at hc
        split at hi
        · rename_i rt ws hev
          simp only [List.mem_singleton] at hi
          subst hi
          exact TrustedStep.ofSpawn i x f a T ts e th rt ws hth hterm hc hev
        · cases hi
      · cases hi
    · rename_i x f is a T ts e hterm
      split at hi
      · rename_i hc
        simp only [List.isEmpty_iff] at hc
        split at hi
        · rename_i d hfind
          split at hi
          · rename_i rt ws hev
            simp only [List.mem_singleton] at hi
            subst hi
            exact TrustedStep.ofSpawnI i x f is a T ts e th d rt ws hth hterm hc hfind hev
          · cases hi
        · cases hi
      · cases hi
    · cases hi
  · cases hi

/-- `TermRun.exploreM` over `successors ++ spawnSuccs`: the finals, the configurations seen, and
whether the search was cut (`TermRun.exploreMT`: the depth bound or another truncation; spawn
sites are not one, their moves are offered). -/
def exploreMS (p : Prog) (k : Promises.Knobs) (arch : Arch) (b : Bounds) (fuel : Nat) (c : Cfg) :
    Explored :=
  (exploreMT (fun d => let r := successorsT p k arch b false d; (r.1 ++ spawnSuccs p d, r.2)) fuel c).1

end TermSpawnSuccs

#print axioms TermSpawnSuccs.spawnSuccs_sound
