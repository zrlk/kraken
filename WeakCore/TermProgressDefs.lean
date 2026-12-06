import WeakCore.TermExtStep
/-!
# TermProgressDefs — the progress vocabulary: why a thread is stuck, and a thread's own moves

`StuckWhy`, `SpawnBy`, `ExtBy`, `MovesBy` and `movesBy_step`: the original statement texts, verbatim.  Shared by `TermProgress` and the
liveness system with extern and spawn moves.
-/

namespace TermProgress
open CoreLang CoreTerm TermRun TermSpawnStep TermExtStep
open WeakMem (Arch)

/-- Why thread `i` (`th`) of `c` cannot move: (u) promises out and not certifiable; (p) parked with no permit,
and no promise it could make is certifiable. -/
inductive StuckWhy (p : Prog) (k : Promises.Knobs) (arch : Arch) (c : Cfg) (i : Nat) (th : TTh) : Prop
  | uncert : th.promises ≠ [] → ¬ Certified p k arch c i → StuckWhy p k arch c i th
  | parked : (∃ x a e, th.term = .let_ x (.ext .park a) e) → th.permit = none →
      (∀ a v w, w < c.mem.size → ¬ Certified p k arch (promise c i a v w) i) → StuckWhy p k arch c i th

/-- `c'` is a spawn by thread `i` (the data of `Spawn.mk` or `Spawn.mkI` at `i`). -/
def SpawnBy (p : Prog) (c : Cfg) (i : Nat) (c' : Cfg) : Prop :=
  (∃ x f a T ts e th rt ws, c.ths[i]? = some th ∧ th.term = .let_ x (.tcall .spawn f [] a T ts) e ∧ th.promises = [] ∧
    evalAt th.env a = some (rt, ws) ∧ c' = spawnCfg c i th x e f ts T ws) ∨
  ∃ x f is a T ts e th d rt ws, c.ths[i]? = some th ∧ th.term = .let_ x (.tcall .spawnI f is a T ts) e ∧
    th.promises = [] ∧ p.find? (·.name == f) = some d ∧ evalAt th.env a = some (rt, ws) ∧
    c' = spawnT c i (spawnPar c i th x e) (spawnKidI c i th d ts ws)

/-- `c'` is an extern THREAD move of `i` (the data of `Ext.mk` at `i`, enabled): the progress vocabulary, restated. -/
def ExtBy (p : Prog) (k : Promises.Knobs) (arch : Arch) (c : Cfg) (i : Nat) (c' : Cfg) : Prop :=
  ∃ x n a e th rt ws rs, c.ths[i]? = some th ∧ th.term = .let_ x (.ext n a) e ∧
    (ExtNeedsNoProm n th → th.promises = []) ∧ ExtEnabled n th ∧ evalAt th.env a = some (rt, ws) ∧
    n.Admits i ws c.trace rs ∧ Certified p k arch (extCfg c i th x n e ws rs) i ∧ c' = wake (extCfg c i th x n e ws rs) i (relView th.vs) n ws

/-- Thread `i` has a move of its own: a certified thread step, a certified promise, a spawn, an extern step, or a
certified device-havoc step. -/
def MovesBy (p : Prog) (k : Promises.Knobs) (arch : Arch) (c : Cfg) (i : Nat) : Prop :=
  (∃ c', c' ∈ threadSteps p k arch c i ∧ Certified p k arch c' i) ∨
  (∃ a v w, i < c.ths.size ∧ w < c.mem.size ∧ Certified p k arch (promise c i a v w) i) ∨
  (∃ c', SpawnBy p c i c') ∨ (∃ c', ExtBy p k arch c i c') ∨
  (∃ c', HavocStep k arch c i c' ∧ Certified p k arch c' i)

/-- A move of thread `i` is a machine move. -/
theorem movesBy_step {p : Prog} {k : Promises.Knobs} {arch : Arch} {c : Cfg} {i : Nat}
    (h : MovesBy p k arch c i) :
    ∃ c', Step p k arch c c' ∨ TrustedStep p k arch c c' ∨ Ext p k arch c c' := by
  rcases h with ⟨c', h1, h2⟩ | ⟨a, v, w, hi, hw, hc⟩ | ⟨c', ⟨x, f, a, T, ts, e, th, rt, ws, h1, h2, h3, h5, rfl⟩ |
    ⟨x, f, is, a, T, ts, e, th, d, rt, ws, h1, h2, h3, h5, h6, rfl⟩⟩ |
    ⟨c', x, n, a, e, th, rt, ws, rs, h1, h2, h3, -, h4, h5, h6, rfl⟩ | ⟨c', hh, hc⟩
  · exact ⟨c', .inl (.thread i h1 h2)⟩
  · exact ⟨_, .inl (.prom i a v w hi hw hc)⟩
  · exact ⟨_, .inr (.inl (.ofSpawn i x f a T ts e th rt ws h1 h2 h3 h5))⟩
  · exact ⟨_, .inr (.inl (.ofSpawnI i x f is a T ts e th d rt ws h1 h2 h3 h5 h6))⟩
  · exact ⟨_, .inr (.inr (.mk i x n a e th rt ws rs h1 h2 h3 h4 h5 h6))⟩
  · obtain ⟨th, -, -, -, -, -, hth, -⟩ := hh.frame
    have hi : i < c.ths.size := by
      rcases Nat.lt_or_ge i c.ths.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at hth
    exact ⟨c', .inl (.havoc i hi hh hc)⟩

end TermProgress
#print axioms TermProgress.movesBy_step
