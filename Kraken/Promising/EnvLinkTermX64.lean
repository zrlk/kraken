/-
Termination on the Promising machine through the environment, x64 (design note
`Kraken/Promising/EnvWP.md`,
"Termination").

`env_link_halt` constrains the promise-free runs that reach `endPc`; it says
nothing about runs that never get there. From a *total* environment judgment
(`Eventually (instrStepEnv (lastWrite L)) P` from the start) this file proves
two statements about the promise-free one-thread machine (`fuel` arbitrary:
it does not affect a promise-free step, `Kraken.Promising.SeqLinkTerm`):

- `env_link_no_div` (no hypothesis beyond `env_link_halt`'s, minus `hstop`):
  `Eventually (StepPF A fuel) (EndIn L endPc P)` from the start
  configuration. Every maximal promise-free run either reaches a
  configuration whose thread is at `endPc` with `P` holding (for an
  environment state related to the memory), or **stops** before (has no
  promise-free successor). There is no infinite promise-free run, and some
  `n` bounds the length of every run before it reaches `endPc` or stops
  (`eventually_stepPF_bounded`). A stopped run is one whose thread faults: the
  adapter turns an `undefined` register/flags value, or a line-crossing vector
  piece, into `.fault`, while `AllEnv` lets the value be arbitrary.
- `env_link_terminates`: with `hstuck` (no environment step at `endPc`, as
  `env_link_halt_safe`) and `DirsNoFaultLW L e` (the adapter's tree of every
  directive of the text has no fault leaf wherever `lastWrite L` runs it;
  `dirs_no_fault_lw p hS` from `SharedEnv.Layout.Aligned L`), `Eventually (StepPF' A fuel)
  (EndIn L endPc P)`: every maximal promise-free run is finite and ends at
  `endPc` in `P`; none stops before. `DirsNoFault` is per directive and
  independent of the judgment; `dirNoFault_*` below discharge it for the
  instructions of the examples.
-/
import Kraken.Promising.EnvLinkSafeX64
import Kraken.Promising.SeqLinkTerm
import Kraken.SharedEnvInv

open Kraken

namespace Kraken.Promising.X64

/-- The thread of the one-thread configuration `c` is at `endPc`, and `P`
holds of its state with an environment state related to the memory. -/
def EndIn (L : SharedLayout) (endPc : Int64) (P : MachineState × (SharedEnv.lastWrite L).State → Prop)
    (c : Config isa) : Prop :=
  ∃ t', c.threads = #[t'] ∧ t'.st.st.2 = endPc ∧ ∃ g', envRel L g' c.mem ∧ P ((t'.st.st.1, endPc), g')

/-- The adapter's event tree of the directive `d` of size `z`, run at `pc`
with the continuations `Executable.step` gives it, has no fault leaf, from
every machine state. -/
def DirNoFault (e : _root_.Executable) (d : Directive) (z : Nat) : Prop :=
  ∀ (s : MachineData) (pc : Int64),
    (toEv {} (@Directive.interp (_root_.Executable.labels e) d s (.mk pc (pc + .ofNat z))
      (fun s' => .done (s', pc + .ofNat z)) (fun pc' s' => .done (s', pc')))).NoFault

/-- Every directive of the text has a fault-free tree. -/
def DirsNoFault (e : _root_.Executable) : Prop :=
  ∀ d z, (d, z) ∈ e.2 → DirNoFault e d z

/-- **The directive's tree has no fault leaf wherever the trivial invariant
environment on `S` runs it**: at every machine state at which
`SharedEnv.inv S ⊤` (any value read) answers the directive's effects (either
disjunct of `stepAtEnv`), the adapter's tree has no fault leaf. At such a state
every shared access of the cell is exactly a location of `S` (a vector access:
its first 8-byte piece), so with `SharedEnv.Layout.Aligned S` rule H's check
passes; `DirNoFault`, which quantifies over every machine state, cannot
exclude that fault for an access through a register. -/
def DirNoFaultIn (S : SharedEnv.Layout) (e : _root_.Executable) (d : Directive) (z : Nat) : Prop :=
  ∀ (s : MachineData) (pc : Int64) (post : MachineState × Unit → Prop),
    Kraken.Executable.stepAtEnv e (SharedEnv.inv S fun _ _ => True) d z ((s, pc), ()) post →
    (toEv {} (@Directive.interp (_root_.Executable.labels e) d s (.mk pc (pc + .ofNat z))
      (fun s' => .done (s', pc + .ofNat z)) (fun pc' s' => .done (s', pc')))).NoFault

/-- Every directive of the text is fault-free wherever `SharedEnv.inv S ⊤` runs it. -/
def DirsNoFaultIn (S : SharedEnv.Layout) (e : _root_.Executable) : Prop :=
  ∀ d z, (d, z) ∈ e.2 → DirNoFaultIn S e d z

/-- **The directive's tree has no fault leaf wherever the `lastWrite L`
environment runs it** (the environment of `EnvLinkTerminates`): as
`DirNoFaultIn`, at every machine state and environment state at which
`SharedEnv.lastWrite L` answers the directive's effects. -/
def DirNoFaultLW (L : SharedLayout) (e : _root_.Executable) (d : Directive) (z : Nat) : Prop :=
  ∀ (s : MachineData) (pc : Int64) (g : (SharedEnv.lastWrite L).State)
    (post : MachineState × (SharedEnv.lastWrite L).State → Prop),
    Kraken.Executable.stepAtEnv e (SharedEnv.lastWrite L) d z ((s, pc), g) post →
    (toEv {} (@Directive.interp (_root_.Executable.labels e) d s (.mk pc (pc + .ofNat z))
      (fun s' => .done (s', pc + .ofNat z)) (fun pc' s' => .done (s', pc')))).NoFault

/-- Every directive of the text is fault-free wherever `SharedEnv.lastWrite L` runs it. -/
def DirsNoFaultLW (L : SharedLayout) (e : _root_.Executable) : Prop :=
  ∀ d z, (d, z) ∈ e.2 → DirNoFaultLW L e d z

theorem DirsNoFault.toLW {L : SharedLayout} {e : _root_.Executable} (h : DirsNoFault e) : DirsNoFaultLW L e :=
  fun d z hm s pc _ _ _ => h d z hm s pc

/-- A statically fault-free directive is fault-free wherever the environment runs it. -/
theorem DirNoFault.toIn {S : SharedEnv.Layout} {e : _root_.Executable} {d : Directive} {z : Nat}
    (h : DirNoFault e d z) : DirNoFaultIn S e d z :=
  fun s pc _ _ => h s pc

theorem DirsNoFault.toIn {S : SharedEnv.Layout} {e : _root_.Executable} (h : DirsNoFault e) :
    DirsNoFaultIn S e :=
  fun d z hm => DirNoFault.toIn (h d z hm)

/-- An access exactly at a location of an aligned layout passes rule H (plain
or locked). -/
theorem atomicOK_of_mem_aligned {S : SharedEnv.Layout} (hS : S.Aligned) {a : BitVec 64} {n : Nat}
    (hm : (a, n) ∈ S) (locked : Bool) : atomicOK n a locked = true :=
  atomicOK_of_aligned locked (Nat.dvd_trans (hS.dvd16 hm) (by decide)) (hS.naturallyAligned hm)

/-- **No divergence through the environment.** A total judgment in the
`lastWrite` environment about the thread's split start state, with the
environment state holding the memory's initial values: every maximal
promise-free run of the one-thread machine reaches `endPc` with `P` holding,
or stops before (no promise-free successor; e.g. the thread faults on an
`undefined` value). -/
def EnvLinkNoDiv : Prop :=
  ∀ [_root_.Layout] (L : SharedLayout) (e : Kraken.Executable Directive) [Kraken.Executable.ValidLayout e],
    L.WF →
    ∀ (A : Arch) (fuel : Nat) (endPc : Int64) (showPc : Int64 → String) (s : MachineData) (pc : Int64)
      (mem : Memory) (g : BitVec 64 → BitVec 128)
      (P : MachineState × (SharedEnv.lastWrite L).State → Prop),
      mem.msgs = #[] → (∀ k, L.Covers k → s.dmem.get? k = none) → envRel L g mem →
      (∀ x, P x → x.1.2 = endPc) →
      Eventually (e.instrStepEnv (SharedEnv.lastWrite L)) P ((s, pc), g) →
      Eventually (StepPF A fuel) (EndIn L endPc P)
        ⟨#[Thread.init ({ exe := e, endPc, st := (s, pc), showPc } : State)], mem⟩

/-- **Termination through the environment.** `EnvLinkNoDiv`, and no run
stops before `endPc`, given that there is no environment step at `endPc`
(`hstuck`) and the text's trees are fault-free (`DirsNoFault`). -/
def EnvLinkTerminates : Prop :=
  ∀ [_root_.Layout] (L : SharedLayout) (e : Kraken.Executable Directive) [Kraken.Executable.ValidLayout e],
    L.WF →
    ∀ (A : Arch) (fuel : Nat) (endPc : Int64) (showPc : Int64 → String) (s : MachineData) (pc : Int64)
      (mem : Memory) (g : BitVec 64 → BitVec 128)
      (P : MachineState × (SharedEnv.lastWrite L).State → Prop),
      mem.msgs = #[] → (∀ k, L.Covers k → s.dmem.get? k = none) → envRel L g mem →
      (∀ x, P x → x.1.2 = endPc) →
      (∀ x R, x.1.2 = endPc → ¬ e.instrStepEnv (SharedEnv.lastWrite L) x R) →
      DirsNoFaultLW L e →
      Eventually (e.instrStepEnv (SharedEnv.lastWrite L)) P ((s, pc), g) →
      Eventually (StepPF' A fuel) (EndIn L endPc P)
        ⟨#[Thread.init ({ exe := e, endPc, st := (s, pc), showPc } : State)], mem⟩

/-- The start of both links: the thread's start state is related to the split
start state. -/
private theorem relEnv_start {L : SharedLayout} (hL : L.WF) {e : _root_.Executable} {endPc : Int64}
    {showPc : Int64 → String} {s : MachineData} {pc : Int64} {mem : Memory} {g : BitVec 64 → BitVec 128}
    (hsplit : ∀ k, L.Covers k → s.dmem.get? k = none) (henv : envRel L g mem) :
    RelEnv L e endPc (({ exe := e, endPc, st := (s, pc), showPc } : State), mem) ((s, pc), g) := by
  obtain ⟨D, hpriv, hsh⟩ := exists_merge hL g s.dmem L fun _ h => h
  have hmr : MergeRel L s.dmem g D := ⟨hpriv, hsplit, hsh⟩
  have hrel : MemRel L s.dmem mem D := (memRel_iff_mergeRel L s.dmem D mem g hL henv).mpr hmr
  obtain ⟨r, z, f, d⟩ := s
  exact ⟨(⟨r, z, f, D⟩, pc), ⟨rfl, rfl, rfl, rfl, rfl, rfl, hrel, rfl⟩, ⟨rfl, rfl, rfl, rfl, hmr⟩⟩

/-- The end of both links: a configuration related to a `P` state is `EndIn`. -/
private theorem endIn_of_rel {L : SharedLayout} {e : _root_.Executable} {endPc : Int64}
    {P : MachineState × (SharedEnv.lastWrite L).State → Prop} (hPend : ∀ x, P x → x.1.2 = endPc)
    {c : Config isa}
    (h : ∃ t' y', c.threads = #[t'] ∧ t'.Seq 0 c.mem ∧ RelEnv L e endPc (t'.st, c.mem) y' ∧ P y') :
    EndIn L endPc P c := by
  obtain ⟨t', ⟨⟨zs, zpc⟩, zg⟩, ht, -, hz, hP⟩ := h
  obtain ⟨h1, h2, h3⟩ := hz.split
  have hpc : zpc = endPc := hPend _ hP
  simp only at h1 h2 h3 hpc
  subst h1 h2
  refine ⟨t', ht, hpc, zg, h3, ?_⟩
  rw [← hpc]
  exact hP

theorem env_link_no_div : EnvLinkNoDiv := by
  intro _ L e _ hL A fuel endPc showPc s pc mem g P hm hsplit henv hPend hev
  exact eventually_weaken _ _ _ _ (fun _ h => endIn_of_rel hPend h)
    (reachablePF_sim_noDiv A fuel (seqSim_env hL e endPc) hm (relEnv_start hL hsplit henv) hev)

/-- At a thread state related to a split state with an environment step, the
thread's instruction tree is the adapter's tree of the directive at the pc. -/
theorem exec_of_instrStepEnv [_root_.Layout] {L : SharedLayout} {e : Kraken.Executable Directive}
    [Kraken.Executable.ValidLayout e] {endPc : Int64} {x : State × Memory}
    {z : MachineState × (SharedEnv.lastWrite L).State} {R : MachineState × (SharedEnv.lastWrite L).State → Prop}
    (hxz : RelEnv L e endPc x z) (hne : x.1.st.2 ≠ endPc)
    (h : e.instrStepEnv (SharedEnv.lastWrite L) z R) :
    ∃ d sz, (d, sz) ∈ e.2 ∧ Kraken.Executable.stepAtEnv e (SharedEnv.lastWrite L) d sz z R ∧
      isa.exec x.1 = some ((toEv {} (@Directive.interp (_root_.Executable.labels e) d
      x.1.st.1 (.mk x.1.st.2 (x.1.st.2 + .ofNat sz)) (fun s' => .done (s', x.1.st.2 + .ofNat sz))
      (fun pc' s' => .done (s', pc')))).map fun st => { x.1 with st }) := by
  obtain ⟨d, sz, rest, hcode, hstep⟩ := h
  obtain ⟨-, hpc, -⟩ := hxz.split
  obtain ⟨y, ⟨he, hend, -, -, -, -, -, hds⟩, -⟩ := hxz
  rw [hpc] at hcode
  obtain ⟨ls, hat, hls⟩ := directivesAtAddress_of_codeAt hcode
  refine ⟨d, sz, mem_of_mem_directivesAtAddress (a := x.1.st.2) (by rw [hat]; simp), hstep, ?_⟩
  obtain ⟨⟨exe, endPc', ⟨s, pc⟩, showPc, decls⟩, m⟩ := x
  simp only at he hend hds hne hcode hat ⊢
  subst he hend hds
  have hdir : ({ exe, endPc := endPc', st := (s, pc), showPc, decls := {} } : State).directive = some d := by
    unfold State.directive
    simp only
    rw [show List.dropWhile _ (Kraken.Executable.directivesFromAddress exe pc) = Kraken.Executable.codeAt exe pc from by
      unfold Kraken.Executable.codeAt
      congr 1, hcode]
    rfl
  have hpc' : (pc == endPc') = false := by simpa using hne
  simp only [isa, exec, hdir, hpc', Option.isNone_some, Bool.or_false, Bool.false_eq_true, ite_false]
  congr 2
  unfold Executable.step
  letI := Executable.labels exe
  simp only
  rw [hat, Directives.interp_label_prefix ls _ _ _ _ hls]
  simp only [Directives.interp]

theorem env_link_terminates : EnvLinkTerminates := by
  intro _ L e _ hL A fuel endPc showPc s pc mem g P hm hsplit henv hPend hstuck hnf hev
  refine eventually_weaken _ _ _ _ (fun _ h => endIn_of_rel hPend h)
    (reachablePF_sim_term A fuel (seqSim_env hL e endPc) ?_ hm (relEnv_start hL hsplit henv) hev)
  intro x z R hxz hT
  have hne : x.1.st.2 ≠ endPc := by
    intro h
    exact hstuck z R (hxz.split.2.1.trans h) hT
  obtain ⟨d, sz, hmem, hstep, hex⟩ := exec_of_instrStepEnv hxz hne hT
  obtain ⟨h1, h2, -⟩ := hxz.split
  have hnf' := hnf d sz hmem z.1.1 z.1.2 z.2 R hstep
  rw [h1, h2] at hnf'
  exact ⟨_, hex, (EvTree.seqOk_map 0 _ _ _).mpr (hnf'.seqOk 0 _)⟩

/-! ## No fault at a step of the address environment -/

/-- **One instruction: no fault where the trivial invariant environment on
`S` runs it** (`DirsNoFaultIn`), with no declarations. -/
theorem noFault_of_instrStepEnv_in {S : SharedEnv.Layout} {e : Kraken.Executable Directive}
    [Kraken.Executable.ValidLayout e] {st : State} {R : MachineState × Unit → Prop}
    (he : st.exe = e) (hds : st.decls = {}) (hnf : DirsNoFaultIn S e)
    (h : e.instrStepEnv (SharedEnv.inv S fun _ _ => True) (st.st, ()) R) :
    ∀ tree, isa.exec st = some tree → tree.NoFault := by
  intro tree htree
  obtain ⟨d, sz, rest, hcode, hstep⟩ := h
  obtain ⟨ls, hat, hls⟩ := directivesAtAddress_of_codeAt hcode
  have hmem : (d, sz) ∈ e.2 := mem_of_mem_directivesAtAddress (a := st.st.2) (by rw [hat]; simp)
  obtain ⟨exe, endPc, ⟨s, pc⟩, showPc, decls⟩ := st
  simp only at he hds hcode hat hstep hmem ⊢
  subst he hds
  have hdir : ({ exe, endPc, st := (s, pc), showPc, decls := {} } : State).directive = some d := by
    unfold State.directive
    simp only
    rw [show List.dropWhile _ (Kraken.Executable.directivesFromAddress exe pc) = Kraken.Executable.codeAt exe pc from by
      unfold Kraken.Executable.codeAt
      congr 1, hcode]
    rfl
  simp only [isa, exec, hdir, Option.isNone_some, Bool.or_false] at htree
  split at htree
  · cases htree
  · cases htree
    refine (EvTree.noFault_map (σ := MachineState) (τ := State) _ _).mpr ?_
    unfold Executable.step
    letI := Executable.labels exe
    simp only
    rw [hat, Directives.interp_label_prefix ls _ _ _ _ hls]
    simp only [Directives.interp]
    exact hnf d sz hmem s pc _ hstep

/-- **No fault on an address run** (a `Safely` judgment of
`SharedEnv.inv S ⊤`), short of its end. -/
theorem noFault_of_addrRun_in {S : SharedEnv.Layout} {e : Kraken.Executable Directive}
    [Kraken.Executable.ValidLayout e] {st : State} {endPc : Int64}
    (he : st.exe = e) (hds : st.decls = {}) (hnf : DirsNoFaultIn S e)
    (haddr : Safely (e.instrStepEnv (SharedEnv.inv S fun _ _ => True)) (fun y => y.1.2 = endPc) (st.st, ()))
    (hne : st.st.2 ≠ endPc) :
    ∀ tree, isa.exec st = some tree → tree.NoFault := by
  rcases haddr.unfold with hp | ⟨R, hR, -⟩
  · exact absurd hp hne
  · exact noFault_of_instrStepEnv_in he hds hnf hR

/-! ## Discharging `DirsNoFault` -/

/-- The directives of a laid-out program are the program's. The hypothesis
is for every executable (only its label table matters), so that a proof of
it never computes the layout. -/
theorem dirsNoFault_layout [layout : _root_.Layout] {p : Program}
    (h : ∀ d ∈ p, ∀ (e : _root_.Executable) z, DirNoFault e d z) : DirsNoFault (layout p) := by
  intro d z hm
  obtain ⟨i, hi, he⟩ := List.mem_mapIdx.mp hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact h _ (List.getElem_mem hi) _ _

set_option hygiene false in
/-- `dirs_no_fault p` proves `DirsNoFault (layout p)` for a program `p` (a
definition) whose instructions emit no `undefined` value of a register,
vector or flags type and no vector piece access: one `simp` per directive
through the instruction semantics and `toEv`, splitting on whether an
access is mapped. A flag test that `split` and `simp` leave (`je`'s
`CondCode.interp` decidability instance) is closed by `prop_ite`
(the x64 Treiber proof's `dirs_no_faultX` steps, shared; each first `simp`
is under `try`). (Unhygienic, with qualified names: the hygienic expansion
of the `simp` calls runs into a `whnf` timeout.) -/
macro "dirs_no_fault " p:ident : tactic => `(tactic| (
  refine Kraken.Promising.X64.dirsNoFault_layout (p := $p) ?_
  intro d hd e z s pc
  simp only [$p:ident, List.mem_cons, List.not_mem_nil, or_false] at hd
  repeat' (rcases hd with rfl | hd)
  all_goals try simp [_root_.Directive.interp, _root_.Instr.interp, _root_.Operation.interp,
    Kraken.Promising.X64.toEv, Kraken.Promising.EvTree.NoFault, _root_.MachineData.load, _root_.MachineData.store,
    _root_.MachineData.rmwK, _root_.RegOrMem.interp, _root_.Operand.interp, _root_.MachineData.set,
    _root_.RegOrMem.rmw, Kraken.Promising.EvTree.access_empty, _root_.RelRegOrMem.interp]
  all_goals (repeat' (first | split |
    simp [Kraken.Promising.X64.toEv, Kraken.Promising.EvTree.NoFault, Kraken.Promising.EvTree.access_empty]))
  all_goals try (refine Kraken.Promising.prop_ite (P := fun x =>
                Kraken.Promising.EvTree.NoFault (Kraken.Promising.X64.toEv {} x)) ?_ ?_ <;>
    simp [Kraken.Promising.X64.toEv, Kraken.Promising.EvTree.NoFault])))

/-- The directives of a laid-out program are the program's (`DirsNoFaultIn`). -/
theorem dirsNoFaultIn_layout [layout : _root_.Layout] {S : SharedEnv.Layout} {p : Program}
    (h : ∀ d ∈ p, ∀ (e : _root_.Executable) z, DirNoFaultIn S e d z) : DirsNoFaultIn S (layout p) := by
  intro d z hm
  obtain ⟨i, hi, he⟩ := List.mem_mapIdx.mp hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact h _ (List.getElem_mem hi) _ _

set_option hygiene false in
/-- `dirs_no_fault_in p hS` proves `DirsNoFaultIn S (layout p)` from
`hS : SharedEnv.Layout.Aligned S`, for a program `p` (a definition) with the
static restrictions of `dirs_no_fault`: per directive it unfolds the
instruction and the environment step (`stepAtEnv` in `SharedEnv.inv S ⊤`),
splits on whether an access is mapped in `dmem`, and closes rule H's check
from the environment's `(a, n) ∈ S` and `hS`. (Unhygienic, with qualified
names, as `dirs_no_fault`.) -/
macro "dirs_no_fault_in " p:ident hS:term:max : tactic => `(tactic| (
  refine Kraken.Promising.X64.dirsNoFaultIn_layout (p := $p) ?_
  intro d hd e z s pc post hstep
  simp only [$p:ident, List.mem_cons, List.not_mem_nil, or_false] at hd
  repeat' (rcases hd with rfl | hd)
  all_goals try simp [Kraken.Executable.stepAtEnv, Effects.AllEnv,
    _root_.Directive.interp, _root_.Instr.interp, _root_.Operation.interp,
    Kraken.Promising.X64.toEv, Kraken.Promising.EvTree.NoFault, _root_.MachineData.load, _root_.MachineData.store,
    _root_.MachineData.rmwK, _root_.RegOrMem.interp, _root_.Operand.interp, _root_.MachineData.set,
    _root_.RegOrMem.rmw, Kraken.Promising.EvTree.access_empty, _root_.RelRegOrMem.interp] at hstep ⊢
  all_goals (try rcases hstep with hstep | hstep)
  all_goals (repeat' (first | split | (simp_all [Kraken.Promising.X64.toEv, Kraken.Promising.EvTree.NoFault,
    Kraken.Promising.EvTree.access_empty, Effects.AllEnv, Kraken.SharedEnv.inv]; done)))
  all_goals (try simp_all [Kraken.Promising.X64.toEv, Kraken.Promising.EvTree.NoFault,
    Kraken.Promising.EvTree.access_empty, Effects.AllEnv, Kraken.SharedEnv.inv])
  all_goals first
    | (apply Kraken.Promising.X64.atomicOK_of_mem_aligned $hS; first | exact hstep.1 | simp_all)
    | (refine Kraken.Promising.prop_ite (P := fun x =>
          Kraken.Promising.EvTree.NoFault (Kraken.Promising.X64.toEv {} x)) ?_ ?_ <;>
        simp [Kraken.Promising.X64.toEv, Kraken.Promising.EvTree.NoFault])))

/-- The directives of a laid-out program are the program's (`DirsNoFaultLW`). -/
theorem dirsNoFaultLW_layout [layout : _root_.Layout] {L : SharedLayout} {p : Program}
    (h : ∀ d ∈ p, ∀ (e : _root_.Executable) z, DirNoFaultLW L e d z) : DirsNoFaultLW L (layout p) := by
  intro d z hm
  obtain ⟨i, hi, he⟩ := List.mem_mapIdx.mp hm
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact h _ (List.getElem_mem hi) _ _

set_option hygiene false in
/-- `dirs_no_fault_lw p hS` proves `DirsNoFaultLW S (layout p)` (the `lastWrite S`
environment, as `dirs_no_fault_in` for `SharedEnv.inv S ⊤`) from
`hS : SharedEnv.Layout.Aligned S`, for a program `p` (a definition) with the
static restrictions of `dirs_no_fault`: per directive it unfolds the
instruction and the environment step (`stepAtEnv` in `SharedEnv.inv S ⊤`),
splits on whether an access is mapped in `dmem`, and closes rule H's check
from the environment's `(a, n) ∈ S` and `hS`. (Unhygienic, with qualified
names, as `dirs_no_fault`.) -/
macro "dirs_no_fault_lw " p:ident hS:term:max : tactic => `(tactic| (
  refine Kraken.Promising.X64.dirsNoFaultLW_layout (p := $p) ?_
  intro d hd e z s pc g post hstep
  simp only [$p:ident, List.mem_cons, List.not_mem_nil, or_false] at hd
  repeat' (rcases hd with rfl | hd)
  all_goals try simp [Kraken.Executable.stepAtEnv, Effects.AllEnv,
    _root_.Directive.interp, _root_.Instr.interp, _root_.Operation.interp,
    Kraken.Promising.X64.toEv, Kraken.Promising.EvTree.NoFault, _root_.MachineData.load, _root_.MachineData.store,
    _root_.MachineData.rmwK, _root_.RegOrMem.interp, _root_.Operand.interp, _root_.MachineData.set,
    _root_.RegOrMem.rmw, Kraken.Promising.EvTree.access_empty, _root_.RelRegOrMem.interp] at hstep ⊢
  all_goals (try rcases hstep with hstep | hstep)
  all_goals (repeat' (first | split | (simp_all [Kraken.Promising.X64.toEv, Kraken.Promising.EvTree.NoFault,
    Kraken.Promising.EvTree.access_empty, Effects.AllEnv, Kraken.SharedEnv.lastWrite]; done)))
  all_goals (try simp_all [Kraken.Promising.X64.toEv, Kraken.Promising.EvTree.NoFault,
    Kraken.Promising.EvTree.access_empty, Effects.AllEnv, Kraken.SharedEnv.lastWrite])
  all_goals first
    | (apply Kraken.Promising.X64.atomicOK_of_mem_aligned $hS; first | exact hstep | exact hstep.1 | simp_all)
    | (refine Kraken.Promising.prop_ite (P := fun x =>
          Kraken.Promising.EvTree.NoFault (Kraken.Promising.X64.toEv {} x)) ?_ ?_ <;>
        simp [Kraken.Promising.X64.toEv, Kraken.Promising.EvTree.NoFault])))

end Kraken.Promising.X64
