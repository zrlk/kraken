import WeakCore.S4Arg
import WeakCore.ExtArmZ
import WeakCore.TermLiveMachE
import WeakCore.TermLiveMachH
/-! Under the handler premises (obligations at `TrustedStep ∨ Ext`, `storeDepRts`, `InitOK`), `sysInv_runX`
gives `SysInvN` at every reachable configuration. Its `thr` field is `ThSys`, whose first conjunct is
`ThInvRE p (Cut Eg i S) th (Tot i)`. So every thread, running or not, has `ThInvRE` along every run. -/
namespace S4Run
open CoreLang CoreTerm TermRun TermSound TermMain TermSys TermCut TermSpawnStep TermExtStep TermLiveMach TermLiveL3
open WeakMem (Arch)

variable {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {c0 : Cfg}

/-- The handler theorems' step relation. -/
abbrev SpH (p : Prog) (k : Promises.Knobs) (arch : Arch) (c0 : Cfg) : Cfg → Cfg → Prop :=
  fun c c' => TrustedStep p k arch c c' ∨ Ext p k arch c c'

/-- `SysInvNx` along `TrustedStep ∨ Ext` runs from the handler premises (all of `sysInv_runX`'s side conditions are
W theorems: `startOKX_of_initOK`, `spLeafArms_em0`, `spawnArmX_em0`). -/
theorem sysInvNx_runH (O : ObligationsFX p k arch (SpH p k arch c0) Init (fun _ => True) c0)
    (hk : k.storeDepRts = true) (h0 : InitOK p k arch Init (fun _ => True) c0) {c : Cfg}
    (hr : StepsG p k arch (SpH p k arch c0) c0 c) : SysInvNx p k arch Init (fun _ => True) c :=
  A9SpawnFinal.sysInv_runX O hk (A9SpawnFinal.startOKX_of_initOK h0)
    (ExtArmZ.spLeafArms_em0 (TermScope.ProgScopeOKW.scope O.progScope)) ExtArmZ.spawnArmX_em0 hr

/-- **R-a.** Every thread of an EM0-reachable configuration satisfies `ThInvRE`, at the cut of the configuration's
global environment and its frame total. -/
theorem thInvRE_runH (O : ObligationsFX p k arch (SpH p k arch c0) Init (fun _ => True) c0)
    (hk : k.storeDepRts = true) (h0 : InitOK p k arch Init (fun _ => True) c0) {c : Cfg}
    (hr : StepsG p k arch (SpH p k arch c0) c0 c) :
    ∃ (Eg : GEnv) (Tot : Nat → Res), ∀ i th, c.ths[i]? = some th → ∃ S, ThInvRE p (Cut Eg i S) th (Tot i) := by
  obtain ⟨Eg, Tot, HP, HS, cr, db, hN⟩ := sysInvNx_runH O hk h0 hr
  refine ⟨Eg, Tot, fun i th hth => ?_⟩
  obtain ⟨S, h, -⟩ := hN.thr i th hth
  exact ⟨S, h⟩

/-- **R-a on machine runs** (the handler theorems' `r`): every prefix of a `machineE` run from `c0` is such a run
(`machineE_run_stepsE`). -/
theorem thInvRE_machine (O : ObligationsFX p k arch (SpH p k arch c0) Init (fun _ => True) c0)
    (hk : k.storeDepRts = true) (h0 : InitOK p k arch Init (fun _ => True) c0)
    {r : LRun (TermLiveCert.machineH p k arch).L} (hr : (TermLiveCert.machineH p k arch).Run r) (hs : r.cfg 0 = c0) (n : Nat) :
    ∃ (Eg : GEnv) (Tot : Nat → Res), ∀ i th, (r.cfg n).ths[i]? = some th → ∃ S, ThInvRE p (Cut Eg i S) th (Tot i) := by
  have h := TermLiveCert.machineH_run_stepsE hr n
  rw [hs] at h
  exact thInvRE_runH O hk h0 h

end S4Run

#print axioms S4Run.thInvRE_runH
#print axioms S4Run.thInvRE_machine
