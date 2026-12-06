import WeakCore.SpawnFinalX
import WeakCore.TermGuardAStart
import WeakCore.TermCohNPProm
/-! # TermStartEquiv: the start forms are unchanged by the widened pool cover

With `SysInvN`'s pool cover at `TermGuardA.OverCrGA` and the new field `cohNPE`, every
start form that prints `SysInvN` is equivalent to its `WinG` view.  `SysInvNWinG`, `SysInvNxWinG`, `InitOKWinG`,
`StartOKWinG`, `SysInvOWinG`, `StartOKXWinG` are verbatim copies of the definitions (TermMainDefs, TermMain,
TermSpawnDefs, TermSpawnRun, SpawnFinalX) over `SysInvNWinG`: the pool cover at the window guard `WinG`,
no field `cohNPE`.

* `sysInvN_of_sysInvNWinG` (`WinG` view → `SysInvN`) uses only `AllNoProm c`: the empty `WinGA` cover (`overCrGA_noProm`) and
  `cohNPE_noProm`; the pool witness `pl` and every other field are kept.
* `sysInvNWinG_of_sysInvN` (`SysInvN` → `WinG` view) needs nothing: `overCrG_of_GA` and drop `cohNPE`.
* Each start form carries `AllNoProm`, so the equivalences need no further hypothesis.  `InitOK` prints
  `SysInvW`, not `SysInvN`, so `initOK_iff_initOKWinG` is `Iff.rfl`. -/

namespace TermStartEquiv
open TermMain
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys
  TermStepper
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- `SysInvNx` over `SysInvNWinG`: the pool cover at the window guard `WinG`, no field `cohNPE`. -/
def SysInvNxWinG (p : Prog) (k : Promises.Knobs) (arch : Arch) (Init : Res) (MintOK : Res → Prop) (c : Cfg) : Prop :=
  ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
    SysInvNWinG p k arch Init MintOK c Eg Tot HP HS cr db

/-- `InitOK`, restated beside the `WinG` views (the same body: `InitOK` prints `SysInvW`, not `SysInvN`). -/
def InitOKWinG (p : Prog) (k : Promises.Knobs) (arch : Arch) (Init : Res) (MintOK : Res → Prop) (c0 : Cfg) : Prop :=
  (∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
    SysInvW p k arch Init MintOK c0 Eg Tot HP HS cr db ∧ (∃ rc, RidOK c0 Tot HP HS cr db rc) ∧
      OwnFreshZ c0 Tot HP HS cr ∧ TermUndefZ.UndefAtG Eg c0.mem ∧
      (∀ i th (S : AllocLabel → Prop), c0.ths[i]? = some th →
        TermOwnCohZ.OwnCohZ (Cut Eg i S) (stOf c0.mem c0.pairs th)) ∧ (∀ l, Eg.box l = none) ∧ (∀ l, Eg.pfr l = none) ∧
      OwnKeyOwnG c0 Eg Tot ∧ OwnPubG c0 Eg Tot HP HS ∧ StoNI Eg ∧
      (∀ l cl, Eg.sto l = some cl → TermA4.wrapTop cl.ty = true) ∧ TermPtrRts.LblSto Eg c0 ∧ (∀ l cl, Eg.sto l = some cl → TermSound.LayT cl.ty) ∧ c0.mem = #[] ∧
      TermViewInv.ViewInv c0 ∧
      (∀ (i : Nat) (th : TTh), c0.ths[i]? = some th → th.vs.vWr ≤ c0.mem.size - 1) ∧
      ∀ (i : Nat) (th : TTh), c0.ths[i]? = some th → th.tidLbl = none) ∧ AllNoProm c0 ∧
    TermLiveProps.CfgCoh c0 ∧ ∀ th ∈ c0.ths.toList, th.tys = []

/-- **`SysInvNWinG` → `SysInvN`** at a promise-free configuration, same witness. -/
theorem sysInvN_of_sysInvNWinG {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop} {c : Cfg}
    {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db : Nat → Ts → Res}
    (h : SysInvNWinG p k arch Init MintOK c Eg Tot HP HS cr db) (hn : AllNoProm c) :
    SysInvN p k arch Init MintOK c Eg Tot HP HS cr db :=
  { thr := h.thr,
      devEq := h.devEq, devIn := h.devIn, devFree := h.devFree,
      held := h.held,
      clo := h.clo,
      cmg := h.cmg,
      shty := h.shty,
      proms := h.proms,
      fpok := h.fpok,
      fresh := h.fresh,
      bal := h.bal,
      knet := h.knet,
      bf := h.bf,
      boxtop := h.boxtop,
      disj := h.disj,
      fpfree := h.fpfree,
      plt := h.plt,
      vwr := h.vwr,
      frle := h.frle,
      rle := h.rle,
      zwIni := h.zwIni,
      predHold := h.predHold,
      bnamed := h.bnamed,
      rid := h.rid,
      promIni := h.promIni,
      promTy := h.promTy,
      promNU := h.promNU,
      ownF := h.ownF,
      promNoTwo := h.promNoTwo,
      undefAt := h.undefAt,
      ownKeyOwn := h.ownKeyOwn,
      ownPub := h.ownPub,
      boxPV := h.boxPV,
      boxFrOwn := h.boxFrOwn,
      boxFrLe := h.boxFrLe,
      vwrLt := h.vwrLt,
      boxFrLt := h.boxFrLt,
      frlt := h.frlt,
      payOwn := h.payOwn,
      boxSto := h.boxSto,
      ownCoh := h.ownCoh,
      riniCoh := h.riniCoh,
      promInCut := h.promInCut,
      promClos := h.promClos,
      stoNI := h.stoNI,
      undefLow := h.undefLow,
      promAbove := h.promAbove,
      msgWords := h.msgWords,
      fgnClos := h.fgnClos,
      cellOwn := h.cellOwn,
      ptrGL := h.ptrGL,
      granW := h.granW,
      stoLay := h.stoLay,
      boxPlantSep := h.boxPlantSep,
      fgnCnt := h.fgnCnt,
      plantIdx := h.plantIdx,
      cfgCoh := h.cfgCoh,
      stoW := h.stoW,
      freshU := h.freshU,
      codeFree := h.codeFree,
      tidBox := h.tidBox,
      scalIni := h.scalIni,
      tysOK := h.tysOK,
      pool := let ⟨pl, h1, _, h3, h4, h5⟩ := h.pool; ⟨pl, h1, TermGuardA.overCrGA_noProm hn, h3, h4, h5⟩,
      cohNPE := TermGuardA.cohNPE_noProm hn }

/-- **`SysInvN` → `SysInvNWinG`**, same witness, no hypothesis. -/
theorem sysInvNWinG_of_sysInvN {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop} {c : Cfg}
    {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db : Nat → Ts → Res}
    (h : SysInvN p k arch Init MintOK c Eg Tot HP HS cr db) :
    SysInvNWinG p k arch Init MintOK c Eg Tot HP HS cr db :=
  { thr := h.thr,
      devEq := h.devEq, devIn := h.devIn, devFree := h.devFree,
      held := h.held,
      clo := h.clo,
      cmg := h.cmg,
      shty := h.shty,
      proms := h.proms,
      fpok := h.fpok,
      fresh := h.fresh,
      bal := h.bal,
      knet := h.knet,
      bf := h.bf,
      boxtop := h.boxtop,
      disj := h.disj,
      fpfree := h.fpfree,
      plt := h.plt,
      vwr := h.vwr,
      frle := h.frle,
      rle := h.rle,
      zwIni := h.zwIni,
      predHold := h.predHold,
      bnamed := h.bnamed,
      rid := h.rid,
      promIni := h.promIni,
      promTy := h.promTy,
      promNU := h.promNU,
      ownF := h.ownF,
      promNoTwo := h.promNoTwo,
      undefAt := h.undefAt,
      ownKeyOwn := h.ownKeyOwn,
      ownPub := h.ownPub,
      boxPV := h.boxPV,
      boxFrOwn := h.boxFrOwn,
      boxFrLe := h.boxFrLe,
      vwrLt := h.vwrLt,
      boxFrLt := h.boxFrLt,
      frlt := h.frlt,
      payOwn := h.payOwn,
      boxSto := h.boxSto,
      ownCoh := h.ownCoh,
      riniCoh := h.riniCoh,
      promInCut := h.promInCut,
      promClos := h.promClos,
      stoNI := h.stoNI,
      undefLow := h.undefLow,
      promAbove := h.promAbove,
      msgWords := h.msgWords,
      fgnClos := h.fgnClos,
      cellOwn := h.cellOwn,
      ptrGL := h.ptrGL,
      granW := h.granW,
      stoLay := h.stoLay,
      boxPlantSep := h.boxPlantSep,
      fgnCnt := h.fgnCnt,
      plantIdx := h.plantIdx,
      cfgCoh := h.cfgCoh,
      stoW := h.stoW,
      freshU := h.freshU,
      codeFree := h.codeFree,
      tidBox := h.tidBox,
      scalIni := h.scalIni,
      tysOK := h.tysOK,
      pool := let ⟨pl, h1, h2, h3, h4, h5⟩ := h.pool; ⟨pl, h1, TermGuardA.overCrG_of_GA h2, h3, h4, h5⟩ }

theorem sysInvN_iff_sysInvNWinG {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop} {c : Cfg}
    {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db : Nat → Ts → Res}
    (hn : AllNoProm c) :
    SysInvN p k arch Init MintOK c Eg Tot HP HS cr db ↔ SysInvNWinG p k arch Init MintOK c Eg Tot HP HS cr db :=
  ⟨sysInvNWinG_of_sysInvN, fun h => sysInvN_of_sysInvNWinG h hn⟩

theorem sysInvNx_iff_sysInvNxWinG {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop} {c : Cfg}
    (hn : AllNoProm c) : SysInvNx p k arch Init MintOK c ↔ SysInvNxWinG p k arch Init MintOK c :=
  ⟨fun ⟨Eg, Tot, HP, HS, cr, db, h⟩ => ⟨Eg, Tot, HP, HS, cr, db, sysInvNWinG_of_sysInvN h⟩,
   fun ⟨Eg, Tot, HP, HS, cr, db, h⟩ => ⟨Eg, Tot, HP, HS, cr, db, sysInvN_of_sysInvNWinG h hn⟩⟩

/-- `InitOK` does not print `SysInvN` (it prints `SysInvW`). -/
theorem initOK_iff_initOKWinG {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop} {c0 : Cfg} :
    InitOK p k arch Init MintOK c0 ↔ InitOKWinG p k arch Init MintOK c0 := Iff.rfl

end TermStartEquiv

namespace TermStartEquiv
open TermSpawn
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- `StartOK` over `SysInvNxWinG`: the pool cover at the window guard `WinG`, no field `cohNPE`. -/
def StartOKWinG (p : Prog) (k : Promises.Knobs) (arch : Arch) (Init : Res) (MintOK : Res → Prop) (c0 : Cfg) : Prop :=
  SysInvNxWinG p k arch Init MintOK c0 ∧ AllNoProm c0 ∧ TermViewInv.ViewInv c0 ∧ (c0.ths.size = 0 ∨ TermFul.PWFall c0)

theorem startOK_iff_startOKWinG {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop} {c0 : Cfg} :
    StartOK p k arch Init MintOK c0 ↔ StartOKWinG p k arch Init MintOK c0 :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨(sysInvNx_iff_sysInvNxWinG h2).1 h1, h2, h3, h4⟩,
   fun ⟨h1, h2, h3, h4⟩ => ⟨(sysInvNx_iff_sysInvNxWinG h2).2 h1, h2, h3, h4⟩⟩

/-- `SysInvO` over `SysInvNWinG`: the pool cover at the window guard `WinG`, no field `cohNPE`. -/
def SysInvOWinG (p : Prog) (k : Promises.Knobs) (arch : Arch) (Init : Res) (MintOK : Res → Prop) (c : Cfg) : Prop :=
  ∃ (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res),
    TermMain.SysInvNWinG p k arch Init MintOK c Eg Tot HP HS cr db ∧ OwnLive Eg c ∧ ObsAll Eg c

theorem sysInvO_iff_sysInvOWinG {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop} {c : Cfg}
    (hn : AllNoProm c) : SysInvO p k arch Init MintOK c ↔ SysInvOWinG p k arch Init MintOK c :=
  ⟨fun ⟨Eg, Tot, HP, HS, cr, db, h, hL, hO⟩ => ⟨Eg, Tot, HP, HS, cr, db, sysInvNWinG_of_sysInvN h, hL, hO⟩,
   fun ⟨Eg, Tot, HP, HS, cr, db, h, hL, hO⟩ => ⟨Eg, Tot, HP, HS, cr, db, sysInvN_of_sysInvNWinG h hn, hL, hO⟩⟩

end TermStartEquiv

namespace TermStartEquiv
open A9SpawnFinal
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain
open TermCertScope TermSpawn TermTyped TermSpawnStep
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- `StartOKX` over `SysInvOWinG`: the pool cover at the window guard `WinG`, no field `cohNPE`. -/
def StartOKXWinG (p : Prog) (k : Promises.Knobs) (arch : Arch) (Init : Res) (c0 : Cfg) : Prop :=
  TermStartEquiv.SysInvOWinG p k arch Init (fun _ => True) c0 ∧ AllNoProm c0 ∧ TermViewInv.ViewInv c0 ∧
    (c0.ths.size = 0 ∨ TermFul.PWFall c0)

theorem startOKX_iff_startOKXWinG {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {c0 : Cfg} :
    StartOKX p k arch Init c0 ↔ StartOKXWinG p k arch Init c0 :=
  ⟨fun ⟨h1, h2, h3, h4⟩ => ⟨(sysInvO_iff_sysInvOWinG h2).1 h1, h2, h3, h4⟩,
   fun ⟨h1, h2, h3, h4⟩ => ⟨(sysInvO_iff_sysInvOWinG h2).2 h1, h2, h3, h4⟩⟩

end TermStartEquiv


#print axioms TermStartEquiv.sysInvN_of_sysInvNWinG
#print axioms TermStartEquiv.sysInvNWinG_of_sysInvN
#print axioms TermStartEquiv.sysInvN_iff_sysInvNWinG
#print axioms TermStartEquiv.sysInvNx_iff_sysInvNxWinG
#print axioms TermStartEquiv.initOK_iff_initOKWinG
#print axioms TermStartEquiv.startOK_iff_startOKWinG
#print axioms TermStartEquiv.sysInvO_iff_sysInvOWinG
#print axioms TermStartEquiv.startOKX_iff_startOKXWinG
