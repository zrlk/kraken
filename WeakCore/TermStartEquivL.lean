import WeakCore.TermStartEquiv
import WeakCore.TermLiveL3
/-! # TermStartEquivL: the liveness setting `SettingM` is unchanged by the widened pool cover
(`SettingMWinG` is a verbatim copy of `TermLiveL3.SettingM` over `StartOKXWinG`). -/

namespace TermStartEquiv
open TermLiveL3
open CoreLang CoreTerm TermRun TermSpawnStep TermExtStep TermLiveMach TermProgress
open WeakMem (Arch Address)

/-- `SettingM` over `StartOKXWinG` (the pool cover at the window guard `WinG`, no field `cohNPE`): `Setting` at an arbitrary protocol list `M` containing the program's. -/
structure SettingMWinG (p : Prog) (k : Promises.Knobs) (arch : Arch) (Init : TermSound.Res) (M : List Proto) (c0 : Cfg) :
    Prop where
  obl : TermMain.ObligationsFX p k arch (fun c c' => TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
    (fun _ => True) c0
  sdr : k.storeDepRts = true
  start : TermStartEquiv.StartOKXWinG p k arch Init c0
  prov : ProgTypedM M c0
  sub : ∀ P ∈ protosOf p, P ∈ M

theorem settingM_iff_settingMWinG {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : TermSound.Res} {M : List Proto} {c0 : Cfg} :
    SettingM p k arch Init M c0 ↔ SettingMWinG p k arch Init M c0 :=
  ⟨fun h => ⟨h.obl, h.sdr, TermStartEquiv.startOKX_iff_startOKXWinG.1 h.start, h.prov, h.sub⟩,
   fun h => ⟨h.obl, h.sdr, TermStartEquiv.startOKX_iff_startOKXWinG.2 h.start, h.prov, h.sub⟩⟩

/-- `Setting` over `StartOKXWinG`: the pool cover at the window guard `WinG`, no field `cohNPE`. -/
structure SettingWinG (p : Prog) (k : Promises.Knobs) (arch : Arch) (Init : TermSound.Res) (c0 : Cfg) : Prop where
  obl : TermMain.ObligationsFX p k arch (fun c c' => TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
    (fun _ => True) c0
  sdr : k.storeDepRts = true
  start : TermStartEquiv.StartOKXWinG p k arch Init c0
  prov : ProgTyped p c0

/-- The liveness setting `Setting` is unchanged by the widened pool cover: only `start` prints `SysInvN`. -/
theorem setting_iff_settingWinG {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : TermSound.Res} {c0 : Cfg} :
    Setting p k arch Init c0 ↔ SettingWinG p k arch Init c0 :=
  ⟨fun h => ⟨h.obl, h.sdr, TermStartEquiv.startOKX_iff_startOKXWinG.1 h.start, h.prov⟩,
   fun h => ⟨h.obl, h.sdr, TermStartEquiv.startOKX_iff_startOKXWinG.2 h.start, h.prov⟩⟩

end TermStartEquiv

#print axioms TermStartEquiv.settingM_iff_settingMWinG
#print axioms TermStartEquiv.setting_iff_settingWinG
