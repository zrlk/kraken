import WeakCore.TermGuardAWb
import WeakCore.TermPoolThread
import WeakCore.TermSpawnDefs
/-! (namespace TermGuardA) start-state facts from `SysInvN` and
`AllNoProm` (the facts `SysInvW.toN` already consumes, TermMainDefs:376-382): no new premise. -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain
  TermPool
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- With no outstanding promise, the empty list is a `WinGA` cover at every own frontier cell. -/
theorem overCrGA_noProm {Eg : GEnv} {c : Cfg} {cv : Nat → Ts → Res} (hn : AllNoProm c) : OverCrGA Eg c cv := by
  intro i th S hi l cl _ _ _
  have hp : (stOf c.mem c.pairs th).promises = [] := hn i th hi
  refine ⟨[], ⟨List.nodup_nil, fun x hx => absurd hx List.not_mem_nil, fun o tw _ _ hl _ _ => ?_,
    fun x hx => absurd hx List.not_mem_nil, fun t m ht => ?_⟩, fun x hx => absurd hx List.not_mem_nil⟩
  · have := hl.1; rw [hp] at this; exact absurd this List.not_mem_nil
  · rw [hp] at ht; exact absurd ht List.not_mem_nil

end TermGuardA
#print axioms TermGuardA.overCrGA_noProm
