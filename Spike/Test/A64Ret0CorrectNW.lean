/-
**Oracle of `Spike/Lib/A64CorrectNW.lean` on `ret0`**: `ret0_correct_parsed`
(`Spike/Lib/A64Ret0Correct.lean`) restated through `correctA64P''`, without
the hypotheses `PromShared` and `WriteNoProm`: `hps` is discharged, and
`hsvc` is replaced by `NoWrite`, which `ret0_instR` exports for its fragment
(`ret0_correct_inst_parsed`).
-/
import Spike.Lib.A64CorrectNW
import Spike.Lib.A64Ret0Correct

namespace Spike.Test.A64Ret0CorrectNW

open CoreLang CoreTerm
open Kraken Kraken.Promising Kraken.Promising.AArch64
open Scc.Sem Scc.Sem.A64 Scc.Cert.Link Scc.Cert.Link.A64 Scc.Cert.WideA64
open Spike.Lib.A64Consumer
open Spike.Lib.Consumer1
open Spike.Lib (Frag)
open SccCode (ret0Λ ret0Prog ret0Secs)
open Spike.Lib.Ret0Src
open Spike.Lib.A64.Flow.Ret0.Correct
open Spike.Lib.A64.Flow.Ret0.Inst (μ0 own)
open Spike.Lib.A64.Flow.Ret0.Mem (ret0Exe ret0End ret0F)
open Spike.Lib.A64.Flow (At)

/-- **`ret0_correct_parsed` without `PromShared` and `WriteNoProm`**. -/
theorem ret0_correct_parsed'' {lbs : Nat} {B : Budget} {arch : WeakMem.Arch} {ls0 : Lsize} {inv : Frag isaLSE2} {rS : Range}
    {Tk : State → Prop}
    (hE : ∀ s c, At ret0Exe ret0End R0 ret0F entry0 s c → inv s c)
    (hN : Nodes ret0Λ ret0Src μ0 (fun _ => True) ret0G own (IOf ret0Λ.static ls0 inv))
    (hT : TakePath ret0Λ ret0Src μ0 (IOf ret0Λ.static ls0 inv) rS Tk)
    (hA : AbortPath μ0 (IOf ret0Λ.static ls0 inv) (fun _ => False))
    (htk0 : ¬ Tk ret0S0)
    (hnw : NoWrite (IOf ret0Λ.static ls0 inv)) :
    Correct TPar (SrcSem.source (ret0P arch lbs) ret0Src) ret0Λ B (ret0Prog, ret0Secs) := by
  rw [← ret0_marksP] at hN hT hA
  exact correctA64P'' (lsize := ls0) (name := fun _ => "") SccCode.ret0Λ_image (ret0_ss ls0 _)
    SccCode.ret0_wide ⟨rfl, rfl, hE _ _ ret0_entry⟩ ⟨_, ret0_loadP⟩ (.none (ret0P_hooks arch lbs)) (ret0P_init arch lbs) hN
    (ret0_safe arch _) hT htk0 ret0_own0 hnw (fun _ => trivial) SccCode.ret0Λ_wf ret0_G0
    ret0_Gpl hA (fun h => h)

/-- info: 'Spike.Test.A64Ret0CorrectNW.ret0_correct_parsed''' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ret0_correct_parsed''

end Spike.Test.A64Ret0CorrectNW
