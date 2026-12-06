import WeakCore.TermLiveGrow
import WeakCore.TermStep

/-! # TermLiveM0: the `Step` machine as a growing system

There is no thread maximum: the former `Cfg.cap` is deleted.  The unchanged `Step` machine is a growing sound
system with no growing step (`machine_soundX`, from `soundX_of_sound`, no re-proof). -/

namespace TermLiveGrow
open CoreLang CoreTerm TermRun TermLiveProps TermLiveMach
open WeakMem (Arch)

/-- The `Step` machine is a growing sound system (with no growing step). -/
theorem machine_soundX (p : Prog) (k : Promises.Knobs) (arch : Arch) :
    SoundX (machine p k arch) p k arch (fun _ _ _ => False) :=
  soundX_of_sound (machine_sound p k arch)

end TermLiveGrow

/-! Axiom reports (auditor, every theorem). -/
#print axioms TermLiveGrow.machine_soundX
