import WeakCore.S4Handler
import WeakCore.Complete
/-! The fuel bound for checked programs: `handler_fuel` with the restricted-rules hypothesis discharged by the checker's
verdict (`Complete.checkProg_restricted`, then `RestrictedProg.core`). -/

namespace HandlerS4
open CoreLang CoreTerm TermRun TermSpawnStep TermExtStep TermLiveMach TermLiveL3 TermLiveCert
open TermSound (StartCallsOK)
open WeakMem (Arch)

/-- The companion of `handler_fuel_of_check` over `machineH` runs (`machineE` plus havoc moves of device cells). -/
theorem handler_fuel_of_check_H {p k arch Init c0}
  (O : TermMain.ObligationsFX p k arch (fun c c' => TermSpawnStep.TrustedStep p k arch c c' ∨ Ext p k arch c c') Init (fun _ => True) c0)
  (hk : k.storeDepRts = true) (h0 : TermMain.InitOK p k arch Init (fun _ => True) c0) (hc : checkProg p = .ok ())
  (hS : StartCallsOK p c0)
  {h : Decl} (hh : h ∈ p) {f s ro lp} (hkd : h.kind = .restricted f s ro lp)
  (r : LRun (machineH p k arch).L) (hr : (machineH p k arch).Run r) (hs : r.cfg 0 = c0)
  {i n} (he : InvokesH p r i h n) (m) (hin : InsideUntil r i n m) :
  TermLiveRel.ownStepsH r i (n + 1) m ≤ f :=
  handler_fuel_H O hk h0 (TermSound.RestrictedProg.core (Complete.checkProg_restricted hc ⟨h, hh, f, s, ro, lp, hkd⟩)) hS hh hkd r hr hs he m hin


/-- Handler fuel bound, for checked programs: as `handler_fuel`, with the restricted-rules
hypothesis replaced by the checker's verdict. Holds for starts whose threads obey the checker's call-site rule for
`loop` functions in their own code (`StartCallsOK`; the checker sees only declaration bodies; the shipped starts satisfy
it when `main` and `setup` are not `loop` functions). -/
theorem handler_fuel_of_check {p k arch Init c0}
  (O : TermMain.ObligationsFX p k arch (fun c c' => TermSpawnStep.TrustedStep p k arch c c' ∨ Ext p k arch c c') Init (fun _ => True) c0)
  (hk : k.storeDepRts = true) (h0 : TermMain.InitOK p k arch Init (fun _ => True) c0) (hc : checkProg p = .ok ())
  (hS : StartCallsOK p c0)
  {h : Decl} (hh : h ∈ p) {f s ro lp} (hkd : h.kind = .restricted f s ro lp)
  (r : LRun (machineE p k arch).L) (hr : (machineE p k arch).Run r) (hs : r.cfg 0 = c0)
  {i n} (he : Invokes p r i h n) (m) (hin : InsideUntil r i n m) :
  TermLiveRel.ownSteps r i (n + 1) m ≤ f :=
  by simp only [TermLiveRel.ownSteps_eq_H]; exact handler_fuel_of_check_H O hk h0 hc hS hh hkd r (TermLiveCert.machineH_run_of_E hr) hs he m hin

end HandlerS4

#print axioms HandlerS4.handler_fuel_of_check
#print axioms HandlerS4.handler_fuel_of_check_H
