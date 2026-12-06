/-
`ISA.NoDev` for the test ISAs (Toy, Toy2, LiveBridgeTestsLawful.isaBad): none of
them builds a device access (`devRead` or `devWrite`).
-/
import Kraken.Promising.Toy
import Kraken.Promising.SLR.EscrowTests
import Kraken.Promising.LiveBridgeTestsLawful

namespace DevObsNoDev

open Kraken Kraken.Promising

instance toy_noDev : ISA.NoDev Toy.isa where
  noDev s t h := by
    simp only [Toy.isa, Toy.exec] at h
    cases hp : s.prog[s.pc]? with
    | none => simp [hp] at h
    | some i =>
      simp only [hp] at h
      change some _ = some t at h
      cases h
      cases i with
      | ld => intro _; trivial
      | st => intro _; trivial
      | rmw => intro _; trivial
      | fence => intro _; trivial
      | mov => trivial
      | add => trivial
      | beq => trivial
      | ldw dst l n =>
        simp only
        split
        · intro _; trivial
        · trivial

instance toy2_noDev : ISA.NoDev Toy2.isa where
  noDev s t h := by
    simp only [Toy2.isa, Toy2.exec] at h
    cases hp : s.prog[s.pc]? with
    | none => simp [hp] at h
    | some i =>
      simp only [hp] at h
      change some _ = some t at h
      cases h
      cases i with
      | ld => intro _; trivial
      | st => intro _; trivial
      | stp => intro _ _; trivial
      | cas => intro _; trivial
      | casp => exact AArch64.caspTree_noDev _ _ _ _ _ _ _ fun _ _ => trivial
      | beq => trivial

instance isaBad_noDev : ISA.NoDev LiveBridgeTestsLawful.isaBad where
  noDev s t h := toy_noDev.noDev s t h

/-- Instance search at concrete call sites (the template's default argument). -/
example : ISA.NoDev Toy.isa := inferInstance

end DevObsNoDev
