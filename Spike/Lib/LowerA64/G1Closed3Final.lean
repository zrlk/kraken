/-
**The AArch64 compiler theorem at `Accepted3a`** (`a64_scc_correctE_text_closed3`;
the twin of `Spike/Lib/LowerX64/G1Closed3Final.lean`): `correct2_ofF` on the
source's facts at `Accepted3a` (`hookOK_srcP1o3`, `progInit3`,
`srcSafeS_srcP1oA3`), the printed cells and the reads by `hnum3`, `hrd3`
(`srcNumS_of_accepted3aP`, `srcRd_isNumP3`, with `numQ` from the placement
check, `numQ_of_placeOK3`), the extern's loop by `printL_of_accepted3a`,
the segment obligations by `closed3InW_atT` (the branch-target check with
gaps discharged, `tgOkB2_accepted3a`).
-/
import Spike.Lib.LowerA64.G1Closed3G
import Spike.Lib.LowerA64.Closed2AtWA
import Spike.Lib.LowerA64.Closed2OfA
import Spike.Lib.LowerA64.NumQOfPlaceOKA
import Spike.Lib.Rt.A64CtrZOfEmitted
import Spike.Lib.Src.SrcNumStart3
import Spike.Lib.Src.XchgLeaf3
import Spike.Lib.Src.SrcSafe3A
import Spike.Lib.Src.Accepted3Out
import Spike.Lib.Src.G1Facts3

namespace Spike.Lib.LowerA64

open CoreLang CoreTerm
open Kraken.Promising Kraken.Promising.AArch64
open Scc.Sem Scc.Sem.A64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64
open Spike.Lib.Consumer1 Spike.Lib.A64Consumer Spike.Lib.A64ConsumerS Spike.Lib.A64ConsumerA
open Scc.Lower (litWalks2)

/-- **Every point of an `Accepted3a` program's walk has `numQ`** when the
AArch64 lowering's output passes `placeOKAt` (`numQ_of_placeOK`'s twin). -/
theorem numQ_of_placeOK3 {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {p : Prog}
    {Λ : Scc.Sem.Layout} (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true)
    (hp : Scc.Lower.Accepted3a p = true) :
    ∀ q ∈ litWalks2 p, Spike.Lib.LowerNode.numQ q = true := by
  obtain ⟨l, hl⟩ := lowerIR_ok_of_placeOK h
  exact Spike.Lib.LowerNode.numQ_of_lowerIR3 hp hl

/-- The program's start is the source's (`progInit2`'s twin). -/
theorem progInit3 {p : Prog} (hA : Scc.Lower.Accepted3a p = true) (meW : TermRun.Word) :
    SrcSem.progInit p (start2 p meW) := by
  unfold start2
  cases hs : Scc.Lower.setupOf p with
  | some _ => rw [Spike.Lib.LowerNode.progInit_of_setupOf_some hs]; exact ⟨meW, rfl⟩
  | none => rw [Spike.Lib.LowerNode.progInit_of_setupOf_none3 hA hs]; rfl

/-- **The printed cells hold numbers** (`hnum2`'s twin). -/
theorem hnum3 {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {p : Prog} {Λ : Scc.Sem.Layout}
    (hp : Scc.Lower.Accepted3a p = true)
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true) (arch : WeakMem.Arch) :
    Spike.Lib.LowerNode.SrcNumSP (SrcSem.srcP1o arch p) p Spike.Lib.LowerNode.PrintLd :=
  Spike.Lib.LowerNode.srcNumS_of_accepted3aP hp (numQ_of_placeOK3 h hp)
    (setupValWords_of_placeOKF h (Spike.Lib.LowerNode.SFacts.ofAcc3a hp))
    (fun _ hc => hc) (.inr (Spike.Lib.LowerNode.usesWc_srcP1o arch p))

/-- **The source's reads are numbers** (`hrd2`'s twin). -/
theorem hrd3 {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {p : Prog} {Λ : Scc.Sem.Layout}
    (hp : Scc.Lower.Accepted3a p = true)
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true) (arch : WeakMem.Arch) :
    SrcRd (SrcSem.srcP1o arch p) p Spike.Lib.LowerNode.IsNum :=
  Spike.Lib.LowerNode.srcRd_isNumP3 hp (numQ_of_placeOK3 h hp)
    (setupValWords_of_placeOKF h (Spike.Lib.LowerNode.SFacts.ofAcc3a hp))
    (fun _ hc => hc) (.inr (Spike.Lib.LowerNode.usesWc_srcP1o arch p))

open Scc.Cert.Link.A64 in
/-- **`a64_scc_correctE_text_closedAt2_atW` at `Accepted3a`**:
`correct2_ofF` on the source's facts at `Accepted3a`, from `In2AW` at
every admissible entry state. -/
theorem a64_scc_correctE_text_closedAt3_atW {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {p : Prog}
    {Λ : Scc.Sem.Layout}
    (hp : Scc.Lower.Accepted3a p = true)
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true)
    (H : ∀ E : Entry, E.Ok (lay2 Λ p) →
      ∀ h' : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true,
      In2AW h' E)
    {asm : String} (hpa : Scc.Cert.Link.A64.parsesTo asm
      (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)).prog
      (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)).secs = true)
    {B : Scc.Sem.Budget} (hB : B.cells = Scc.Cert.PlaceOK.allocCells) {arch : WeakMem.Arch} :
    Scc.Sem.A64.CorrectE 1 (Scc.Sem.SrcSem.source (Scc.Sem.SrcSem.srcP1o arch p) p)
      { Λ with static := fun _ => none, imms := Spike.Lib.LowerNode.imms2Me Λ p } B asm := by
  intro E hE
  obtain ⟨h1, h2⟩ := parsed_of_parsesTo hpa
  exact correct_of_parsed _ E h1 h2
    (correct2_ofF (Spike.Lib.LowerNode.hookOK_srcP1o3 hp arch) (progInit3 hp)
      (Spike.Lib.LowerNode.srcSafeS_srcP1oA3 hp arch) h (Spike.Lib.A64.Rt.ctrZ_ofPlaceOK h) hB hE
      (hnum3 hp h arch) (Spike.Lib.LowerNode.printL_of_accepted3a hp) (hrd3 hp h arch)
      (rest2A_ofInW h hE (H E hE h)))

/-- **The AArch64 compiler theorem for an `Accepted3a` program** at a
configuration with the header bound: `CorrectE` on the parsed output
(`a64_scc_correctE_text_closedAt3_atW` at `closed3InW_atT`). -/
theorem a64_scc_correctE_text_closed3 (cfg : Scc.Config) (hobj : Scc.Obj.nShift cfg.layout.obj < 22) :
    ∀ (pcfg : Scc.Cert.PlaceOK.Config) (p : CoreTerm.Prog) (Λ : Scc.Sem.Layout), Scc.Lower.Accepted3a p = true →
    Scc.Lower.mainRetOk p = true →
    placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true →
    CfgNeedOkA pcfg = true →
    ∀ {asm : String}, Scc.Cert.Link.A64.parsesTo asm
      (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)).prog
      (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)).secs = true →
    ∀ {B : Scc.Sem.Budget}, B.cells = Scc.Cert.PlaceOK.allocCells → ∀ {arch : WeakMem.Arch},
    Scc.Sem.A64.CorrectE 1 (Scc.Sem.SrcSem.source (Scc.Sem.SrcSem.srcP1o arch p) p)
      { Λ with static := fun _ => none, imms := Spike.Lib.LowerNode.imms2Me Λ p } B asm := by
  intro pcfg p Λ hp hR h hcfg asm hpa B hB arch
  exact a64_scc_correctE_text_closedAt3_atW hp h
    (closed3InW_atT cfg hobj pcfg p Λ hp hR hcfg) hpa hB

end Spike.Lib.LowerA64

/-- info: 'Spike.Lib.LowerA64.a64_scc_correctE_text_closed3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.a64_scc_correctE_text_closed3
