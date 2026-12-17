import Spike.Lib.LowerX64.G1TgOk3
import Spike.Lib.LowerX64.Closed2AtW
import Spike.Lib.Src.SrcNumStart3
import Spike.Lib.Src.XchgLeaf3
import Spike.Lib.Src.SrcSafe3X
import Spike.Lib.Src.Accepted3Out
import Spike.Lib.Src.G1Facts3

/-!
**The x86-64 compiler theorem at `Accepted3a`** (`x64_scc_correctE_text_closed3`):
`correct2_ofF` on the source's facts at `Accepted3a` (`hookOK_srcP1o3`,
`progInit3`, `srcSafeS_srcP1oX3`), the printed cells and the reads by
`hnum3`, `hrd3` (`srcNumS_of_accepted3aP`, `srcRd_isNumP3`, with `numQ` from
the placement check, `numQ_of_placeOK3`), the extern's loop by `hd3`
(`printL_of_accepted3a`), the segment obligations by `closed3InW_atT`.
-/

namespace Spike.Lib.LowerX64

open CoreLang CoreTerm
open Kraken.Promising Kraken.Promising.X64
open Scc.Sem Scc.Sem.X64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.X64
open Spike.Lib.Consumer1 Spike.Lib.X64Consumer Spike.Lib.X64ConsumerS Spike.Lib.X64ConsumerA
open Scc.Lower (litWalks2)

/-- **Every point of an `Accepted3a` program's walk has `numQ`** when the
x86-64 lowering's output passes `placeOKAt` (`numQ_of_placeOK`'s twin). -/
theorem numQ_of_placeOK3 {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {p : Prog}
    {sizes : List Nat} {labelOffs : List (String × Nat)} {Λ : Scc.Sem.Layout}
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true)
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
theorem hnum3 {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {p : Prog} {sizes : List Nat}
    {labelOffs : List (String × Nat)} {Λ : Scc.Sem.Layout} (hp : Scc.Lower.Accepted3a p = true)
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true)
    (arch : WeakMem.Arch) :
    Spike.Lib.LowerNode.SrcNumSP (SrcSem.srcP1o arch p) p Spike.Lib.LowerNode.PrintLd :=
  Spike.Lib.LowerNode.srcNumS_of_accepted3aP hp (numQ_of_placeOK3 h hp)
    (setupValWords_of_placeOKF h (Spike.Lib.LowerNode.SFacts.ofAcc3a hp))
    (fun _ hc => hc) (.inr (Spike.Lib.LowerNode.usesWc_srcP1o arch p))

/-- **The source's reads are numbers** (`hrd2`'s twin). -/
theorem hrd3 {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {p : Prog} {sizes : List Nat}
    {labelOffs : List (String × Nat)} {Λ : Scc.Sem.Layout} (hp : Scc.Lower.Accepted3a p = true)
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true)
    (arch : WeakMem.Arch) :
    SrcRd (SrcSem.srcP1o arch p) p Spike.Lib.LowerNode.IsNum :=
  Spike.Lib.LowerNode.srcRd_isNumP3 hp (numQ_of_placeOK3 h hp)
    (setupValWords_of_placeOKF h (Spike.Lib.LowerNode.SFacts.ofAcc3a hp))
    (fun _ hc => hc) (.inr (Spike.Lib.LowerNode.usesWc_srcP1o arch p))

open Scc.Cert.Link.X64 in
/-- **`x64_scc_correctE_text_closedAt2_atW` at `Accepted3a`**:
`correct2_ofF` on the source's facts at `Accepted3a`, from `In2XW` at
every admissible entry state. -/
theorem x64_scc_correctE_text_closedAt3_atW {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {p : Prog}
    {sizes : List Nat} {labelOffs : List (String × Nat)} {Λ : Scc.Sem.Layout}
    (hp : Scc.Lower.Accepted3a p = true)
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true)
    (H : ∀ E : Entry, E.Ok (lay2 Λ p) →
      ∀ h' : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true,
      In2XW h' E)
    {text : String} (hpa : Scc.Cert.Link.X64.parsesTo ⟨text, sizes, labelOffs⟩
      (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs).prog
      (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs).secs = true)
    {B : Scc.Sem.Budget} (hB : B.cells = Scc.Cert.PlaceOK.allocCells) {arch : WeakMem.Arch} :
    Scc.Sem.X64.CorrectE 1 (Scc.Sem.SrcSem.source (Scc.Sem.SrcSem.srcP1o arch p) p)
      { Λ with static := fun _ => none, imms := Spike.Lib.LowerNode.imms2Me Λ p } B ⟨text, sizes, labelOffs⟩ := by
  intro E hE
  obtain ⟨h1, h2⟩ := parsed_of_parsesTo hpa
  exact correct_of_parsed _ E h1 h2
    (correct2_ofF (Spike.Lib.LowerNode.hookOK_srcP1o3 hp arch) (progInit3 hp)
      (Spike.Lib.LowerNode.srcSafeS_srcP1oX3 hp arch) h (Spike.Lib.X64.Rt.ctrZ_ofPlaceOK h) hB hE
      (hnum3 hp h arch) (Spike.Lib.LowerNode.printL_of_accepted3a hp) (hrd3 hp h arch) (rest2X_ofInW h hE (H E hE h)))

/-- **The x86-64 compiler theorem for an `Accepted3a` program** at a
configuration with the header bound: `CorrectE` on the parsed output
(`x64_scc_correctE_text_closedAt3_atW` at `closed3InW_atT`). -/
theorem x64_scc_correctE_text_closed3 (cfg : Scc.Config) (hobj : Scc.Obj.nShift cfg.layout.obj < 22) :
    ∀ (pcfg : Scc.Cert.PlaceOK.Config) (p : CoreTerm.Prog) (sizes : List Nat)
    (labelOffs : List (String × Nat)) (Λ : Scc.Sem.Layout), Scc.Lower.Accepted3a p = true →
    Scc.Lower.mainRetOk p = true →
    placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true →
    CfgNeedOk pcfg = true →
    ∀ {text : String}, Scc.Cert.Link.X64.parsesTo ⟨text, sizes, labelOffs⟩
      (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs).prog
      (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs).secs = true →
    ∀ {B : Scc.Sem.Budget}, B.cells = Scc.Cert.PlaceOK.allocCells → ∀ {arch : WeakMem.Arch},
    Scc.Sem.X64.CorrectE 1 (Scc.Sem.SrcSem.source (Scc.Sem.SrcSem.srcP1o arch p) p)
      { Λ with static := fun _ => none, imms := Spike.Lib.LowerNode.imms2Me Λ p } B ⟨text, sizes, labelOffs⟩ := by
  intro pcfg p sizes labelOffs Λ hp hR h hcfg text hpa B hB arch
  exact x64_scc_correctE_text_closedAt3_atW hp h
    (closed3InW_atT cfg hobj pcfg p sizes labelOffs Λ hp hR hcfg) hpa hB

end Spike.Lib.LowerX64

/-- info: 'Spike.Lib.LowerX64.x64_scc_correctE_text_closed3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.x64_scc_correctE_text_closed3
