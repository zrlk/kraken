/-
**The x86-64 compiler theorem at `Accepted3a` on the post-pass text**
(untrusted): `x64_scc_correctE_text_closed3_final`, the twin of
`x64_scc_correctE_text_closed3` (`Spike/Lib/LowerX64/G1Closed3Final.lean`)
for the output after the granule pass, `ofFinal sizes labelOffs st final`
(`Scc/Cert/GranuleOutX64.lean`), in place of scc's output.

A certificate of a program built with the pass decides the stages of the
lowering and the emitter (`h1`, `h2`, `h3`), the pass check (`hc`), and
`placeOKAt` and the loader's parse (`hpa`) on the post-pass output itself;
`sizes` and `labelOffs` are the assembler's of the rendered post-pass text.
The post-pass output is `Out.ofEmitted` of scc's emission with the
post-pass instruction list (`ofEmittedW_final`), at which the closed3
chain holds (the generated `Spike.Lib.LowerX64.W` declarations,
`Spike/Lib/R2W/X64/`); the branch-target check on the post-pass cells is
`tgOkB_post3` (`Spike/Lib/LowerX64/G1TgPost3.lean`).
-/
import Spike.Lib.R2W.X64.G1Closed3Final
import Spike.Lib.R2W.X64.G1Closed3
import Spike.Lib.LowerX64.G1TgPost3

namespace Spike.Lib.LowerX64

open CoreLang CoreTerm
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.X64

/-- **The x86-64 compiler theorem for an `Accepted3a` program after the
granule pass** at a configuration with the header bound: `CorrectE` on the
parsed post-pass text (module docstring). -/
theorem x64_scc_correctE_text_closed3_final (cfg : Scc.Config) (hobj : Scc.Obj.nShift cfg.layout.obj < 22)
    (pcfg : Scc.Cert.PlaceOK.Config) (p : CoreTerm.Prog) (sizes : List Nat)
    (labelOffs : List (String × Nat)) (Λ : Scc.Sem.Layout) (hp : Scc.Lower.Accepted3a p = true)
    (hR : Scc.Lower.mainRetOk p = true)
    {ir : Scc.IR.Program} {setup : Bool} {items final tits : List Scc.Emit.X64.Item}
    {sps : List (String × List Int × List Int)} {tbl : List Kraken.DataImage.Item}
    (h1 : lowered1 cfg p = some (ir, setup)) (h2 : Scc.Emit.X64.emitItemsMaps ir = .ok (items, sps))
    (h3 : Scc.Lower.X64.tablesOf ir items cfg.gcWit = .ok (tits, tbl))
    (hc : Scc.Cert.Granule.X64.check final items = true)
    (h : placeOKAt pcfg Λ (Scc.Cert.Granule.X64.ofFinal sizes labelOffs
      (ir, items, sps, tbl, (Scc.Lower.stackNeed .x64 ir).toOption, setup) final) = true)
    (hcfg : CfgNeedOk pcfg = true)
    {text : String} (hpa : Scc.Cert.Link.X64.parsesTo ⟨text, sizes, labelOffs⟩
      (Scc.Cert.Granule.X64.ofFinal sizes labelOffs
        (ir, items, sps, tbl, (Scc.Lower.stackNeed .x64 ir).toOption, setup) final).prog
      (Scc.Cert.Granule.X64.ofFinal sizes labelOffs
        (ir, items, sps, tbl, (Scc.Lower.stackNeed .x64 ir).toOption, setup) final).secs = true)
    {B : Scc.Sem.Budget} (hB : B.cells = Scc.Cert.PlaceOK.allocCells) {arch : WeakMem.Arch} :
    Scc.Sem.X64.CorrectE 1 (Scc.Sem.SrcSem.source (Scc.Sem.SrcSem.srcP1o arch p) p)
      { Λ with static := fun _ => none, imms := Spike.Lib.LowerNode.imms2Me Λ p } B ⟨text, sizes, labelOffs⟩ := by
  rw [← ofEmittedW_final sizes labelOffs h1 h2 h3] at h hpa
  exact W.x64_scc_correctE_text_closedAt3_atW hp h
    (fun _ hE h' => W.in2XW3_of h' hp hR hcfg hobj (tgOkB_post3 sizes hp h1 h2 h3 hc) hE) hpa hB

end Spike.Lib.LowerX64

/-- info: 'Spike.Lib.LowerX64.x64_scc_correctE_text_closed3_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.x64_scc_correctE_text_closed3_final
