/-
**The AArch64 compiler theorem at `Accepted3a` on the post-pass text**
(untrusted; the twin of `Spike/Lib/LowerX64/G1Closed3PostFinal.lean`):
`a64_scc_correctE_text_closed3_final`, the twin of
`a64_scc_correctE_text_closed3` (`Spike/Lib/LowerA64/G1Closed3Final.lean`)
for the output after the granule pass, `ofFinal st final`
(`Scc/Cert/GranuleOutA64.lean`), in place of scc's output.

The certificate decides the stages (`h1`, `h2`, `h3`), the pass check
(`hc`), and `placeOKAt` and the loader's parse (`hpa`) on the post-pass
output. The post-pass output is `Out.ofEmitted` of scc's emission with the
post-pass instruction list (`ofEmittedW_final`), at which the closed3 chain
holds (the generated `Spike.Lib.LowerA64.W` declarations,
`Spike/Lib/R2W/A64/`); the branch-target check with gaps on the post-pass
list is `tgOkB2_post3` (`Spike/Lib/LowerA64/G1TgPost3.lean`).
-/
import Spike.Lib.R2W.A64.G1Closed3Final
import Spike.Lib.R2W.A64.G1Closed3G
import Spike.Lib.LowerA64.G1TgPost3

namespace Spike.Lib.LowerA64

open CoreLang CoreTerm
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64

/-- **The AArch64 compiler theorem for an `Accepted3a` program after the
granule pass** at a configuration with the header bound: `CorrectE` on the
parsed post-pass text (module docstring). -/
theorem a64_scc_correctE_text_closed3_final (cfg : Scc.Config) (hobj : Scc.Obj.nShift cfg.layout.obj < 22)
    (pcfg : Scc.Cert.PlaceOK.Config) (p : CoreTerm.Prog) (Λ : Scc.Sem.Layout)
    (hp : Scc.Lower.Accepted3a p = true) (hR : Scc.Lower.mainRetOk p = true)
    {ir : Scc.IR.Program} {setup : Bool} {items final tits : List Scc.Emit.A64.Item}
    {sps : List Scc.Emit.A64.Safepoint} {tbl : List Kraken.DataImage.Item}
    (h1 : lowered1 cfg p = some (ir, setup)) (h2 : Scc.Emit.A64.emitItemsMaps ir = .ok (items, sps))
    (h3 : Scc.Lower.A64.tablesOf ir items cfg.gcWit = .ok (tits, tbl))
    (hc : Scc.Cert.Granule.A64.check final items = true)
    (h : placeOKAt pcfg Λ (Scc.Cert.Granule.A64.ofFinal
      (ir, items, sps, tbl, (Scc.Lower.stackNeed .arm ir).toOption, setup) final) = true)
    (hcfg : CfgNeedOkA pcfg = true)
    {asm : String} (hpa : Scc.Cert.Link.A64.parsesTo asm
      (Scc.Cert.Granule.A64.ofFinal (ir, items, sps, tbl, (Scc.Lower.stackNeed .arm ir).toOption, setup) final).prog
      (Scc.Cert.Granule.A64.ofFinal (ir, items, sps, tbl, (Scc.Lower.stackNeed .arm ir).toOption, setup) final).secs
        = true)
    {B : Scc.Sem.Budget} (hB : B.cells = Scc.Cert.PlaceOK.allocCells) {arch : WeakMem.Arch} :
    Scc.Sem.A64.CorrectE 1 (Scc.Sem.SrcSem.source (Scc.Sem.SrcSem.srcP1o arch p) p)
      { Λ with static := fun _ => none, imms := Spike.Lib.LowerNode.imms2Me Λ p } B asm := by
  rw [← ofEmittedW_final h1 h2 h3] at h hpa
  exact W.a64_scc_correctE_text_closedAt3_atW hp h
    (fun _ hE h' => W.in2AW3_of2 h' hp hR hcfg hobj (tgOkB2_post3 hp h1 h2 h3 hc h') hE) hpa hB

end Spike.Lib.LowerA64

/-- info: 'Spike.Lib.LowerA64.a64_scc_correctE_text_closed3_final' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.a64_scc_correctE_text_closed3_final
