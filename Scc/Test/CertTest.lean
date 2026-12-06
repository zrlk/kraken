import Lean
import Scc.Cert.Gen

/-!
# Tests of the certificate generator

`Scc.Cert.Gen.quote` gives Lean string literals that read back as the string
(Lean's own literal decoder), including leading spaces, tabs, backslashes,
quotes, control characters, non-ASCII text and an empty last line. Whole
certificates are generated and checked by `Scc/Test/run.sh`.
-/

namespace Scc.Test.Cert

open Scc.Cert.Gen

def samples : List String :=
  ["", "a", "\n", "line\n", "  two leading spaces\n\tand a tab\n",
   "back\\slash \"quoted\" \x01 \x7f é ∀ 🙂\r\n", " \n \n", "trailing space \nno newline"]

#guard samples.all fun s => Lean.Syntax.decodeStrLit (quote s) == some s

-- One source line per line of the string.
/--
info: "\
  ab\n\
  \x20c\n\
  "
-/
#guard_msgs in #eval IO.println (quote "ab\n c\n")

-- The configuration term names every field the command line sets.
/-- info: ({ arch := .arm, host := .linux, gc := .none } : Scc.Config) -/
#guard_msgs in #eval IO.println (cfgTerm { arch := .arm })

-- A certificate imports one ISA's support modules, embeds both texts with
-- their digests, and states the lowerability theorem.
#guard
  let c := render { arch := .x64 } "t.w" "src\n" "asm\n" none [] { hasNeed := true }
  c.startsWith "import Scc.Cert.X64\nimport Scc.Cert.OutStageX64\nimport Scc.Cert.OutStageWX64\nimport Scc.Cert.MapsPartX64\nimport Scc.Cert.MapsFast\nimport Scc.Cert.SrcTerm\n" &&
  (c.splitOn "-- SHA-256 (UTF-8): ").length == 3 &&
  (c.splitOn "theorem lowerable : Scc.Emit.X64.ProgramWCLowerable prog := by decide +kernel").length == 2 &&
  (c.splitOn "#guard Scc.Cert.X64.reproduces config source asm").length == 2
#guard (render { arch := .arm } "t.w" "" "" none [] { hasNeed := true }).startsWith
  "import Scc.Cert.Arm\nimport Scc.Cert.OutStageA64\nimport Scc.Cert.OutStageWA64\nimport Scc.Cert.MapsPartA64\nimport Scc.Cert.MapsFast\nimport Scc.Cert.SrcTerm\n"

-- On both ISAs a file with a stack need table states the GC tables at
-- `configW` (`prog_tablesW`), that run's agreement with scc's
-- (`prog_sameAsScc`) and the tables at `config` (`prog_tablesOk`), each once,
-- and pins the axioms of the last two (the expected list with its
-- `#guard_msgs` check); with `spawn`, the spawn module is imported between
-- `OutStage` and `OutStageW`.
#guard [Arch.x64, Arch.arm].all fun a =>
  let c := render { arch := a } "t.w" "" "" none [] { hasNeed := true }
  (c.splitOn "theorem prog_tablesW ").length == 2 &&
  (c.splitOn "theorem prog_sameAsScc ").length == 2 &&
  (c.splitOn "theorem prog_tablesOk ").length == 2 &&
  (c.splitOn "/-- info: 'SccCertificate.prog_sameAsScc' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n#guard_msgs in #print axioms prog_sameAsScc\n").length == 2 &&
  (c.splitOn "/-- info: 'SccCertificate.prog_tablesOk' depends on axioms: [propext, Classical.choice, Quot.sound] -/\n#guard_msgs in #print axioms prog_tablesOk\n").length == 2
#guard (render { arch := .x64 } "t.w" "" "" none [] { hasNeed := true, spawn := true }).startsWith
  "import Scc.Cert.X64\nimport Scc.Cert.OutStageX64\nimport Scc.Cert.SpawnX64\nimport Scc.Cert.OutStageWX64\n"
#guard (render { arch := .arm } "t.w" "" "" none [] { hasNeed := true, spawn := true }).startsWith
  "import Scc.Cert.Arm\nimport Scc.Cert.OutStageA64\nimport Scc.Cert.SpawnA64\nimport Scc.Cert.OutStageWA64\n"

-- It states acceptance, placement and both together for an accepted
-- program with a stack need table; for another, its non-acceptance and
-- placement only; without a stack need table, nothing but the source and the
-- reason (no partial certificate).
#guard
  let c := render { arch := .arm } "t.w" "" "" none [] { accepted := true, hasNeed := true }
  (c.splitOn "theorem prog_accepted : Scc.Lower.Accepted0 prog_src = true").length == 2 &&
  (c.splitOn "theorem prog_placeOK : ").length == 2 &&
  (c.splitOn "theorem prog_cert_ready : ").length == 2 &&
  (c.splitOn "#guard Scc.Cert.Link.A64.parsesTo asm out.prog out.secs").length == 2
#guard
  let c := render { arch := .x64 } "t.w" "" "" (some ([], [])) [] { hasNeed := true }
  (c.splitOn "theorem prog_not_accepted : Scc.Lower.Accepted0 prog_src = false").length == 2 &&
  (c.splitOn "theorem prog_placeOK : ").length == 2 &&
  (c.splitOn "theorem prog_cert_ready").length == 1 &&
  (c.splitOn "Placement holds; `prog_src` is outside `Accepted0`, so no correctness claim").length == 2 &&
  (c.splitOn "#guard Scc.Cert.Link.X64.parsesTo ⟨asm, sizes, labelOffs⟩ out.prog out.secs").length == 2
-- On both ISAs, a program in `Accepted1` also gets `prog_accepted1` (the
-- fragment of the compiler theorems over `Accepted1`), whether or not it is
-- in `Accepted0`. An `Accepted0` program's file is otherwise as before
-- (`prog_accepted`, `prog_cert_ready`).
#guard
  let c := render { arch := .arm } "t.w" "" "" none [] { accepted := true, accepted1 := true, hasNeed := true }
  (c.splitOn "theorem prog_accepted : Scc.Lower.Accepted0 prog_src = true").length == 2 &&
  (c.splitOn "theorem prog_accepted1 : Scc.Lower.Accepted1 prog_src = true").length == 2 &&
  (c.splitOn "theorem prog_cert_ready : ").length == 2
#guard
  let c := render { arch := .arm } "t.w" "" "" none [] { accepted1 := true, hasNeed := true }
  (c.splitOn "theorem prog_not_accepted : Scc.Lower.Accepted0 prog_src = false").length == 2 &&
  (c.splitOn "theorem prog_accepted1 : Scc.Lower.Accepted1 prog_src = true").length == 2 &&
  (c.splitOn "theorem prog_cert_ready").length == 1 &&
  (c.splitOn "outside `Accepted0` and in `Accepted1`").length == 2
#guard
  let c := render { arch := .x64 } "t.w" "" "" (some ([], [])) [] { accepted := true, accepted1 := true, hasNeed := true }
  (c.splitOn "theorem prog_accepted : Scc.Lower.Accepted0 prog_src = true").length == 2 &&
  (c.splitOn "theorem prog_accepted1 : Scc.Lower.Accepted1 prog_src = true").length == 2 &&
  (c.splitOn "x64_scc_correctE_text_closedAt1").length == 3 &&
  (c.splitOn "theorem prog_cert_ready : ").length == 2
#guard
  let c := render { arch := .x64 } "t.w" "" "" (some ([], [])) [] { accepted1 := true, hasNeed := true }
  (c.splitOn "theorem prog_not_accepted : Scc.Lower.Accepted0 prog_src = false").length == 2 &&
  (c.splitOn "theorem prog_accepted1 : Scc.Lower.Accepted1 prog_src = true").length == 2 &&
  (c.splitOn "theorem prog_cert_ready").length == 1 &&
  (c.splitOn "x86-64 compiler theorem over `Accepted1` covers it").length == 2 &&
  (c.splitOn "MainFrame1Ok").length == 2
#guard
  let c := render { arch := .x64 } "t.w" "" "" (some ([], [])) [] { accepted := true, hasNeed := true }
  (c.splitOn "theorem prog_accepted1").length == 1
-- The emitter is checked per function (`emitItemsMaps_of_stages`): one
-- `emit_eq_i` per function of the lowered IR; on x64 each starts at the local
-- label number its predecessor's literal leaves.
#guard
  let c := render { arch := .arm } "t.w" "" "" none [] { hasNeed := true, funcs := 2 }
  (c.splitOn "theorem emit_eq_").length == 3 &&
  (c.splitOn "theorem pre_eq : Scc.Emit.A64.emitPre loweredLit.1").length == 2 &&
  (c.splitOn "Scc.Emit.A64.emitItemsMaps_of_stages pre_eq funcs_eq post_eq").length == 2 &&
  (c.splitOn "mapM_ok_cons emit_eq_0 <|\n    Scc.Cert.OutLit.mapM_ok_cons emit_eq_1 <|\n    rfl").length == 2
#guard
  let c := render { arch := .x64 } "t.w" "" "" (some ([], [])) [] { hasNeed := true, funcs := 2 }
  (c.splitOn "theorem emit_eq_").length == 3 &&
  (c.splitOn "loweredLit.1.funcs[1]! emitLit_0.2.1 = .ok emitLit_1").length == 2 &&
  (c.splitOn "Scc.Emit.X64.emitFuncs_cons emit_eq_1 <|\n    rfl").length == 2 &&
  (c.splitOn "Scc.Emit.X64.emitItemsMaps_of_stages pre_eq funcs_eq post_eq").length == 2
-- The tables are checked per function (`tablesPart`): three parts each,
-- chained to `tables_ok`, on the ISA's slice; none without the staged emitter's
-- functions.
#guard
  let c := render { arch := .arm } "t.w" "" "" none [] { hasNeed := true, funcs := 2 }
  (c.splitOn "import Scc.Cert.MapsPartA64").length == 2 &&
  (c.splitOn "theorem tables_s_").length == 3 && (c.splitOn "theorem tables_w_").length == 3 &&
  (c.splitOn "theorem tables_c_").length == 3 && (c.splitOn "theorem tables_g_").length == 3 &&
  (c.splitOn "theorem tables_t_").length == 3 &&
  (c.splitOn "theorem tails_eq : loweredLit.1.funcs.map (·.name) = tailsLit := by kernel_rfl").length == 2 &&
  (c.splitOn "Scc.Cert.Maps.fnsOkFrom_cons tables_fn_1 <|\n    rfl").length == 2 &&
  (c.splitOn "theorem tables_ok : Scc.Cert.Maps.FnsOk (loweredLit.1.funcs.map (·.name)) (Scc.Cert.MapsA64.sliceFn loweredLit.1 areasLit emittedLit.1 emittedLit.2) loweredLit.1.funcs.length :=").length == 2
#guard
  let c := render { arch := .x64 } "t.w" "" "" (some ([], [])) [] { hasNeed := true, funcs := 2 }
  (c.splitOn "theorem tables_ok : Scc.Cert.Maps.FnsOk (loweredLit.1.funcs.map (·.name)) (Scc.Cert.MapsX64.sliceFn loweredLit.1 emittedLit.1 emittedLit.2 sizes) loweredLit.1.funcs.length :=").length == 2
#guard
  let c := render { arch := .arm } "t.w" "" "" none [] { hasNeed := true }
  (c.splitOn "tables_ok").length == 1
-- The size table's labels are checked `sizesChunk` per kernel run.
#guard
  let offs := (List.range 70).map fun i => (s!"L{i}", i)
  let c := render { arch := .x64 } "t.w" "" "" (some ([], offs)) [] { hasNeed := true }
  (c.splitOn "theorem sizes_offs_").length == 3 &&
  (c.splitOn "Scc.Cert.X64.offsAll_drop 64 sizes_offs_1 <|\n    by decide +kernel").length == 2 &&
  (c.splitOn "Scc.Cert.X64.sizesOkFast_of_chunks walk_eq sizes_end sizes_offs").length == 2
-- The fail-fast check (`failFastGuard`): once, before `out_eq` (and so before the decisions),
-- the statement the file makes evaluated on `outLit`: `placeOK`'s components (`placeOK2`'s with
-- `spawn`), or the failing component's (`fails`); none with `granule` (no `outLit`).
#guard
  let ff := "#eval show IO Unit from do\n  if let some n := Scc.Cert.PlaceOK.Checks.firstFail (Scc.Cert.PlaceOK.A64.checks placeCfg) (Scc.Cert.PlaceOK.A64.tablesOf placeCfg) outLit then\n    let msg := s!\"scc certificate: placeOK fails on outLit at A{n}"
  let c := render { arch := .arm } "t.w" "" "" none [] { accepted := true, hasNeed := true }
  (c.splitOn ff).length == 2 && (((c.splitOn "theorem out_eq").headD "").splitOn ff).length == 2 &&
  (c.splitOn "    IO.Process.exit 1\n").length == 2 &&
  (c.splitOn "    let child ← IO.Process.spawn\n      { cmd := \"sh\", args := #[\"-c\", \"printf '%s\\\\n' \\\"$1\\\" >&2\", \"sh\", msg], stdout := .null }\n    let _ ← child.wait\n    IO.Process.exit 1\n").length == 2
#guard
  let c := render { arch := .x64 } "t.w" "" "" (some ([], [])) [] { hasNeed := true, spawn := true }
  (c.splitOn "firstFail (Scc.Cert.Spawn.X64.checks2 placeCfg) (Scc.Cert.PlaceOK.X64.tablesOf placeCfg) outLit then").length == 2
#guard
  let c := render { arch := .x64 } "t.w" "" "" (some ([], [])) [] { hasNeed := true, fails := some 4 }
  (c.splitOn "  if Scc.Cert.PlaceOK.X64.a4 placeCfg outLit (Scc.Cert.PlaceOK.X64.tablesOf placeCfg outLit) then\n    let msg := \"scc certificate: A4 holds of outLit").length == 2 &&
  (c.splitOn "firstFail").length == 1
#guard ((render { arch := .arm } "t.w" "" "" none [] { hasNeed := true, granule := true }).splitOn
  "#eval show IO Unit").length == 1
-- With a failing component (`scc --cert-fails 11`) the file proves `placeOK`
-- false at it, and states neither `prog_placeOK` nor `prog_cert_ready`.
#guard
  let c := render { arch := .arm } "t.w" "" "" none [] { accepted := true, hasNeed := true, fails := some 11 }
  (c.splitOn "theorem prog_placeOK_11 : Scc.Cert.PlaceOK.A64.a11 outLit").length == 2 &&
  (c.splitOn "placeOK_eq_false_of_a11 prog_placeOK_11").length == 2 &&
  (c.splitOn "theorem prog_placeOK_1 : ").length == 1 &&
  (c.splitOn "theorem prog_not_placeOK : ").length == 2 &&
  (c.splitOn "theorem prog_placeOK : ").length == 1 &&
  (c.splitOn "theorem prog_cert_ready").length == 1 &&
  (c.splitOn "`prog_cert_ready` states").length == 1
#guard
  let c := render { arch := .x64 } "t.w" "" "" (some ([], [])) [] { hasNeed := true, fails := some 4 }
  (c.splitOn "theorem prog_placeOK_4 : Scc.Cert.PlaceOK.X64.a4 placeCfg outLit").length == 2 &&
  (c.splitOn "theorem prog_not_placeOK : ").length == 2
#guard
  let c := render { arch := .x64 } "t.w" "" "" (some ([], [])) [] { hasNeed := true }
  (c.splitOn "theorem prog_placeOK_11 : Scc.Cert.PlaceOK.X64.a11 outLit").length == 2 &&
  (c.splitOn "prog_placeOK_8 prog_placeOK_9 prog_placeOK_11").length == 2
#guard
  let c := render { arch := .arm } "t.w" "src\n" "" none [] { accepted := true }
  c == renderOutside { arch := .arm } "t.w" "src\n" &&
  (c.splitOn outsideMark).length == 2 && (c.splitOn "theorem").length == 1 &&
  (c.splitOn "import").length == 1
-- With `granule` (`scc --granule`) the file imports the post-pass output's module, passes
-- the flag to the reproducibility check, relates the pass's items to the emitter's
-- (`final_check`, `outF_out`) and states placement of the post-pass output `outF`, decided on
-- `outFLit`; it states no `out_eq` and no `outLit`. On x86-64 it keeps the assembler's table
-- and checks the cells (`cells_eq`), with no size walk of its own (A2 checks the sizes).
#guard
  let c := render { arch := .arm } "t.w" "" "" none [] { accepted := true, hasNeed := true, granule := true }
  c.startsWith "import Scc.Cert.Arm\nimport Scc.Cert.OutStageA64\nimport Scc.Cert.GranuleOutA64\n" &&
  (c.splitOn "#guard Scc.Cert.Arm.reproduces config source asm (granule := true)").length == 2 &&
  (c.splitOn "theorem final_check : Scc.Cert.Granule.A64.check finalLit emittedLit.1 = true").length == 2 &&
  (c.splitOn "Scc.Cert.Granule.A64.ofFinal_of_stages lowered_eq emitted_eq tables_eq final_check\n    blocksF_eq").length == 2 &&
  (c.splitOn "theorem prog_placeOK : Scc.Cert.PlaceOK.A64.placeOK placeCfg outF = true").length == 2 &&
  (c.splitOn "theorem prog_placeOK_1 : Scc.Cert.PlaceOK.A64.a1 outFLit").length == 2 &&
  (c.splitOn "#guard Scc.Cert.Link.A64.parsesTo asm outF.prog outF.secs").length == 2 &&
  (c.splitOn "theorem out_eq :").length == 1 && (c.splitOn "def outLit").length == 1
#guard
  let c := render { arch := .x64 } "t.w" "" "" (some ([], [])) [] { hasNeed := true, granule := true }
  (c.splitOn "def sizes : List Nat").length == 2 && (c.splitOn "def labelOffs").length == 2 &&
  (c.splitOn "progT").length == 1 && (c.splitOn "theorem sizes_ok").length == 1 &&
  (c.splitOn "theorem walk_eq").length == 1 &&
  (c.splitOn "theorem cells_eq :").length == 2 &&
  (c.splitOn "ofFinal_of_stages sizes labelOffs lowered_eq emitted_eq tables_eq final_check cells_eq").length == 2 &&
  (c.splitOn "#guard Scc.Cert.Link.X64.parsesTo ⟨asm, sizes, labelOffs⟩ outF.prog outF.secs").length == 2
-- Without it, none of that.
#guard
  let c := render { arch := .x64 } "t.w" "" "" (some ([], [])) [] { hasNeed := true }
  (c.splitOn "GranuleOut").length == 1 && (c.splitOn "outF").length == 1 &&
  (c.splitOn "(granule := true)").length == 1 && (c.splitOn "progT").length == 1

end Scc.Test.Cert
