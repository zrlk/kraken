/-
Untrusted tooling: the closed3 cone, the declarations reachable from the closed3
theorem whose type names `Out.ofEmitted`, one `T <module> <decl>` line each, written to
$R2_OUT (tools/r2/check.sh --cone sorts and compares them with tools/r2/cone_ISA.txt).
-/
import Spike.Lib.LowerX64.G1Closed3Final
open Lean Meta Elab Command

partial def reach (env : Environment) (root : Name) : NameSet := Id.run do
  let mut seen : NameSet := {}
  let mut todo : Array Name := #[root]
  while h : todo.size > 0 do
    let n := todo.back
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    match env.find? n with
    | some ci =>
      let v : Option Expr := match ci with
        | .thmInfo t => some t.value
        | .defnInfo d => some d.value
        | _ => none
      let used := ci.type.getUsedConstants ++ (v.map (·.getUsedConstants) |>.getD #[])
      for u in used do
        if !seen.contains u then
          let m := (env.getModuleIdxFor? u).map (fun i => env.header.moduleNames[i.toNat]!)
          if m.any (fun mn => mn.getRoot == `Spike || mn.getRoot == `Scc) || m.isNone then
            todo := todo.push u
    | none => pure ()
  return seen

def report (root oe : Name) : CommandElabM Unit := do
  let env ← getEnv
  let s := reach env root
  let mut nT := 0
  let mut nV := 0
  let mut mods : NameSet := {}
  let mut lines : Array String := #[]
  for n in s.toList do
    if let some ci := env.find? n then
      let m := (env.getModuleIdxFor? n).map (fun i => env.header.moduleNames[i.toNat]!) |>.getD `none
      if m.getRoot != `Spike then continue
      let inT := ci.type.getUsedConstants.contains oe
      if inT then
        nT := nT + 1; mods := mods.insert m
        lines := lines.push s!"T {m} {n}"
  logInfo m!"{root}: reachable {s.size}; Spike decls with {oe} in type: {nT}; modules {mods.size}"
  let out := (← IO.getEnv "R2_OUT").getD s!"cone_{root.getString!}.txt"
  IO.FS.writeFile out (String.intercalate "\n" lines.toList ++ "\n")

run_cmd report `Spike.Lib.LowerX64.x64_scc_correctE_text_closed3 `Scc.Cert.PlaceOK.X64.Out.ofEmitted
