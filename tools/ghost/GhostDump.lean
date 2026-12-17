/-! # Ghost dump: the statements of a set of constants (untrusted tool; `tools/ghost/README.md`)

Appended to a Lean file by `tools/ghost/ghost_dump.sh`; `GHOST_MODE` and `GHOST_OUT` are
substituted. One line per non-internal constant:
`name<TAB>kind<TAB>typeHash<TAB>valueHash<TAB>typeText`, sorted by name.

* mode `module:M`: the constants the imported module `M` defines;
* mode `file`: the constants this file defines (the environment's local constants).

`typeHash` is `Expr.hash` of the statement; `valueHash` that of a definition's or opaque's body
(an inductive's: its constructors' types; a theorem's proof is not compared, `-`). -/
open Lean Meta in
#eval show MetaM Unit from do
  let env ← getEnv
  let mode : String := "GHOST_MODE"
  let kindOf (ci : ConstantInfo) : String := match ci with
    | .thmInfo _ => "thm" | .defnInfo _ => "def" | .inductInfo _ => "ind" | .ctorInfo _ => "ctor"
    | .recInfo _ => "rec" | .axiomInfo _ => "ax" | .opaqueInfo _ => "opaque" | .quotInfo _ => "quot"
  let valHash (ci : ConstantInfo) : String := match ci with
    | .defnInfo di => toString di.value.hash
    | .opaqueInfo oi => toString oi.value.hash
    | .inductInfo ii => toString (ii.ctors.foldl (fun h c => match env.find? c with
        | some cc => mixHash h cc.type.hash | none => h) (0 : UInt64))
    | _ => "-"
  let cs : List (Name × ConstantInfo) ←
    if mode == "file" then pure env.constants.map₂.toList
    else if mode.startsWith "module:" then do
      let m := (mode.drop 7).toName
      let some idx := env.getModuleIdx? m | throwError "ghost dump: module {m} is not imported"
      pure <| env.constants.map₁.toList.filter fun (n, _) => env.getModuleIdxFor? n == some idx
    else throwError "ghost dump: unknown mode {mode}"
  let mut out : Array String := #[]
  for (n, ci) in cs do
    if n.isInternalDetail then continue
    let t := (toString ci.type).replace "\n" " " |>.replace "\t" " "
    out := out.push s!"{n}\t{kindOf ci}\t{ci.type.hash}\t{valHash ci}\t{t}"
  IO.FS.writeFile "GHOST_OUT" ("\n".intercalate (out.qsort (· < ·)).toList ++ "\n")
  IO.println s!"GHOSTDUMP {mode}: {out.size} constants"
