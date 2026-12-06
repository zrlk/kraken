import Scc.Cli
import Scc.Lower.RestrictedX64
import Scc.Be.InlineW
import Scc.Be.LeanLit

/-!
# scc-be-check: the back-end checker on scc's x64 output (untrusted, spike driver)

```
scc-be-check [-I dir]... [--asm text.s] [--wit wit.txt] [--lean FUNC out.lean] [--quiet] prog.w|prog.u
```

Compiles the program as `scc-x64` does (frontend, lowering, restricted functions, emission),
then checks every function's code with `Scc.Be.checkFunc` against the spill-all witness (each
IR register in its frame slot; the location maps are the live-in sets of `StackMap.liveIns`).

* `--asm text.s`: check the functions of this assembler text (read with Kraken's parser)
  instead of the emitted ones; `--wit wit.txt`: location maps for it, lines
  `FUNC LABEL REG LOC` (`LOC` a register name such as `rbx` or a frame offset such as `-24`),
  replacing the spill-all location of `REG` at `LABEL`'s entry; `FUNC slot OFF LOC`: every
  register of spill slot `OFF` is at `LOC` in every block; `FUNC save REG OFF`: callee-saved
  `REG` kept in frame word `OFF`; `FUNC spadd LABEL LOC` / `FUNC spdel LABEL LOC`: add or remove
  a listed location of safepoint `LABEL`; `FUNC frame N` sets the frame size.
* `--lean FUNC out.lean`: write a Lean file that decides `checkFunc` of `FUNC` by
  `decide +kernel`, on literals of the IR function, its code and its witness.

Prints one line per function (`ok`, or the refusal) and a summary; exit status 0 when every
non-runtime function passes, 3 otherwise.
-/

namespace Scc.Be.Main

open Scc Scc.Be.LeanLit

def regOfName? (s : String) : Option Nat :=
  let names := ["rax", "rbx", "rcx", "rdx", "rsi", "rdi", "rsp", "rbp", "r8", "r9", "r10", "r11",
    "r12", "r13", "r14", "r15"]
  names.idxOf? s

/-- The code of a function: its directives from its label to the next global label. -/
def funcCode (prog : List Directive) (name : String) : List Directive :=
  match prog.dropWhile (fun d => match d with | .label l => l != name | _ => true) with
  | [] => []
  | d :: rest => d :: rest.takeWhile fun d => match d with
    | .label l => l.startsWith ".L"
    | _ => true

/-- The spill-all witness of `f`. -/
def spillWitness (p : IR.Program) (areas : List (IR.Sym × Nat)) (f : IR.Func)
    (sps : List (String × List Int × List Int)) : FuncW :=
  let fr := Scc.Emit.X64.frameOf areas f
  let slot (r : IR.Reg) : Loc :=
    match fr.slots.find? (·.1 == r) with
    | some (_, k) => .slot (-(8 * ((k : Int) + 1)))
    | none => .slot 0
  let live := IR.StackMap.liveIns f
  let pre := ".L" ++ f.name ++ "."
  { frameSize := fr.size, outWords := Scc.Emit.X64.outWords areas f,
    maps := live.map fun (l, rs) => (l, rs.map fun r => (r, slot r)),
    safepoints := if p.growth.isSome then
      (sps.filter (·.1.startsWith pre)).map fun (l, s, h) => (l, (s ++ h).map Loc.slot) else [] }

/-- Apply witness lines for function `fn`. -/
def applyWit (fn : String) (lines : List String) (w : FuncW) : FuncW := Id.run do
  let mut w := w
  for ln in lines do
    match (ln.splitOn " ").filter (· != "") with
    | [f, "frame", n] =>
      if f == fn then w := { w with frameSize := n.toNat! }
    | [f, "out", n] =>
      if f == fn then w := { w with outWords := n.toNat! }
    | [f, "slot", o, loc] =>
      if f == fn then
        let lc : Loc := match regOfName? loc with
          | some i => .reg i
          | none => .slot loc.toInt!
        let off := o.toInt!
        w := { w with maps := w.maps.map fun (b, m) =>
          (b, m.map fun (r, l) => if l == .slot off then (r, lc) else (r, l)) }
    | [f, "spadd", l, loc] =>
      if f == fn then
        let lc : Loc := match regOfName? loc with
          | some i => .reg i
          | none => .slot loc.toInt!
        w := { w with safepoints := w.safepoints.map fun (b, ls) => if b == l then (b, lc :: ls) else (b, ls) }
    | [f, "spdel", l, loc] =>
      if f == fn then
        let lc : Loc := match regOfName? loc with
          | some i => .reg i
          | none => .slot loc.toInt!
        w := { w with safepoints := w.safepoints.map fun (b, ls) => if b == l then (b, ls.filter (· != lc)) else (b, ls) }
    | [f, "save", r, o] =>
      if f == fn then
        match regOfName? r with
        | some i => w := { w with saved := (i, o.toInt!) :: w.saved }
        | none => pure ()
    | [f, l, r, loc] =>
      if f == fn then
        let lc : Loc := match regOfName? loc with
          | some i => .reg i
          | none => .slot loc.toInt!
        w := { w with maps := w.maps.map fun (b, m) =>
          if b == l then (b, (r, lc) :: m.filter (·.1 != r)) else (b, m) }
    | _ => pure ()
  return w

def isRuntime (n : String) : Bool := n.startsWith "scc_rt_" || n == "_start"

/-- A callee the inliner may substitute (the quality back end's rule): a leaf of at most 40
instructions with no stack registers, whose instructions and terminators `inlineIR` renames. -/
def inlinable (g : IR.Func) : Bool :=
  !isRuntime g.name && g.stackRegs.isEmpty && (g.blocks.map (·.insts.length)).sum ≤ 40 &&
  g.blocks.all fun b => b.insts.all (fun i => (InlineW.renInst id i).isSome) &&
    match b.term with
    | .ret _ | .jmp _ | .br .. | .unreachable => true
    | _ => false

/-- Every call of `f` to an inlinable callee, in code order. -/
def autoSites (p : IR.Program) (f : IR.Func) : List Site :=
  f.blocks.flatMap fun b => b.insts.zipIdx.filterMap fun (i, j) =>
    match i with
    | .call ds g args =>
      match p.funcs.find? (·.name == g) with
      | some gf =>
        let rets := gf.blocks.all fun b => match b.term with
          | .ret vs => ds.length ≤ vs.length
          | _ => true
        if g != f.name && inlinable gf && rets && gf.params.length == args.length then
          some { label := b.label, idx := j, callee := g }
        else none
      | none => none
    | _ => none

/-- Witness lines `FUNC inline BLOCK IDX CALLEE` (in site order). -/
def witSites (fn : String) (lines : List String) : List Site :=
  lines.filterMap fun ln => match (ln.splitOn " ").filter (· != "") with
    | [f, "inline", b, i, g] => if f == fn then some { label := b, idx := i.toNat!, callee := g } else none
    | _ => none

def main (args : List String) : IO UInt32 := do
  let rec parse : List String → List String → Option String → Option String →
      Option (String × String) → Bool → Option String → IO (List String × Option String ×
        Option String × Option (String × String) × Bool × Option String)
    | [], incl, asm, wit, lean, q, inp => pure (incl, asm, wit, lean, q, inp)
    | "-I" :: d :: r, incl, asm, wit, lean, q, inp => parse r (incl ++ [d]) asm wit lean q inp
    | "--asm" :: f :: r, incl, _, wit, lean, q, inp => parse r incl (some f) wit lean q inp
    | "--wit" :: f :: r, incl, asm, _, lean, q, inp => parse r incl asm (some f) lean q inp
    | "--lean" :: fn :: o :: r, incl, asm, wit, _, q, inp => parse r incl asm wit (some (fn, o)) q inp
    | "--quiet" :: r, incl, asm, wit, lean, _, inp => parse r incl asm wit lean true inp
    | x :: r, incl, asm, wit, lean, q, _ => parse r incl asm wit lean q (some x)
  let allF : Option String := match args.dropWhile (· != "--lean-all") with
    | _ :: f :: _ => some f
    | _ => none
  let args := match args.idxOf? "--lean-all" with
    | some i => args.take i ++ args.drop (i + 2)
    | none => args
  let inlAll := args.contains "--inline-all"
  let splitN : Nat := match args.dropWhile (· != "--split") with
    | _ :: n :: _ => n.toNat!
    | _ => 1
  let args := match args.idxOf? "--split" with
    | some i => args.take i ++ args.drop (i + 2)
    | none => args
  let mut secs : Array (String × Nat) := #[]
  let strictSl := args.contains "--strict-slots"
  let args := args.filter (· != "--strict-slots")
  let dumpF : Option String := match args.dropWhile (· != "--dump-inline") with
    | _ :: f :: _ => some f
    | _ => none
  let args := match args.idxOf? "--dump-inline" with
    | some i => args.take i ++ args.drop (i + 2)
    | none => args
  let mut dump : String := ""
  let args := args.filter (· != "--inline-all")
  let (incl, asm, witF, lean, quiet, inp) ← parse args [] none none none false none
  let some input := inp | IO.eprintln "scc-be-check: no input"; return 2
  let src ← IO.FS.readFile input
  let c ← if input.endsWith ".u" then do
      match ← UFront.elaborateIO input incl with
      | .error _ => IO.eprintln s!"{input}: frontend error"; return 1
      | .ok e =>
        match Frontend.parse e.text with
        | .error _ => IO.eprintln s!"{input}: parse error"; return 1
        | .ok p => match Frontend.ofProg e.text p with
          | .ok c => pure c
          | .error _ => IO.eprintln s!"{input}: frontend error"; return 1
    else match Frontend.run src with
      | .ok c => pure c
      | .error _ => IO.eprintln s!"{input}: frontend error"; return 1
  let cfg : Config := { arch := .x64 }
  let low ← match Lower.lowerCheckedLvb .off cfg c with
    | .ok l => pure l
    | .error m => IO.eprintln s!"{input}: {m}"; return 1
  let low ← match Lower.Restricted.apply .x64 low with
    | .ok (l, _) => pure l
    | .error m => IO.eprintln s!"{input}: {m}"; return 1
  let e ← match Lower.X64.Restricted.emitAllR low with
    | .ok e => pure e
    | .error m => IO.eprintln s!"{input}: {m}"; return 1
  let p := e.low.ir
  let areas ← match Scc.Emit.X64.emitPre p with
    | .ok a => pure a
    | .error m => IO.eprintln s!"{input}: {m}"; return 1
  let prog ← match asm with
    | none => pure (Scc.Emit.X64.directives e.items)
    | some f => do
      let t ← IO.FS.readFile f
      match Scc.Emit.X64.reparse t with
      | .ok d => pure d
      | .error m => IO.eprintln s!"{f}: {m}"; return 2
  let witLines ← match witF with
    | none => pure []
    | some f => do pure ((← IO.FS.readFile f).splitOn "\n")
  let mut all : String := "import Scc.Be.Check\n\n/-! Generated by scc-be-check: every user function: literals, keying by `rfl` in pieces, each part by `decide +kernel`. -/\n\n"
  let mut nOk := 0
  let mut nBad := 0
  let mut nRtOk := 0
  let mut nRtBad := 0
  let mut nInsn := 0
  for f0 in p.funcs do
    let sites := match witSites f0.name witLines with
      | [] => if inlAll && !isRuntime f0.name then autoSites p f0 else []
      | ss => ss
    let (f, code, sps) ← if sites.isEmpty then
        pure (f0, funcCode prog f0.name, e.safepoints)
      else match inlineIR f0 p.funcs sites with
        | .error m => do
          IO.println s!"REFUSED {f0.name}: {m}"
          nBad := nBad + 1
          continue
        | .ok ft =>
          match Scc.Emit.X64.emitFuncAt p areas ft 0 with
            | .ok (items, _, ms) => do
              if dumpF.isSome then
                match Scc.Emit.X64.render items with
                | .ok t => dump := dump ++ t
                | .error m => IO.eprintln s!"{f0.name}: {m}"
              -- with `--asm`, the given text's code; the safepoints are the spill-all ones
              let code := if asm.isSome then funcCode prog f0.name
                else funcCode (Scc.Emit.X64.directives items) ft.name
              pure (ft, code, ms)
            | .error m => do
              IO.println s!"REFUSED {f0.name}: emit: {m}"
              nBad := nBad + 1
              continue
    if !sites.isEmpty && !quiet then
      IO.println s!"inline {f0.name}: {sites.length} sites ({", ".intercalate (sites.map fun s => s!"{s.label}:{s.idx}:{s.callee}")})"
    let w := applyWit f.name witLines (spillWitness p areas f sps)
    if let some (fn, out) := lean then
      if fn == f.name then
        IO.FS.writeFile out (leanFile p.abortFn f code w)
        let stem := if out.endsWith ".lean" then (out.dropEnd 5).toString else out
        IO.FS.writeFile (stem ++ "_k.lean") (leanFileK p.abortFn f code w)
        IO.FS.writeFile (stem ++ "_p.lean") (leanFileP p.abortFn f code w)
        IO.FS.writeFile (stem ++ "_parts.lean") (leanFileParts p.abortFn f code w)
        IO.FS.writeFile (stem ++ "_c.lean") (leanFileC p.abortFn f code w)
        IO.println s!"wrote {out} ({code.length} directives, {(f.blocks.map (·.insts.length)).sum} IR instructions)"
    let rt := isRuntime f.name
    if !rt && allF.isSome then
      secs := secs.push (leanSectionC s!"F{nOk + nBad}" p.abortFn f code w,
        (code.filter fun d => match d with | .instr _ => true | _ => false).length)
    let ni := (code.filter fun d => match d with | .instr _ => true | _ => false).length
    if strictSl && !rt then
      for m in checkFuncStrictE p.abortFn f code w do
        IO.println s!"OVERLIST {f.name}: {m}"
    match checkFuncE p.abortFn f code w with
    | .ok _ =>
      if rt then nRtOk := nRtOk + 1 else do nOk := nOk + 1; nInsn := nInsn + ni
      if !quiet then IO.println s!"ok {f.name} ({ni} instructions)"
    | .error m =>
      if rt then nRtBad := nRtBad + 1 else nBad := nBad + 1
      if !quiet || !rt then IO.println s!"REFUSED {f.name}: {m}"
  if let some af := allF then
    if splitN ≤ 1 then IO.FS.writeFile af (all ++ String.join (secs.toList.map (·.1)))
    else
      -- `splitN` files of about equal instruction counts (largest first, into the lightest file)
      let sorted := secs.toList.mergeSort fun a b => a.2 ≥ b.2
      let mut bins : Array (String × Nat) := Array.replicate splitN ("", 0)
      for (t, n) in sorted do
        let mut j := 0
        for k in [0:splitN] do
          if bins[k]!.2 < bins[j]!.2 then j := k
        bins := bins.set! j (bins[j]!.1 ++ t, bins[j]!.2 + n)
      let stem := if af.endsWith ".lean" then (af.dropEnd 5).toString else af
      for k in [0:splitN] do
        IO.FS.writeFile s!"{stem}_{k}.lean" (all ++ bins[k]!.1)
        IO.println s!"wrote {stem}_{k}.lean ({bins[k]!.2} instructions)"
  if let some df := dumpF then IO.FS.writeFile df dump
  IO.println s!"{input}: user functions {nOk} ok ({nInsn} instructions), {nBad} refused; runtime {nRtOk} ok, {nRtBad} refused"
  return (if nBad == 0 then 0 else 3)

end Scc.Be.Main

def main (args : List String) : IO UInt32 := Scc.Be.Main.main args
