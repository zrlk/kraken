import Scc.Config
import Scc.Frontend
import Scc.Lower.Spec
import Scc.Lower.Spec1
import Scc.Lower.Raw
import Scc.Lower.LvbProgram
import Scc.Lower.Restricted
import Scc.Lower.Device
import Scc.Cert.Gen
import Scc.Cert.Blocks
import Scc.Cert.Place
import Scc.UFront

/-!
# The scc command line

```
scc [--arch x64|arm] [--host linux|raw] [--gc none|lvb] [--start L] [--granule] [-o out.s | -o - | -S] [--report] [--cert c.lean] [--blocks b.lean] [--code c.lean] prog.w
scc [-I dir]... [--emit-w out.w] <the same options> prog.u
scc [--emit-w out.w] <the same options> prog.unit
scc --check-only <the same options> prog.w|prog.u|prog.unit
scc --check c.lean
```

Defaults: `--arch x64 --host linux --gc none`, output `prog.s` (the input
name with `.w` replaced by `.s`).  `--host raw` emits a unit for the raw ABI
(`Scc.Lower.Raw`: no `_start`, the kernel routines through the unit's own routine table,
which the trampolines reach pc-relatively, `Scc.Emit.Kabi`); it is not certified, and
`--cert`, `--blocks` and `--code` refuse it. Its text always goes through the granule pass
(`--host raw` implies `--granule`): the kernel's reader finds the unit's descriptor through the
granule word, so every raw unit has one.
A device start (`Scc.Frontend.EntryArg.board`: `setup`, a device declaration, `main` on
`CA * ThreadId`) needs `--host raw` and `--start L`, `L` one of `Scc.Lower.Runtime.startLayouts`
(listed by `scc --help`; layouts with `pkgs` are window starts), the layout of the start
block the kernel passes (`runtime/efi/stub/start.h`): the unit checks its version, and the
lowering refuses a start type other than the layout's (`Scc.Lower.Raw.startCheck`). `--start`
is refused (status 2) without `--host raw`, on a program that is not a device start, and with
any other value; a device start for `--host raw` without it is refused too (status 2).
A program with `restricted` declarations (`Scc.Lower.Restricted`: no stack check in them, a
compile-time byte check against their stack budgets, the boundary check in their callers) is
not certified: `--cert`, `--cert-fails`, `--blocks`, `--code` and `--granule` refuse it.
So is a program with device accesses (`Scc.Lower.Device`: IR functions with device registers,
whose byte and halfword stores are exact-width): the same options refuse it.
So is a program with `device` declarations, which scc accepts with a warning on standard
error and does not compile (`Scc.Frontend`, "Device declarations").
`--granule` passes the emitted items through the post-emission pipeline
(the granule pass) before the GC tables are appended; `--host raw` implies it; for
now `--blocks` and `--code` refuse it; `--cert` writes a certificate about the
post-pass output (`Cert.Gen.Placement.granule`). Implied by `--host raw`, it is no
certification option there: a raw program with restricted functions or device accesses is
compiled with it.
`-o -` or `-S` writes the assembly listing
to standard output instead, and then nothing else goes there (so
`scc -S prog.w | as -o prog.o` works).  `--report` prints every `Int` `+` site (each
keeps its overflow check: the places where the program can take the abort
outcome) and whether index facts bound it, on standard output, or on standard error when the listing goes
to standard output.  `--cert c.lean` also writes a certificate
(`Scc.Cert.Gen`) for the compilation to `c.lean`: it checks acceptance and
placement, and is not yet a correctness proof; `--check c.lean` checks one
(`lake env lean c.lean` in the Kraken package, with `lake` from `$LAKE`,
default `lake`): exit status 0 when it checks, 1 when it does not.
`--blocks b.lean` also writes the block data of the assembly
(`Scc.Cert.Blocks`: one `block_spec` command per block) to `b.lean` and its
coverage statistics to `b.lean.json`; on AArch64 also the placement data of
the compiled functions (`Scc.Cert.Place`: nodes, frame slots, and the source
variables and term at each node) to `b.place.lean` (`b` without `.lean`).
`--code c.lean` also writes
a self-contained check that every block is code at its place in the parsed
program, with the layout of its static link (its immediate table from the
lowering's placement trace, `Scc.Cert.Place.renderImms`) and that layout's
well-formedness and loader checks (`Scc.Cert.Blocks.code`), and that the
program writes words only, refusing (status 2) a listing with a memory
write outside the certified one-word fragment (`Scc.Cert.WideCheckA64`,
`Scc.Cert.WideCheckX64`) and a source program with a `newBuf` of zero-word
elements (`Scc.Frontend.codeDiags`); on x64 (`Scc.Cert.Blocks.codeX64`, with
GNU `as`'s instruction sizes) also the runtime code its proofs take as
hypotheses.  `--check-only` stops after the frontend: it reports the
program's diagnostics and writes nothing.  `--help`
prints the usage.

**A `.u` input** (`Scc.UFront`) is a surface program: `scc` elaborates it
with sce's elaborator (`SceFront.elaborate`; an `import` is looked up next to
the importing file, then in the `-I` directories in order) and compiles the
elaborated core program.  From the frontend on, the pipeline is the `.w`
one, run on the core text sce writes for the program (`--emit-w out.w`
writes it too, before scc's frontend runs; a certificate embeds it as its
`source`), after a check that scc's frontend reads that text as the
elaborated program.  The elaborator's diagnostics are sce's; scc's own are
placed at the name of the block they concern in its `.u` file (the core text
has the exact positions).  `-I` needs a `.u` input; `--emit-w` needs a `.u`
or `.unit` input.
`--check-only` on a `.u` lets an import have an interface (`X.i`) and no
implementation, as sce's does; the elaborator checks the program against the
interface, and `scc` stops there (exit 0, nothing written).

**A `.unit` input** is a unit file (`UFront.elaborateUnit`, with sce's
`SceFront.elaborateUnit`): it names its interface and module files, so `-I`
is refused with it.  From the frontend on it is compiled as a `.u` is (the
same agreement check; a certificate embeds the core text).  Its blocks get
core names (`_4Ring_push` for `Ring.push`); scc's own diagnostics and
`--report` lines show the source names.  A unit that defines the output extern
`print`, its loop `printL` or the setup block `rodata` is refused (scc
recognises them by their bare names).  `--check-only` on a unit with no root
stops after the elaboration (exit 0, nothing written).
The core text's first line records the input path as it was given
(`-- sce: from <path>`), so the core text, and with it a certificate's
`source` and its SHA-256, depend on the path `scc` was given (`scc a.u` and
`scc ./a.u` give different ones).

Exit status: 0 success; 1 an error in the source program (parse, type,
fragment, or a limit of the lowering), reported on standard error as
`file:line:col: error: message` where the position is known (an internal
error of the `.u` path, `scc: internal error: …`, also exits 1); 2 a usage
error or an option that is not implemented.

**Executables.**  Kraken's x64 and AArch64 syntaxes share names, so no
module may import both emitters.  The compiler is therefore one executable
per architecture, `scc-x64` (`Scc/MainX64.lean`) and `scc-arm`
(`Scc/MainArm.lean`), each `run` with its own emitter, and `scc` (`Scc.lean`)
is a driver that imports neither: it reads `--arch` the way `parseArgs` does
and runs the sibling executable of that architecture with the same arguments,
standard streams and exit status (an argument list `parseArgs` refuses goes
to `scc-x64`, which reports the error).
-/

namespace Scc.Cli

/-- Parsed options. -/
structure Opts where
  cfg : Config := {}
  out : Option String := none
  report : Bool := false
  input : Option String := none
  cert : Option String := none
  blocks : Option String := none
  code : Option String := none
  check : Option String := none
  certFails : Option Nat := none
  /-- `--granule`: the text goes through the post-emission pipeline (the
  granule pass) before the GC tables (`Scc.Lower.A64.Emitted.listing`,
  `Scc.Lower.X64.Emitted.listing`). `--host raw` implies it (`run`). -/
  granule : Bool := false
  /-- `-I dir` (a `.u` input): the directories searched for imports, in order. -/
  incl : List String := []
  /-- `--emit-w out.w` (a `.u` input): also write the elaborated program's core text. -/
  emitW : Option String := none
  /-- `--check-only`: stop after the frontend. -/
  checkOnly : Bool := false
  /-- `--start L`: a device start's start block layout (one of `Scc.Lower.Runtime.startLayouts`),
  passed to the lowering (`Scc.Lower.lowerCheckedLvb`), which checks the start type against it. -/
  start : Option String := none
  /-- `--gc lvb`: the loaded-value barrier (`Scc.Lower.Lvb`); `cfg.gc` stays `none`. -/
  gcLvb : Bool := false
  /-- `--lvb-force` (test only): every bad mask all ones. -/
  lvbForce : Bool := false

/-- The names of the start block layouts (`Scc.Lower.Runtime.startLayouts`), joined by `sep`. -/
def startNames (sep : String) : String :=
  sep.intercalate (Lower.Runtime.startLayouts.map (·.name))

def usage : String :=
  s!"usage: scc [--arch x64|arm] [--host linux|raw] [--gc none|lvb] [--start {startNames "|"}] [--granule] [-o out.s | -o - | -S] [--report] [--cert c.lean] [--blocks b.lean] [--code c.lean] prog.w\n       scc --check c.lean"

/-- `--help`'s lines for `--start`, from the layout table. -/
def startHelp : String :=
  let ls := Lower.Runtime.startLayouts.map fun L =>
    s!"                       {L.name} (version {L.version}, {L.words} words)\n"
  "  --start L          (--host raw, a device start: required there) the start block's layout\n" ++
  "                     of runtime/efi/stub/start.h, one of:\n" ++ String.join ls ++
  "                     the start type must be the layout's (--check-only does not compare\n" ++
  "                     the start type with the layout; a full compile does)\n"

def help : String := usage ++ "
       scc [-I dir]... [--emit-w out.w] <the same options> prog.u
       scc [--emit-w out.w] <the same options> prog.unit
       scc --check-only <the same options> prog.w|prog.u|prog.unit

  --arch x64|arm     target architecture (default x64; arm is AArch64 with FEAT_LSE2)
  --host linux|raw   target host (default linux; raw: a unit for the raw ABI, uncertified,
                     always through the granule pass: raw implies --granule)
" ++ startHelp ++ "  --gc none          memory manager (default none: a bump allocator that never frees)
  --gc lvb           as none, with the loaded-value barrier after every reference load
                     (uncertified, temporary form; --host raw and the certification
                     options refuse it for now)
  --lvb-force        (with --gc lvb, for tests) every non-null reference load takes the
                     barrier's slow path
  --granule          pass the text through the granule pass (descriptor words at the end of
                     every 64 KiB granule); implied by --host raw; --blocks and --code
                     refuse it for now
  -o out.s           write the assembly to out.s (default: prog.s next to prog.w)
  -o -, -S           write the assembly listing to standard output
  --report           list the Int `+` sites (all checked) and which are boundable
  --cert c.lean      also write a certificate to c.lean: checks acceptance and placement;
                     not yet a correctness proof
  --cert-fails N     write the certificate as the failure of placeOK's component AN instead
                     (it checks only when AN fails; see Scc/Test/placediag.sh)
  --blocks b.lean    also write the block data of the assembly (block_spec lines) to b.lean,
                     and its coverage statistics to b.lean.json (arm: placement data to b.place.lean)
  --code c.lean      also write a check that every block is code at its place, and the static link's layout, to c.lean
  --check c.lean     check a certificate (exit 0 when it checks, 1 when it does not)
  --check-only       stop after the frontend: report the program's diagnostics, write nothing
  -I dir             (.u input) also look for imports in dir (repeatable, in order)
  --emit-w out.w     (.u or .unit input) also write the elaborated program as sce writes it
  --help             print this message

exit status: 0 success, 1 error in the program, 2 usage error or not implemented"

/-- A usage-level failure: message and exit status 2. -/
abbrev CliM := ExceptT String IO

def parseArgs : List String → Opts → Except String Opts
  | [], o => pure o
  | "--arch" :: v :: rest, o =>
      match Arch.ofString? v with
      | some a => parseArgs rest { o with cfg := { o.cfg with arch := a } }
      | none => throw s!"scc: --arch {v}: unknown architecture (available: x64, arm)"
  | "--host" :: v :: rest, o =>
      match Host.ofString? v with
      | some h => parseArgs rest { o with cfg := { o.cfg with host := h } }
      | none => throw s!"scc: --host {v}: unknown host (available: linux, raw)"
  | "--gc" :: "lvb" :: rest, o => parseArgs rest { o with gcLvb := true }
  | "--gc" :: v :: rest, o =>
      match Gc.ofString? v with
      | some g => parseArgs rest { o with cfg := { o.cfg with gc := g }, gcLvb := false }
      | none => throw s!"scc: --gc {v}: unknown collector (available: none, lvb)"
  | "--start" :: v :: rest, o =>
      if (Lower.Runtime.startLayout? v).isSome then parseArgs rest { o with start := some v }
      else throw s!"scc: --start {v}: unknown start layout (available: {startNames ", "})"
  | "--granule" :: rest, o => parseArgs rest { o with granule := true }
  | "--lvb-force" :: rest, o => parseArgs rest { o with lvbForce := true }
  | "-I" :: v :: rest, o => parseArgs rest { o with incl := o.incl ++ [v] }
  | "--emit-w" :: v :: rest, o => parseArgs rest { o with emitW := some v }
  | "--check-only" :: rest, o => parseArgs rest { o with checkOnly := true }
  | "-o" :: v :: rest, o => parseArgs rest { o with out := some v }
  | "--report" :: rest, o => parseArgs rest { o with report := true }
  | "--cert" :: v :: rest, o => parseArgs rest { o with cert := some v }
  | "--check" :: v :: rest, o => parseArgs rest { o with check := some v }
  | "--cert-fails" :: v :: rest, o =>
      match v.toNat? with
      | some n => parseArgs rest { o with certFails := some n }
      | none => throw s!"scc: --cert-fails {v}: not a component number"
  | "--blocks" :: v :: rest, o => parseArgs rest { o with blocks := some v }
  | "--code" :: v :: rest, o => parseArgs rest { o with code := some v }
  | "-S" :: rest, o => parseArgs rest { o with out := some "-" }
  | [opt], o =>
      if opt ∈ ["--arch", "--host", "--gc", "--start", "-o", "--cert", "--check", "--blocks", "--code", "--cert-fails", "-I", "--emit-w"] then throw s!"scc: {opt}: missing value\n{usage}"
      else if opt.startsWith "-" then throw s!"scc: {opt}: unknown option\n{usage}"
      else if o.input.isSome then throw s!"scc: more than one input file\n{usage}"
      else pure { o with input := some opt }
  | f :: rest, o =>
      if f.startsWith "-" then throw s!"scc: {f}: unknown option\n{usage}"
      else if o.input.isSome then throw s!"scc: more than one input file\n{usage}"
      else parseArgs rest { o with input := some f }

/-- The default output name: `prog.w` (or `prog.u`, `prog.unit`) → `prog.s`. -/
def defaultOut (input : String) : String :=
  if input.endsWith ".w" || input.endsWith ".u" then String.ofList (input.toList.take (input.length - 2)) ++ ".s"
  else if input.endsWith ".unit" then String.ofList (input.toList.take (input.length - 5)) ++ ".s"
  else input ++ ".s"

/-- The Kraken package root of this executable (`<root>/.lake/build/bin/scc-…`),
or the working directory. -/
def packageRoot : IO System.FilePath := do
  let exe ← IO.appPath
  match exe.parent >>= (·.parent) >>= (·.parent) >>= (·.parent) with
  | some root => if ← (root / "lakefile.toml").pathExists then return root else return "."
  | none => return "."

/-- `scc --check c.lean`: elaborate the certificate with `lake env lean` in the
Kraken package (`lake` from `$LAKE`, default `lake`).  Exit status 0 when it
checks, 1 when it does not, 2 when it cannot be run. -/
def checkCert (file : String) : IO UInt32 := do
  let abs ← match ← (IO.FS.realPath file).toBaseIO with
    | .ok p => pure p
    | .error e => IO.eprintln s!"scc: cannot read {file}: {e}"; return 2
  let root ← packageRoot
  let lake := (← IO.getEnv "LAKE").getD "lake"
  let cfg : IO.Process.SpawnArgs := {
    cmd := lake
    args := #["-d", root.toString, "env", "lean", abs.toString]
    stdin := .inherit
    stdout := .inherit
    stderr := .inherit }
  match ← (IO.Process.spawn cfg).toBaseIO with
  | .ok child =>
    let rc ← child.wait
    if rc == 0 then
      IO.println s!"{file}: certificate checks"
      return 0
    IO.eprintln s!"scc: {file}: the certificate does not check"
    return 1
  | .error e =>
    IO.eprintln s!"scc: cannot run {lake}: {e} (set LAKE to the lake command)"
    return 2

/-- Whether the lowered IR takes the thread-id shape (`scc_rt_main` calls
`wc_main(tcb)`) or spawns (a `clone`): a certificate then states `placeOK2`
(`Cert.Gen.Placement.spawn`). The same tests as `Scc.Cert.Spawn.X64.tidOf`
and `spawnsOf` (and their AArch64 twins), on the IR here, so that the driver
imports no ISA; untrusted (a wrong value gives a file that does not check). -/
def spawnShape (ir : IR.Program) : Bool :=
  ir.funcs.any fun f => f.blocks.any fun b => b.insts.any fun
    | .call _ g args => f.name == "scc_rt_main" && g == "wc_main" && args == [.reg "tcb"]
    | .clone .. => true
    | _ => false

/-- The compiler for architecture `arch`, with its emission `emit` (the
ISA's half of `lowerAll`: `Scc.Lower.A64.emitAll`, `Scc.Lower.X64.emitAll`,
with the text and the other outputs, `Scc.Lower.Listing`; its first argument
is `--granule`).  The program is
lowered by `Scc.Lower.lowerChecked` (`Scc.Lower.lowerIRHost`, which is `Scc.Lower.lowerIR` for `--host linux`; a device start is `Scc.Lower.lowerBoard`, `--host raw` only, with `--start`),
then emitted by `emit`, so that what `scc`
writes is the output of the ISA's `lowerAll` (`Scc/Lower/SpecA64.lean`,
`Scc/Lower/SpecX64.lean`).  Without
`--arch` it compiles for `arch`; with another `--arch` it refuses (status
2). `sizer`, if any, gives a certificate, the block data and the code check the instruction sizes of the text
(`Scc.Cert.Sizes.sizesOf`, on x64), from temporary files at the prefix it is
given. The listing's placement data, if any, gives the frames and labels of
`--blocks`' placement file (`Scc.Cert.Place.FnPlace`, on AArch64). `wide`, if any, is `--code`'s
one-word fragment check of the listing (`Scc.Cert.Blocks.code`). -/
def run (arch : Arch) (emit : Bool → Lower.Lowered → Except String Lower.Listing) (args : List String)
    (sizer : Option (String → String → IO (Except String (List Nat × List (String × Nat)))) := none)
    (wide : Option (String → Except String Unit) := none) :
    IO UInt32 := do
  let err (s : String) : IO Unit := IO.eprintln s
  if args.contains "--help" then IO.println help; return 0
  match parseArgs args { cfg := { arch } } with
  | .error m => err m; return 2
  | .ok o =>
    if o.cfg.arch != arch then
      err s!"scc: --arch {o.cfg.arch.name}: this executable emits {arch.name} only (use scc)"
      return 2
    if let some f := o.check then return ← checkCert f
    -- `--gc lvb` (`Scc.Lower.Lvb`): uncertified, Linux only for now
    if o.lvbForce && !o.gcLvb then
      err "scc: --lvb-force needs --gc lvb"
      return 2
    if o.gcLvb && (o.cfg.host == .raw || o.cert.isSome || o.certFails.isSome || o.blocks.isSome || o.code.isSome || o.granule) then
      err "scc: --gc lvb: --host raw, --cert, --cert-fails, --blocks, --code and --granule are not available yet"
      return 2
    let lvb : Lower.Lvb.Mode := if !o.gcLvb then .off else if o.lvbForce then .force else .on
    if o.cfg.host == .raw && (o.cert.isSome || o.blocks.isSome || o.code.isSome) then
      err "scc: --host raw: --cert, --blocks and --code are not available (a raw unit is not certified)"
      return 2
    if o.start.isSome && o.cfg.host != .raw then
      err "scc: --start: needs --host raw (a device start's start block is the kernel's)"
      return 2
    if o.granule && (o.blocks.isSome || o.code.isSome) then
      err "scc: --granule: --blocks and --code are not available yet"
      return 2
    -- `--host raw` implies `--granule`: every raw unit goes through the granule pass
    let granule := o.granule || o.cfg.host == .raw
    let toStdout := o.out == some "-"
    let info (s : String) : IO Unit := if toStdout then IO.eprintln s else IO.println s
    let some input := o.input | err s!"scc: no input file\n{usage}"; return 2
    let isU := input.endsWith ".u"
    let isUnit := input.endsWith ".unit"
    if isUnit && !o.incl.isEmpty then
      err s!"scc: -I: a unit file names its files\n{usage}"
      return 2
    if !isU && !isUnit && !o.incl.isEmpty then
      err s!"scc: -I needs a .u input\n{usage}"
      return 2
    if !isU && !isUnit && o.emitW.isSome then
      err s!"scc: --emit-w needs a .u or .unit input\n{usage}"
      return 2
    let src ← match ← (IO.FS.readFile input).toBaseIO with
      | .ok s => pure s
      | .error e => err s!"scc: cannot read {input}: {e}"; return 2
    -- the frontend: on a `.u`, sce's elaborator (`Scc.UFront`), then scc's parser and frontend
    -- on the core text, here: the program compiled is scc's parse of exactly the text that
    -- `--emit-w` writes and a certificate embeds. From here on `src` is the text the frontend
    -- read, and `place` reports what the frontend found at positions of the input (a `.w`'s:
    -- scc's renderers; a `.u`'s: `UFront.Placer.ofU`)
    let (src, c, place) ← if isU || isUnit then do
        let fail : UFront.Err → IO Unit
          | .user ms => ms.forM err
          | .internal m => err s!"scc: internal error: {m}"
        let r ← if isUnit then UFront.elaborateUnitIO input o.checkOnly
          else UFront.elaborateUIO input o.incl o.checkOnly
        -- the core text, the elaborated program, and whether it is a binding start's root
        let (text, q, front, names, bindRoot) ← match r with
          | .error e => fail e; return 1
          | .ok (.checkedOnly ws) => do
            -- `--check-only` on a program that is not whole: stop after the elaboration. Without
            -- `--check-only` the elaborator must give a whole program or an error: an untrusted
            -- outcome alone never makes scc exit 0 with nothing written
            if !o.checkOnly then
              err "scc: internal error: the elaborator stopped short of a whole program without --check-only"
              return 1
            for w in ws do err w
            return 0
          | .ok (.whole e) => do
            for w in e.warnings do err w
            pure (e.text, e.checked.prog, e.front, e.names, false)
          -- a binding start's root (`UFront.Outcome.bindRoot`): its program calls routines of the
          -- binding start that only an interface declares, so its core text has no body for them;
          -- `Frontend.ofProg` checks it with them (`bindProgL`) as a whole program. That check and
          -- the guard below carry it, not the elaborator's judgement of the interface
          | .ok (.bindRoot e) => do
            for w in e.warnings do err w
            pure (e.text, e.prog, e.front, e.names, true)
        if let some wf := o.emitW then
          match ← (IO.FS.writeFile wf text).toBaseIO with
          | .ok () => pure ()
          | .error ex => err s!"scc: cannot write {wf}: {ex}"; return 2
        let p ← match Frontend.parse text with
          | .ok p => pure p
          | .error d =>
            fail (.internal s!"scc's parser refuses the elaborated program's core text: {d.render "(core text)"}")
            return 1
        -- the parse is the elaborated program (else an internal error)
        if let .error x := UFront.agreesProg q p then
          fail x
          return 1
        let place := UFront.Placer.ofU front input text names
        match Frontend.ofProg text p with
        | .ok c => do
          -- an interface root is compiled only as a binding start (checked with its routines)
          if bindRoot && c.entry.lines.isNone then
            err "scc: internal error: an interface root that is not a binding start"
            return 1
          pure (text, c, place)
        | .error ds => do
            for d in ds do err (place.err d)
            return 1
      else
        match Frontend.run src with
        | .ok c => pure (src, c,
            ({ err := Frontend.Diag.render input, warn := Frontend.Diag.renderWarning input,
               add := Frontend.AddSite.render input } : UFront.Placer))
        | .error ds => do
            for d in ds do err (d.render input)
            return 1
    if o.report then
      let nb := (c.adds.filter (·.boundable)).length
      info s!"{input}: {c.adds.length} checked `+` site(s), {nb} boundable by index facts"
      for s in c.adds do info (place.add s)
    -- `--start`: exactly for a device start, which needs it under `--host raw`
    if o.start.isSome && c.entry.arg != .board then
      err "scc: --start: the program is not a device start (setup, a device declaration, main on CA * ThreadId)"
      return 2
    if o.start.isNone && c.entry.arg == .board && o.cfg.host == .raw then
      err s!"scc: a device start needs --start {startNames "|"}: the layout of the kernel's start block (runtime/efi/stub/start.h)"
      return 2
    if o.checkOnly then
      for w in c.warnings do err (place.warn w)
      return 0
    -- the options that need a certified program (restricted functions and device accesses refuse
    -- them); `--granule` is none under `--host raw`, which implies it and is not certified
    let certOpts := o.cert.isSome || o.certFails.isSome || o.blocks.isSome || o.code.isSome ||
      (o.granule && o.cfg.host != .raw)
    if Lower.Restricted.has c.prog && certOpts then
      err "scc: a program with a restricted function is not certified yet (--cert, --cert-fails, --blocks, --code and --granule are not available)"
      return 2
    -- device declarations: not compiled (`Frontend.run` leaves them out of `c.prog`), and such a
    -- program is not certified yet
    if !c.devices.isEmpty && certOpts then
      err "scc: a program with a device declaration is not certified yet (--cert, --cert-fails, --blocks, --code and --granule are not available)"
      return 2
    for w in c.warnings do err (place.warn w)
    let low ← match Lower.lowerCheckedLvb lvb o.cfg c o.start with
      | .ok l => pure l
      | .error m => err s!"{input}: error: {m}"; return 1
    -- restricted functions: unchecked, within their byte budgets (`Lower.Restricted.apply`;
    -- the identity without restricted declarations)
    let low ← match Lower.Restricted.apply o.cfg.arch low with
      | .ok (l, _) => pure l
      | .error m => err s!"{input}: error: {m}"; return 1
    -- device accesses (`Lower.Device.has`: a function with device registers) are not certified
    if Lower.Device.has low.ir && certOpts then
      err "scc: a program with device accesses is not certified yet (--cert, --cert-fails, --blocks, --code and --granule are not available)"
      return 2
    let lst ← match emit granule low with
      | .ok l => pure l
      | .error m => err s!"scc: --arch {o.cfg.arch.name}: {m}"; return 2
    let asm := lst.text
    -- the size table (x64), for a certificate or block data
    let sizes ← match sizer, (o.cert <|> o.blocks <|> o.code) with
      | some f, some pre => match ← f (pre ++ ".scc_sizes") asm with
        | .ok s => pure (some s)
        | .error m => err s!"scc: cannot size the instructions: {m}"; return 2
      | _, _ => pure none
    if let some cf := o.cert then
      let name := (System.FilePath.mk input).fileName.getD input
      -- the label offsets in the text's order, as the code check has them
      -- (`Cert.Blocks.textOrder`): the placement check reads them in that order
      let sizesT := sizes.map fun (s, offs) => (s, Cert.Blocks.textOrder asm offs)
      -- acceptance, and the stack need's configuration as the code check has it
      let pl : Cert.Gen.Placement :=
        { accepted := Lower.Accepted0 c.prog, accepted1 := Lower.Accepted1 c.prog && c.prog.length == 1, hasNeed := lst.need.isSome,
          entries := Lower.threadEntries low.ir,
          budget := o.cfg.layout.stackBytes - IR.Tcb.headroom,
          fails := o.certFails, funcs := low.ir.funcs.length, parts := lst.parts,
          checked := low.ir.funcs.map (·.checkStack), spawn := spawnShape low.ir,
          granule, elabFrom := if isU || isUnit then some name else none }
      match ← (IO.FS.writeFile cf (Cert.Gen.render o.cfg name src asm sizesT c.prog pl)).toBaseIO with
      | .ok () => pure ()
      | .error e => err s!"scc: cannot write {cf}: {e}"; return 2
    if let some bf := o.blocks then
      let (lines, stats) ← match Cert.Blocks.run o.cfg.arch asm (sizes.map (·.1)) with
        | .ok r => pure r
        | .error m => err s!"scc: --blocks: {m}"; return 2
      let mut outs := [(bf, lines), (bf ++ ".json", stats)]
      if let some pl := lst.places then
        let name := (System.FilePath.mk input).fileName.getD input
        let t ← match do Cert.Place.render name (← pl) low.marks with
          | .ok t => pure t
          | .error m => err s!"scc: --blocks: placement data: {m}"; return 2
        outs := outs ++ [((if bf.endsWith ".lean" then String.ofList (bf.toList.take (bf.length - 5)) else bf) ++ ".place.lean", t)]
      for (f, t) in outs do
        match ← (IO.FS.writeFile f t).toBaseIO with
        | .ok () => pure ()
        | .error e => err s!"scc: cannot write {f}: {e}"; return 2
    if let some cf := o.code then
      let ds := Frontend.codeDiags src c.prog
      if !ds.isEmpty then
        for d in ds do err ("scc: --code: " ++ place.err d)
        return 2
      let (_, pfx) := Cert.Blocks.codeName input
      let imms ← match Cert.Place.renderImms pfx low.marks with
        | .ok t => pure t
        | .error m => err s!"scc: --code: immediate table: {m}"; return 2
      let frames := low.budget.render pfx
      -- the stack need table (none for a program with non-tail recursion)
      let need := lst.need.map fun rows =>
        Lower.renderNeed o.cfg.arch rows (Lower.threadEntries low.ir)
          (o.cfg.layout.stackBytes - IR.Tcb.headroom) pfx
      let t ← match Cert.Blocks.code o.cfg.arch input asm wide sizes (some imms) (some frames) need with
        | .ok t => pure t
        | .error m => err s!"scc: --code: {m}"; return 2
      match ← (IO.FS.writeFile cf t).toBaseIO with
      | .ok () => pure ()
      | .error e => err s!"scc: cannot write {cf}: {e}"; return 2
    if toStdout then
      IO.print asm
      return 0
    let out := o.out.getD (defaultOut input)
    match ← (IO.FS.writeFile out asm).toBaseIO with
    | .ok () => return 0
    | .error e => err s!"scc: cannot write {out}: {e}"; return 2

/-- The executable of an architecture. -/
def exeOf : Arch → String
  | .x64 => "scc-x64"
  | .arm => "scc-arm"

/-- The `scc` driver: run the executable of the architecture that `--arch`
selects (default x64), next to this one, with the same arguments and
standard streams, and return its exit status. -/
def dispatch (args : List String) : IO UInt32 := do
  let arch := match parseArgs args {} with
    | .ok o => o.cfg.arch
    | .error _ => .x64
  let dir := (← IO.appPath).parent.getD "."
  let exe := dir / exeOf arch
  let cfg : IO.Process.SpawnArgs := {
    cmd := exe.toString
    args := args.toArray
    stdin := .inherit
    stdout := .inherit
    stderr := .inherit }
  match ← (IO.Process.spawn cfg).toBaseIO with
  | .ok child => child.wait
  | .error e =>
    IO.eprintln s!"scc: cannot run {exe}: {e} (`lake build scc scc_x64 scc_arm` builds it)"
    return 2

end Scc.Cli
