import Scc.Lower.Spec

/-!
# The `--host raw` lowering

`--host raw` (the raw ABI) emits a unit that a kernel loads and enters
with a thread control block installed, instead of a Linux executable. The compiled part is the
same as on Linux: the user functions, `scc_rt_main` (the unit's entry), the thread entries
`scc_rt_thr_<f>` and the morestack trampoline. The kernel provides everything that wraps a
system call or owns a shared resource: the allocators, `print`, `park` / `unpark`, the abort
routine, the stack pool and `grow`, the thread start, and thread and process exit. There is no
`_start`, no `rt_sigaction` and no `arch_prctl`, and no system call instruction anywhere.

The routines are reached through the unit's own routine table (`Scc.Emit.Kabi`): one local
trampoline per routine jumps through its slot's word (`slots`) pc-relatively (the emitters'
trampolines, `Scc.Emit.X64.emitKabi` and `Scc.Emit.A64.kabiItems`, rewritten by
`Scc.Lower.X64.KabiUnit` and `Scc.Lower.A64.KabiUnit`). Compiled code keeps calling the
routine's symbol, exactly as on Linux.

`rawIR` builds the raw program from the Linux lowering (`lowerWithMarks`, unchanged):

* it drops the runtime functions the kernel provides (`provided`), and the runtime's data;
* in the functions it keeps, the two exits become routine calls: `exit_group(c)` in
  `scc_rt_main` becomes `scc_rt_exit_process(c)`, and `exit(0)` in a thread entry becomes
  `scc_rt_exit_thread()`; any other system call is refused;
* a spawn's `clone` becomes a call of `scc_rt_spawn` (`spawnCall`). Its arguments are
  `Inst.clone`'s operands in the order of the routine's C prototype:
  - the child's TCB (`tls`);
  - the top of its stack (`stack`);
  - the entry (the address of `scc_rt_thr_<f>`);
  - the entry's first argument (`arg`);
  - then the entry's other argument words, the operands Linux moves into the `spawnReg`
    registers right before the `clone`, in their order.
  The result is the routine's: negative when the thread could not be created, which takes the
  same `threads` abort branch as a failed `clone` on Linux.
  The full fence the Linux lowering puts right before the `clone` stays: the caller executes
  it before the argument moves and the call, and only those moves lie between the fence and
  the call (the entry's address is taken before the fence). The routine reads its arguments in the caller's thread, and the child starts from
  the caller's view at the fence; the caller does not rely on the routine for a barrier.
* the entry symbol is `scc_rt_main` (`Program.start`), with `Program.host = .raw`.

The stack budget is recomputed on the raw program (`rawBudget`, the formula of `stackBudget`):
a spawning function's frame differs from the Linux one.

Untrusted: nothing certifies a raw unit yet.
-/

open CoreLang CoreTerm
open Scc.IR

namespace Scc.Lower

namespace Names

/-- `--host raw`: the kernel's thread exit (`exited := 1` is stored before the call). -/
def exitThread : Sym := "scc_rt_exit_thread"
/-- `--host raw`: the kernel's process exit, with `main`'s status. -/
def exitProcess : Sym := "scc_rt_exit_process"
/-- `--host raw`: the kernel's thread start, the raw twin of Linux's `clone`. -/
def spawn : Sym := Tcb.spawnSym

end Names

namespace Raw

/-- **The kernel routine table's slots** (C name `enum scc_kabi_slot`): the
routine at slot `n` is called through the unit routine table's word for slot `n`
(`Scc.Emit.Kabi.slotSym`). The order never changes. The list is `Tcb.kabiSlots` (which the
emitters read); `slots_names` checks its symbols against the runtime's names. -/
def slots : List (Sym × Nat) := Tcb.kabiSlots

/-- The slots' symbols are the runtime's routine names. -/
theorem slots_names : slots =
    [(Names.alloc, 0), (Names.allocTcb, 1), (Names.print, 2), (Names.park, 3),
     (Names.unpark, 4), (Names.abort, 5), (Names.exitThread, 6), (Names.exitProcess, 7),
     (Names.stackTake, 8), (Names.stackRelease, 9), (Names.grow, 10),
     (Names.threadReserve, 11), (Names.threadInit, 12), (Names.spawn, 13)] := rfl

/-- **The device slots** (`Tcb.kabiSlotsDev`), after `slots`: every x86-64 unit has them
(`Tcb.kabiSlotsX64`, `Scc.Lower.X64.KabiUnit`); AArch64 units do not. -/
def slotsDev : List (Sym × Nat) := Tcb.kabiSlotsDev

/-- The device-memory slots' symbols are the runtime's routine names. -/
theorem slotsDev_names : slotsDev =
    [(Names.devmemCreate, 14), (Names.devmemMap, 15), (Names.devmemUnmap, 16),
     (Names.rebind, 17), (Names.lnTry, 18), (Names.lnNew, 19), (Names.lend, 20),
     (Names.lendTry, 21), (Names.takeBack, 22), (Names.devMapO, 23)] := rfl

/-- The creation routine's symbol is `IR.Tcb.devmemCreateSym`. -/
theorem devmemCreate_name : Names.devmemCreate = Tcb.devmemCreateSym := rfl

/-- The spawn routine's symbol is `IR.Tcb.spawnSym`. -/
theorem spawn_name : Names.spawn = "scc_rt_spawn" := rfl

/-- The number of slots (`KABI_N`). -/
def slotCount : Nat := slots.length

/-- The runtime functions of the Linux lowering that a raw unit does not contain: the kernel
provides them (the routines of `slots`), or they have no raw counterpart (the start routine,
the per-kind abort routines, which write the message and exit the process). -/
def provided : List Sym :=
  Names.start :: slots.map (·.1) ++ Runtime.abortKinds.map Names.abortKind

/-- The register a raw spawn holds its entry's address in (`%` keeps it apart from the
lowering's registers, as `IR.spawnReg`). -/
def entryReg : Reg := "%spawnentry"

/-- **A spawn on raw** (see the module docstring): the `clone` `d := clone(stack, tls, entry,
arg)` with the argument words `ws` (the operands moved into the `spawnReg` registers before it),
and its fence, as the address of `entry`, the full fence and a call of `scc_rt_spawn`: only the
call's argument moves come between the fence and the call. -/
def spawnCall (d : Reg) (stack tls : Operand) (entry : Sym) (arg : Operand) (ws : List Operand) :
    List Inst :=
  [.la entryReg entry, .fence .full, .call [d] Names.spawn ([tls, stack, .reg entryReg, arg] ++ ws)]

/-- The index `k` of a `spawnReg k` register. -/
def spawnIdx? (r : Reg) : Option Nat :=
  (List.range maxSpawnArgs).find? fun k => k ≠ 0 && spawnReg k == r

/-- **A block's instructions on raw**: the exits as routine calls, a `clone` as a spawn call
(`spawnCall`, its argument words the `spawnReg` moves since the last `clone` of the block, which
are dropped), any other system call refused. The full fence right before a `clone` (the Linux
lowering's) is required and kept: `spawnCall` puts it after the entry's address, before the
call's argument moves.
`f` names the function in errors. -/
def rawInsts (f : Sym) (is : List Inst) : Except String (List Inst) := do
  let mut out : Array Inst := #[]
  let mut ws : List (Nat × Operand) := []
  for i in is do
    match i with
    | .mov r v =>
      match spawnIdx? r with
      | some k => ws := ws.filter (·.1 != k) ++ [(k, v)]
      | none => out := out.push i
    | .syscall _ .exitGroup [c] none => out := out.push (.call [] Names.exitProcess [c])
    | .syscall _ .exit [_] none => out := out.push (.call [] Names.exitThread [])
    | .syscall _ nr _ _ => throw s!"--host raw: {f}: system call {repr nr} has no raw routine"
    | .clone d stack tls entry arg =>
      let ks := ws.map (·.1)
      if ks != (List.range ks.length).map (· + 1) then
        throw s!"--host raw: {f}: the argument words of the spawn of {entry} are not all in its block"
      if out.back? != some (.fence .full) then
        throw s!"--host raw: {f}: the spawn of {entry} without its fence"
      out := out.pop
      out := out ++ (spawnCall d stack tls entry arg (ws.map (·.2))).toArray
      ws := []
    | _ => out := out.push i
  if !ws.isEmpty then throw s!"--host raw: {f}: a spawn argument word without its spawn"
  pure out.toList

/-- A function on raw (`rawInsts` per block). -/
def rawFunc (f : Func) : Except String Func := do
  let blocks ← f.blocks.mapM fun b => do pure { b with insts := ← rawInsts f.name b.insts }
  pure { f with blocks }

/-- Whether a function of the Linux lowering stays in a raw unit: `scc_rt_main`, a thread
entry, or a compiled code block (`Names.user`). -/
def kept (f : Func) : Bool :=
  f.name == Names.mainThread || f.name.startsWith "scc_rt_thr_" || f.name.startsWith "wc_"

/-- **The raw program of a Linux lowering** (see the module docstring). Refuses a function it
neither drops nor keeps, and a system call it cannot replace. -/
def rawIR (p : Program) : Except String Program := do
  if p.host != .linux then throw "--host raw: the program is not a Linux lowering"
  let fs := p.funcs.filter fun f => !provided.contains f.name
  if let some f := fs.find? (!kept ·) then
    throw s!"--host raw: unexpected runtime function {f.name}"
  let funcs ← fs.mapM rawFunc
  pure { p with funcs, data := [], start := Names.mainThread, host := .raw }

/-- **The stack depth limit of a raw program** (`stackBudget`'s formula on the raw program's
frames): `F` with `F · Fr + T + Fr + growExtra + headroom + growSlack ≤ cap`. -/
def rawBudget (cfg : Config) (c : Frontend.Checked) (p : Program) : Except String StackBudget := do
  let areas := StackMap.argAreas p (argRegCount cfg.arch)
  let user := c.prog.filterMap fun d =>
    if c.externs.any (·.1 == d.name) then none else some (Names.user d.name)
  let sz (f : Func) := frameBytes cfg.arch areas f
  let fr := p.funcs.foldl (fun m f => if user.contains f.name then max m (sz f) else m) 0
  let t := p.funcs.foldl (fun m f =>
    if f.checkStack && !user.contains f.name then max m (sz f) else m) 0
  let reserve := t + fr + growExtra
  let slack := Tcb.headroom + Runtime.growSlack
  let cap := cfg.layout.stackCapBytes
  if fr == 0 then throw "no code block to bound the stack depth of"
  if cap < reserve + slack + fr then
    throw s!"the stack cap of {cap} bytes holds no frame of {fr} bytes besides {reserve + slack} reserved bytes"
  pure { frames := (cap - reserve - slack) / fr, frameBytes := fr, reserve, slack, cap }

end Raw

/-- **The lowering of a checked program for `--host raw`** (`Raw.rawIR` of `lowerIR`'s
program, with the budget of the raw program). With `cfg.host = .linux` it is `lowerIR`. -/
def lowerIRHost (cfg : Config) (p : Prog) : Except String Lowered := do
  let l ← lowerIR cfg p
  match cfg.host with
  | .linux => pure l
  | .raw =>
    let ir ← Raw.rawIR l.ir
    let budget ← Raw.rawBudget cfg l.checked ir
    pure { l with ir, budget }

namespace Raw

/-! ## A device start (`Frontend.EntryArg.board`)

WeakCore's device start (`TermStartD.boardTerm`) calls `setup(a)` on the start argument, spawns
the device declaration on `da`, and calls `main(ca, d)` with `d` the device thread's id. scc
spawns no device thread: the hardware stands for the device. So `d` names no thread, and the
lowering refuses a `main` that uses it (`boardMainOK`), passing the word 0 in its place. Refusing
programs is always sound for the lowering; WeakCore is not asked anything. Without the use of
`d`, a CPU-side run cannot tell whether the device thread exists: `d` differs from every CPU
thread's id, and `unpark(d)`, the only operation that acts on it, changes the device thread's
permit only.

A device start is lowered for `--host raw` only: the kernel passes the start block
(`Runtime.boardMainF`). `--host linux` has no start block and no device to run it on. -/

/-- **`main` does not use its device thread id** (`d` in `main(m : CA * ThreadId)`): either `m`
is not free in `main`'s body, or the body is `split m (ca, d) e` with neither `d` nor `m` free
in `e`. Passing `d` on (to a call, a spawn, a pair or a return) is a use too. A binding start's
`main(m : CA * (ThreadId * Z))` (`lines`): `split m (ca, dl) (split dl (d, z) e)` with none of
`m`, `dl`, `d` free in `e` (or `dl` unused); the line packages `z` are used freely. -/
def boardMainOK (main : CoreTerm.Decl) (lines : Bool := false) : Except String Unit := do
  let m := main.arg
  let ok := match lines, main.body with
    | false, .split (.var a) _ y e => a == m && !(e.freeVars.contains y) && !(e.freeVars.contains m)
    | true, .split (.var a) _ y e =>
        a == m && !(e.freeVars.contains m) && match e with
        | .split (.var y') d _ e' => y' == y && !(e'.freeVars.contains d) && !(e'.freeVars.contains y)
        | e => !(e.freeVars.contains y)
    | _, b => !(b.freeVars.contains m)
  unless ok do
    if lines then
      throw s!"a binding start's 'main' may not use its device thread id yet: there is no device thread (the hardware stands for the device); write 'main({m} : CA * (ThreadId * lines))' as 'let (ca, dl) = {m}' and 'let (d, z) = dl', and do not use 'd', 'dl' or '{m}' after it"
    else
      throw s!"a device start's 'main' may not use its device thread id yet: there is no device thread (the hardware stands for the device); write 'main({m} : CA * ThreadId)' as 'let (ca, d) = {m}' and do not use 'd' or '{m}' after it"

/-- The types of a device start: `setup(a : A) : S`, with `S = CA * DA`, and
`main(m : CA * ThreadId)`, or for a binding start (`Frontend.Entry.lines`)
`main(m : CA * (ThreadId * Z))` with `Z` the line packages (`.unit` otherwise). Refuses a shape the frontend would not classify so (`Frontend.entryOf`,
`Frontend.boardDiags`), and a `CA` whose layout differs between the two. -/
def boardTypes (c : Frontend.Checked) :
    Except String (CoreLang.Ty × CoreLang.Ty × CoreLang.Ty × CoreLang.Ty × CoreTerm.Decl) := do
  let some s := c.prog.find? (·.name == "setup") | throw "a device start needs a block 'setup'"
  let some mn := c.prog.find? (·.name == "main") | throw "no block named 'main'"
  let .prod CA _ := s.retTy | throw "a device start's block 'setup' must return a pair 'CA * DA'"
  let (CA', Z) ← match c.entry.lines, mn.argTy with
    | none, .prod CA' .tid => pure (CA', CoreLang.Ty.unit)
    | some _, .prod CA' (.prod .tid Z) => pure (CA', Z)
    | none, _ => throw "a device start's 'main' must take 'CA * ThreadId'"
    | some _, _ => throw "a binding start's 'main' must take 'CA * (ThreadId * lines)'"
  if Obj.traceMask CA != Obj.traceMask CA' then
    throw "a device start: the package 'CA' of setup's result and of main's argument have different layouts"
  pure (s.argTy, s.retTy, CA, Z, mn)

/-- **The start type is the layout's** (`scc --start`, `Runtime.StartLayout`): `setup`'s argument
type `A` is an `exists` whose leaves (`Runtime.startLeaves`: the products below it, flattened)
are the layout's, word by word (`Ty`'s equality). start.h's notation is the layout's text
(`StartLayout.ty`); the kernel fills the words in that order, so a different leaf type would
read a handle as another one, or an integer as a handle. The leaves print in WeakCore's
notation, with the bound index named `d`. -/
def startCheck (L : Runtime.StartLayout) (A : CoreLang.Ty) : Except String Unit := do
  let E ← L.parsed
  let pre := s!"a device start with --start {L.name} (start.h, version {L.version})"
  let pr (t : CoreLang.Ty) : String := Syntax.showType t {} ["d"]
  -- a window start (`StartLayout.pkgs`): exactly `l * pkgTy k`, with `l` window-free and of no words
  if let some k := L.pkgs then
    match A with
    | .prod l q =>
      unless q == Runtime.pkgTy k do
        throw s!"{pre}: the start argument must be 'l * P' with P the packages of {k} function(s), '{L.ty}'; its second part is '{pr q}'"
      unless Frontend.boardNoWin l do
        throw s!"{pre}: the start argument's first part holds a window, a shared window or a shared register"
      unless Obj.valWords l == some 0 do
        throw s!"{pre}: the start argument's first part has words; the runtime supplies none ('{pr l}')"
    | _ => throw s!"{pre}: the start argument must be '{L.ty}'; this one is not a product"
    return
  unless (match A with | .iex _ => true | _ => false) do
    throw s!"{pre}: the start argument must be '{L.ty}'; this one is not an 'exists'"
  let as := Runtime.startLeaves A
  let es := Runtime.startLeaves E
  if as.length != es.length then
    throw s!"{pre} needs a start argument of {es.length} words, '{L.ty}'; this one has {as.length}"
  for (i, a, e) in (List.range as.length).zip (as.zip es) do
    if a != e then
      throw s!"{pre}: word {i} of the start argument is '{pr a}', the layout has '{pr e}'"

/-- The code blocks an expression names: calls, code values (`fnptr`) and trusted calls
(`spawn`, `spawnI`) as `(name, false)`, tail calls as `(name, true)`. -/
def blockRefs : CoreTerm.Expr → List (String × Bool)
  | .let_ _ op e => opRef op ++ blockRefs e
  | .split _ _ _ e | .unpack _ _ _ e | .unpackT _ _ _ e | .region _ _ _ _ e
  | .openPub _ _ _ _ e => blockRefs e
  | .case _ _ e₁ _ e₂ | .ifnull _ e₁ _ e₂ | .parity _ _ e₁ e₂ | .ifeq _ _ e₁ e₂
  | .iflt _ _ _ e₁ e₂ | .cas _ _ _ _ _ _ e₁ e₂ | .casp _ _ _ _ _ _ _ _ e₁ e₂ =>
    blockRefs e₁ ++ blockRefs e₂
  | .ret _ => []
  | .tail f _ _ _ => [(f, true)]
where
  opRef : CoreTerm.Op → List (String × Bool)
    | .call f _ _ _ | .fnptr f | .tcall _ f _ _ _ _ => [(f, false)]
    | _ => []

/-- **`setup` by reference is reached from `scc_rt_main` only**: its result is stored into
`Runtime.startRes`, not returned, so another call of it, a tail call into it from another block,
a spawn of it or a code value of it would read no result. Only `setup`'s own tail calls (which
store into the same block) are allowed. With `arg` (its argument is passed by reference,
`lowerDeclMarksRef`) no block may name it at all, its own tail calls included: they would
pass more words than a call takes. -/
def byRefOK (c : Frontend.Checked) (sWords : Nat) (arg : Bool := false) : Except String Unit := do
  for d in c.prog do
    for (f, tail) in blockRefs d.body do
      if f == "setup" && arg then
        throw s!"a device start: 'setup' takes {sWords} words (more than {maxArgs}), so its argument is passed by reference and only scc_rt_main may call it ('{d.name}' names it)"
      if f == "setup" && !(tail && d.name == "setup") then
        throw s!"a device start: 'setup' returns {sWords} words (more than {maxRets}), so its result is passed by reference and only scc_rt_main may call it ('{d.name}' names it)"

/-- Whether a device start passes `setup`'s result by reference (more than `maxRets` words) with
trace words in its package `CA` (`Obj.traceMask`). -/
def byRefTrace (c : Frontend.Checked) : Bool :=
  match c.prog.find? (·.name == "setup") with
  | some s => match s.retTy with
    | .prod CA _ => (Obj.valWords s.retTy).any (· > maxRets) && ((Obj.traceMask CA).getD []).any id
    | _ => false
  | none => false

/-- The layout `scc --start` names, for a device start: required, one of `Runtime.startLayouts`. -/
def startOf (start : Option String) : Except String Runtime.StartLayout :=
  match start with
  | none => throw s!"a device start needs --start {" | ".intercalate (Runtime.startLayouts.map (·.name))}: the start block's layout (runtime/efi/stub/start.h)"
  | some n => match Runtime.startLayout? n with
    | some L => pure L
    | none => throw s!"--start {n}: unknown start layout (available: {", ".intercalate (Runtime.startLayouts.map (·.name))})"

end Raw

/-- **The lowering of a device start** (`Frontend.EntryArg.board`) for `--host raw` (see
`Raw`'s section "A device start"): the Linux lowering of the program (`lowerWithMarks`, whose
`scc_rt_main` takes a device start as `.unit`) with `scc_rt_main` replaced by
`Runtime.boardMainF`, then the raw rewrite (`Raw.rawIR`) and the raw budget. The start type's
word count (`n_words`, `Obj.valWords`) must be `Frontend.words`' and fit one call, and the start
type must be the layout's that `start` names (`scc --start`, required: `Raw.startOf`,
`Raw.startCheck`), whose version `scc_rt_main` checks. When `setup`'s result has more than
`maxRets` words it is passed by reference (`Runtime.startRes`): `setup` is lowered with
`lowerDeclMarks`' `byRef` in the place of a stub returning nothing, the block is appended to the
unit's data, and only `scc_rt_main` may name `setup` (`Raw.byRefOK`). -/
def lowerBoard (cfg : Config) (c : Frontend.Checked) (start : Option String := none) :
    Except String Lowered := do
  unless cfg.host == .raw do
    throw "a device start ('main(m : CA * ThreadId)' with the block 'setup' and a device declaration) needs --host raw: it reads the kernel's start block, and --host linux has no start block and no device"
  let (A, S, CA, Z, mn) ← Raw.boardTypes c
  Raw.boardMainOK mn (c.entry.lines.isSome)
  let L ← Raw.startOf start
  Raw.startCheck L A
  -- a binding start (`Frontend.Entry.lines`): the layout's binding version, and `main`'s words
  let (nl, version) ← match c.entry.lines with
    | none =>
      if L.pkgs.isSome then
        throw s!"a window start ('--start {L.name}') is a binding start: 'main(m : CA * (ThreadId * lines))', with no lines or more"
      pure (0, L.version)
    | some (nl, _, _) => match L.linesVersion with
      | some v => pure (nl, v)
      | none => throw s!"a binding start ('main(m : CA * (ThreadId * lines))'): --start {L.name} has no start block with line slots"
  if nl > 0 then
    let some cw := Obj.valWords CA | throw "a binding start: main's package has no runtime layout"
    if cw + 1 + 2 * nl > maxArgs then
      throw s!"a binding start: main takes {cw + 1 + 2 * nl} words ({nl} lines), more than a call takes ({maxArgs})"
  let some aw := Obj.valWords A | throw "a device start: the start argument has no runtime layout"
  if Frontend.words A != some aw then
    throw s!"a device start: the start argument's runtime words ({aw}) differ from its source words ({Frontend.words A})"
  -- more than a call takes: `setup` takes the start argument by reference (`lowerDeclMarksRef`)
  let argRef := aw > maxArgs
  let some sw := Obj.valWords S | throw "a device start: setup's result has no runtime layout"
  if sw ≤ maxRets && !argRef then
    let (ir0, marks) ← lowerWithMarks cfg c
    let f ← Runtime.boardMainF c.entry.retInt version A S CA nl Z (bind := c.entry.lines.isSome)
    let ir ← Raw.rawIR { ir0 with funcs := ir0.funcs.map fun g => if g.name == Names.mainThread then f else g }
    let budget ← Raw.rawBudget cfg c ir
    return { checked := c, budget, ir, marks }
  -- by reference (`Runtime.startRes`, and/or the start argument): `setup` lowered with `byRef`
  -- and/or by `lowerDeclMarksRef`, in the place of a stub that takes and returns nothing (so that
  -- `lowerWithMarks` meets no argument over `maxArgs` words and no result over `maxRets`)
  let resRef := sw > maxRets
  Raw.byRefOK c (if resRef then sw else aw) (arg := argRef)
  let some sd := c.prog.find? (·.name == "setup") | throw "a device start needs a block 'setup'"
  let stub := { sd with argTy := if argRef then .unit else sd.argTy,
                        retTy := .unit, body := .ret .unit }
  let c0 := { c with prog := c.prog.map fun d => if d.name == "setup" then stub else d }
  let (ir0, marks0) ← lowerWithMarks cfg c0
  let rr := if resRef then some Runtime.startRes else none
  let (sf, sm) ← splitFuncMarks <$>
    if argRef then lowerDeclMarksRef c.prog c.externs sd cfg.layout.obj (byRef := rr)
    else lowerDeclMarks c.prog c.externs sd cfg.layout.obj (byRef := rr)
  let f ← Runtime.boardMainF c.entry.retInt version A S CA nl Z (bind := c.entry.lines.isSome)
  let funcs := ir0.funcs.map fun g =>
    if g.name == Names.mainThread then f else if g.name == sf.name then sf else g
  let ir ← Raw.rawIR { ir0 with funcs }
  let ir := if resRef then
      { ir with data := ir.data ++ [{ name := Runtime.startRes, align := 16, init := .zero (8 * sw) }] }
    else ir
  let marks := marks0.map fun (n, ms) => if n == sf.name then (n, sm) else (n, ms)
  let budget ← Raw.rawBudget cfg c ir
  pure { checked := c, budget, ir, marks }

/-- **The lowering of a program that passed the frontend** (what `scc` compiles): the dispatch
on the entry point. A device start (`Frontend.EntryArg.board`) is lowered by `lowerBoard`
(`--host raw` only); every other program is lowered by `lowerIRHost` from its compiled program
(`lowerChecked_eq`), which re-derives the entry point there (`checkedOf`). The dispatch sits
above `lowerIR`: the program alone, without its device declarations, does not tell a device
start (`Frontend.entryOf`). `start` is `scc --start`, read by a device start only. -/
def lowerChecked (cfg : Config) (c : Frontend.Checked) (start : Option String := none) :
    Except String Lowered :=
  if c.entry.arg == .board then lowerBoard cfg c start
  else lowerIRHost cfg c.prog

/-- **Every program but a device start is lowered from its program**: `lowerChecked` is
`lowerIRHost` there. -/
theorem lowerChecked_eq {cfg : Config} {c : Frontend.Checked} {start : Option String}
    (h : (c.entry.arg == .board) = false) :
    lowerChecked cfg c start = lowerIRHost cfg c.prog := by
  simp [lowerChecked, h]

/-- **`--host linux` is the Linux lowering**: `lowerIRHost` is `lowerIR` there. -/
theorem lowerIRHost_linux {cfg : Config} {p : Prog} (h : cfg.host = .linux) :
    lowerIRHost cfg p = lowerIR cfg p := by
  unfold lowerIRHost
  rw [h]
  cases lowerIR cfg p <;> rfl

end Scc.Lower
