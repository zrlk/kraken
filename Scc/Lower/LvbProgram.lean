import Scc.Lower.Raw
import Scc.Lower.LvbLower
import Scc.Lower.DevMem

/-!
# Lowering with the loaded-value barrier (`scc --gc lvb`, uncertified)

`lowerCheckedLvb lvb cfg c` is what `scc` lowers a program that passed the
frontend with: `lowerChecked` (the certified pipeline's lowering) when `lvb`
is `off`, else the lowering with barriers (`lowerWithMarksLvb`, see
`Scc.Lower.Lvb`) plus the heal routine (`Runtime.lvbExtras`).
`lowerWithMarksLvb` is `lowerWithMarks` with the mode passed to the code blocks' lowering (`lowerDeclMarksLvb`) and the trampolines
(`Runtime.threadFLvb`, `Runtime.withForceMask`): a copy, so that the
functions the proofs unfold stay as they are. The barrier form is temporary and never
certified; the command line refuses `--gc lvb` with `--host raw` and with the
certification options.
-/

open Scc.IR

namespace Scc.Lower.Runtime

/-- The heal routine `heal(base, disp, v)` (`Lvb.healSym`) of the loaded-value barrier
(`Scc.Lower.Lvb`): the identity, `v` (no collector runs). Temporary, as the
barrier's IR form. -/
def healF : Except String Func :=
  buildFunc Lvb.healSym ["base", "disp", "v"] false do
    markHeap "base"
    markScalar "disp"
    markHeap "v"
    terminate (.ret [.reg "v"])

/-- The check before a compare-and-swap on a trace word, `check_cas(e, n)`
(`Lvb.checkCasSym`): returns at once (no runtime here verifies; a verifying runtime
aborts on a word with a bad bit set). Temporary, as the barrier's IR form. -/
def checkCasF : Except String Func :=
  buildFunc Lvb.checkCasSym ["e", "n"] false do
    markHeap "e"
    markHeap "n"
    terminate (.ret [])

/-- The trampoline of `threadF` under barrier mode `lvb` (not `off`): the same
function, except that under `force` it first sets the thread's bad mask
(`Lvb.forceMask`), and each trace argument word goes through the barrier
(`Lvb.barrier`, with no slot: base and displacement 0) before the call. A
separate function so that `threadF`, which the proofs unfold, is unchanged. -/
def threadFLvb (obj : ObjLayout) (f : String) (T : CoreLang.Ty) (lvb : Lvb.Mode) :
    Except String Func := do
  let sl ← match Obj.slots T (Tcb.size / 8) 0 with
    | some sl => pure sl
    | none => throw s!"no runtime layout for type {repr T}"
  let ps := (List.range sl.length).map fun i => s!"a{i}"
  buildFunc (Names.thread f) ps true do
    let _ ← tcbLayout obj T
    let args := ps.map Operand.reg
    markWords T args
    Lvb.forceMask lvb
    if lvb != .off then
      for ((tr, _), a) in sl.zip ps do
        if tr then Lvb.barrier (imm 0) (pure (imm 0)) a
    emit (.call [] (Names.user f) args)
    let tcb ← fresh "tcb"
    emit (.getTp tcb)
    markHeap tcb
    emit (.store .rel .w64 ⟨tcb, Tcb.exited⟩ (imm 1))
    let r ← fresh "r"
    emit (.syscall r .exit [imm 0])
    terminate .unreachable

/-- Under barrier mode `force`, `f` with its bad mask store (`Lvb.forceMask`)
put first in its entry block, for the main thread's runtime function
(`mainThreadF`, unchanged). The thread pointer goes to a register of its own,
dead after the store. -/
def withForceMask (lvb : Lvb.Mode) (f : Func) : Func :=
  if lvb != .force then f else
  match f.blocks with
  | b :: bs =>
    let tp := "lvb_tp%force"
    let set : List Inst :=
      [.getTp tp, .store .plain .w64 ⟨tp, Tcb.badMask⟩ (.imm (UInt64.ofNat (Lvb.maskOf lvb)))]
    { f with blocks := { b with insts := set ++ b.insts } :: bs }
  | [] => f

/-- The runtime's extra routine in barrier mode `lvb` (not `off`): `healF`.
No data word: every function reads the mask from the TCB (`Lvb.loadMask`). -/
def lvbExtras : Except String Func :=
  healF

end Scc.Lower.Runtime

namespace Scc.Lower

/-- `lowerWithMarks` under barrier mode `lvb` (see the module docstring). -/
def lowerWithMarksLvb (lvb : Lvb.Mode) (cfg : Config) (c : Frontend.Checked) :
    Except String (Program × List (Sym × Array (Node × Point))) := do
  if cfg.layout.heapBytes ≥ 2 ^ 32 then
    throw s!"the heap arena of {cfg.layout.heapBytes} bytes is 4 GiB or more: locative offsets are 32-bit byte offsets"
  let p := c.prog
  let compiled := p.filter fun d => !(c.externs.any (·.1 == d.name))
  let userMarks ← compiled.mapM fun d =>
    splitFuncMarks <$> lowerDeclMarksLvb lvb p c.externs d cfg.layout.obj
  let user := userMarks.map (·.1)
  let spawned := (p.flatMap fun d => spawnedE d.body).eraseDups
  let thr ← spawned.mapM fun f => do
    let d ← match p.find? (·.name == f) with
      | some d => pure d
      | none => throw s!"spawn of unknown block '{f}'"
    splitFunc <$> Runtime.threadFLvb cfg.layout.obj f d.argTy lvb
  let setupWords ← match c.entry.arg with
    | .setupTid => match p.find? (·.name == "rodata") with
      | some r => match Obj.valWords r.retTy with
        | some n => pure n
        | none => throw "rodata: no runtime layout for its result"
      | none => throw "no setup block 'rodata'"
    | _ => pure 0
  let setupMask := match c.entry.arg with
    | .setupTid => ((p.find? (·.name == "rodata")).bind fun r => Obj.traceMask r.retTy).getD []
    | _ => []
  let lay := cfg.layout
  let rt ← [Runtime.startF lay,
    Runtime.withForceMask lvb <$> Runtime.mainThreadF c.entry setupWords setupMask,
    Runtime.allocF lay,
    Runtime.allocF lay Names.allocTcb Names.pinned Names.pinnedNext (Runtime.pinnedBytes lay) .threads false,
    Runtime.threadReserveF lay,
    Runtime.threadInitF lay, Runtime.stackTakeF lay, Runtime.stackReleaseF lay, Runtime.growF lay,
    Runtime.printF (fence := cfg.arch == .arm),
    Runtime.parkF, Runtime.unparkF, Runtime.abortF] ++
    Runtime.abortKinds.map Runtime.abortKindF |>.mapM id
  pure ({ funcs := rt ++ thr ++ user, data := Runtime.data lay,
          start := Names.start, abortFn := Names.abort,
          growth := some { grow := Names.grow, release := Names.stackRelease } },
        userMarks.map fun (f, ms) => (f.name, ms))

/-- **The lowering of a checked program under barrier mode `lvb`** (see the
module docstring). The stack depth limit is the formula of `stackBudget` on
the lowered program's own frames (`Raw.rawBudget`), since the barriers change
the frames. -/
def lowerCheckedLvb (lvb : Lvb.Mode) (cfg : Config) (c : Frontend.Checked)
    (start : Option String := none) : Except String Lowered := do
  -- device memory: --host raw and x86-64 only (`DevMem.check`), before either lowering
  DevMem.check cfg c.prog
  if lvb == .off then return ← lowerChecked cfg c start
  -- A raw collector would have to know `Runtime.startRes`: a device start's by-reference result
  -- (`lowerBoard`) is in no stack map and no GC table, so a collector running between `setup`'s
  -- stores and `scc_rt_main`'s loads would miss its trace words. Today no collector runs there
  -- (the barrier is Linux only, below); this refusal keeps it so when a raw mode is enabled.
  -- A binding start's slot words are `Ptr`s (trace words) that point at the runtime's slot
  -- records, not into the heap; no collector may see them (`Runtime.boardMainF`).
  if c.entry.lines.isSome then
    throw "--gc lvb: a binding start (handler binding) passes main the runtime's line slots, which are no heap objects"
  if cfg.host == .raw && c.entry.arg == .board && Raw.byRefTrace c then
    throw "--gc lvb: a device start whose setup result is passed by reference holds trace words in scc_start_res, which is no GC root"
  if cfg.host != .linux then throw "--gc lvb: only --host linux for now"
  if c.entry.arg == .board then
    throw "--gc lvb: a device start is not lowered yet"
  let (ir, marks) ← lowerWithMarksLvb lvb cfg c
  let heal ← Runtime.lvbExtras
  let ir := { ir with funcs := ir.funcs ++ [heal] }
  -- the compare-and-swap check routine, only for a program that calls it
  let usesCheck := ir.funcs.any fun f => f.blocks.any fun b => b.insts.any fun
    | .call _ g _ => g == Lvb.checkCasSym
    | _ => false
  let ir ← if usesCheck then do
      let chk ← Runtime.checkCasF
      pure { ir with funcs := ir.funcs ++ [chk] }
    else pure ir
  let budget ← Raw.rawBudget cfg c ir
  pure { checked := c, budget, ir, marks }

end Scc.Lower
