import Scc.Frontend
import Scc.Lower.Raw
import Scc.Lower.Restricted

/-!
# The device page run test: a WeakCore program with device-indexed registers on a mapped page

`Scc/Test/devpage/devpage.w` uses WeakCore's device-indexed handles (`Dev[d]`, `Reg[d, w, acc]`,
`Blk[d, …]`) and externs (`mmioReadD`, `mmioWriteD`, `regAtD`) in its block `drv`, which takes the
handles and the thread's `ThreadId`. scc's entry point cannot receive handles (`main` takes `Unit`,
`ThreadId` or the setup result), so the test's generators (`Scc/Test/DevPageGenX64.lean`,
`DevPageGenA64.lean`) lower the whole program as `scc` does (`Frontend.run`,
`Lower.lowerIRHost`, `Lower.Restricted.apply`) and replace
`main(me : ThreadId)`'s body (`patchMain`): it becomes a call of the platform routine
`scc_board_args` (`boardFn`, added to the program: no arguments, the handle words as its results,
addresses in one ordinary page of `.bss`, `pageSym`), a call of `drv` with those words and the
`ThreadId`, and a return of `drv`'s result. Everything else is `scc`'s: the runtime (thread start, stack
check and growth, `print`, `park`/`unpark`, `spawn`, the abort routines) and the emission, which
is `scc-x64`'s or `scc-arm`'s own function (`Scc.DriverX64.emit`, `Scc.DriverA64.emit`).

The board routine vouches for the handle words, as a WeakCore board's start does (`TermStartD.Board`): the
register addresses are aligned to their widths and belong to one device. The program is not
certified (device accesses).
-/

namespace Scc.Test.DevPage

open Scc.IR

/-- The board routine that returns the handle words (`boardFn`). -/
def boardSym : Sym := "scc_board_args"

/-- The ordinary page standing in for the device's registers: 4096 zero bytes of `.bss`, aligned
to 4096. -/
def pageSym : Sym := "scc_test_dev_page"

/-- `scc_board_args()`: the six handle words of `drv`, in order: the device handle (the page's
address: an opaque word), the base of the block of four 64-bit registers (page + 0), the 8-bit
register (page + 0x101), the 16-bit register (page + 0x102), and the 32-bit register twice
(page + 0x200, read-write and read-only). It stands for the platform: the words are what a board's
start would supply (`TermStartD.Board.args`), aligned to their widths, of one device. -/
def boardFn : Func :=
  { name := boardSym, params := [], checkStack := false,
    blocks := [⟨"entry", [.la "pg" pageSym, .bin .add "r8" (.reg "pg") (.imm 0x101),
      .bin .add "r16" (.reg "pg") (.imm 0x102), .bin .add "r32" (.reg "pg") (.imm 0x200)],
      .ret [.reg "pg", .reg "pg", .reg "r8", .reg "r16", .reg "r32", .reg "r32"]⟩],
    scalarRegs := ["pg", "r8", "r16", "r32"] }

/-- The registers of the patched `main` that receive the handle words. `%` keeps them apart from the
registers the lowering names. -/
def boardRegs (n : Nat) : List Reg := (List.range n).map fun i => s!"%board{i}"

/-- The program with the body of `main` (`wc_main`, whose one parameter is the thread's
`ThreadId`) replaced by `boardRegs n := scc_board_args()`, a call of block `drv` on those words
and the `ThreadId`, and a return of its result (see the module docstring). The runtime's routines,
`scc_rt_main` included, are untouched (their tables are constants, `Scc.Cert.MapsX64.checkTables`).
Refuses a `main` without exactly one parameter word. -/
def patchMain (drv : String) (n : Nat) (p : Program) : Except String Program := do
  if n > maxRets then throw s!"devpage: {n} handle words, at most {maxRets}"
  let bs := boardRegs n
  let main := Lower.Names.user "main"
  let fs ← p.funcs.mapM fun f => do
    if f.name != main then return f
    let tid ← match f.params with
      | [t] => pure t
      | ps => throw s!"devpage: {main} has {ps.length} parameter words, expected 1 (the ThreadId)"
    let v := "%boardv"
    let body : Block := ⟨"entry", [.call bs boardSym [], .call [v] (Lower.Names.user drv)
      (bs.map .reg ++ [.reg tid])], .ret [.reg v]⟩
    return { f with blocks := [body], scalarRegs := f.scalarRegs ++ bs ++ [v] }
  pure { p with funcs := fs ++ [boardFn], data := p.data ++ [{ name := pageSym, align := 4096, init := .zero 4096 }] }

/-- The program as `scc` lowers it for `cfg`, with `main` patched (`patchMain`; `main`'s placement
trace dropped, since its blocks are replaced). -/
def lowerProg (cfg : Config) (src drv : String) (n : Nat) : Except String Lower.Lowered := do
  let c ← (Frontend.run src).mapError fun ds => "\n".intercalate (ds.map (·.render "devpage.w"))
  let low ← Lower.lowerIRHost cfg c.prog
  let (low, _) ← Lower.Restricted.apply cfg.arch low
  let main := Lower.Names.user "main"
  pure { low with ir := ← patchMain drv n low.ir,
                  marks := low.marks.map fun (f, ms) => (f, if f == main then #[] else ms) }

end Scc.Test.DevPage
