import Scc.Lower.Builder

/-!
# The loaded-value barrier (`scc --gc lvb`, uncertified, temporary form)

Under `--gc lvb` every load of a trace word from the heap is followed by the
loaded-value barrier (the LVB of a C4-style collector). The
barrier tests the loaded word against the current thread's bad mask
(`Tcb.badMask`); a word with a bad bit set takes the slow path, a call of the
heal routine `heal(base, disp, v)` (`healSym`), whose result replaces the word. The
slot the word came from is `base − disp`: the routine gets the object's base (a
trace word, which a safepoint during the call can heal or move) and the
slot's byte distance below it (a scalar), never a derived address.

**This is a temporary reference implementation.** The barrier is emitted
as IR (a branch, a slow block with an ordinary `call`, a join block), so the
stack maps, the tables check and the emitters see ordinary blocks and calls.
The intended form is an emitter-level fast path with a register-preserving
heal stub (`Scc/LAYOUT.md` §10, "Heal stub"); this IR form is never
certified and is replaced when that form lands. `--gc lvb` refuses `--host
raw` and the certification options for now (`Scc.Cli`).

* **Modes** (`Mode`): `off` (the default: nothing changes, the lowering's
  output is byte-identical to a lowering without this module), `on` (the
  barrier after every trace-word load), `force` (test only, `--lvb-force`:
  as `on`, and every thread's bad mask is all ones, so every load of a
  non-zero trace word takes the slow path).
* **Every function reads the mask from the TCB**, restricted ones
  (`Scc.Lower.Restricted`) included: the barrier's mask load is the one TCB
  read restricted code makes. This holds because `--gc lvb` is `--host linux`
  only, where a restricted function runs on a thread with that thread's TCB.
  Where the mask comes from on `--host raw` is open (`Scc/LAYOUT.md` §10),
  and is decided with the protocol that changes the mask.
* **The heal routine** is the identity (`Scc.Lower.Runtime.healF`): no
  collector runs, so no word is ever bad unless forced.
-/

open Scc.IR

namespace Scc.Lower.Lvb

/-- Whether and how the lowering emits the loaded-value barrier. -/
inductive Mode
  /-- No barrier (`--gc none`). -/
  | off
  /-- The barrier after every trace-word load from the heap (`--gc lvb`). -/
  | on
  /-- As `on`, with every bad mask all ones (`--gc lvb --lvb-force`, test only). -/
  | force
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The heal routine `heal(base, disp, v)`: the healed value of `v`, loaded
from the slot `base − disp`. Not named `scc_rt_*`: the tables check takes
those routines' tables from constants (`Scc.Cert.Maps.constRoutine`), and this
one has none; its tables are computed with the code blocks'. -/
def healSym : Sym := "scc_lvb_heal"

/-- The check before a compare-and-swap on a trace word, `check_cas(e, n)`: in a
verifying runtime, it aborts if the expected or the new word has a bit of the bad
mask set (neither may be stale, see `casCell`); otherwise it returns at once. Like
the heal routine it is never a collection point, and not named `scc_rt_*`. -/
def checkCasSym : Sym := "scc_lvb_check_cas"

/-- The bad mask every thread holds in mode `m`: all ones
under `force`, else 0. -/
def maskOf : Mode → Nat
  | .force => 2 ^ 64 - 1
  | _ => 0

/-- Under `force`, set the current thread's bad mask to all ones (`maskOf`):
the first thing the main thread's and each spawned thread's trampoline do. The
routines the tables check has constants for (`scc_rt_thread_init`) stay as
they are. -/
def forceMask (m : Mode) : B Unit := do
  if m != .force then return
  let tp ← fresh "tp"
  emit (.getTp tp)
  emit (.store .plain .w64 ⟨tp, Tcb.badMask⟩ (.imm (UInt64.ofNat (maskOf m))))

/-- Load the current thread's bad mask (`Tcb.badMask`) into a fresh register,
in every function (see the module docstring). -/
def loadMask : B Reg := do
  let a ← fresh "tp"
  emit (.getTp a)
  let mk ← fresh "mask"
  emit (.load .plain .w64 mk ⟨a, Tcb.badMask⟩)
  markScalar mk
  pure mk

/-- The barrier on the trace word in `v`, just loaded from the slot
`base − disp`: if `v` has a bit of the bad mask set, `v := heal(base, disp, v)`.
`disp` is built in the slow block only, so the fast path is the mask load, an
`and` and a branch. -/
def barrier (base : Operand) (disp : B Operand) (v : Reg) : B Unit := do
  let mk ← loadMask
  let t ← fresh "lvbt"
  emit (.bin .and t (.reg v) (.reg mk))
  markScalar t
  let lslow ← freshLabel "lvb_slow"
  let lok ← freshLabel "lvb_ok"
  terminate (.br .ne (.reg t) (.imm 0) lslow lok)
  startBlock lslow
  let d ← disp
  if let .reg r := d then markScalar r
  emit (.call [v] healSym [base, d, .reg v])
  terminate (.jmp lok)
  startBlock lok

end Scc.Lower.Lvb
