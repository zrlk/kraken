import Scc.Lower.Raw
import Scc.Test.Src

/-!
# Tests of the lowering of a device start (`Scc.Lower.lowerBoard`, `Runtime.boardMainF`)

On `Scc/Test/devpage/board_start.w` (a 3-word start argument) and
`Scc/Test/devpage/board_virtio.w` (the carved 9-word virtio-net package), for both
architectures with `--host raw`: `scc_rt_main` takes `tcb` and `blk`; it branches to one stop
block on a null block and on a wrong magic, version (2) or `n_words` (loads at 0, 8 and 16); it
loads the start words at `blk + 64 + 8·i`, calls `setup` on them, calls `main` on `setup`'s
package words and the word 0, and exits by `scc_rt_exit_process`; the stop block calls
`scc_rt_abort(6)`. The program has no system call, no thread trampoline and no runtime data.

Refusals: `--host linux`, and a `main` that uses its device thread id (`unpark`, passing it
on, using the whole argument). The trap paths themselves need execution (a start block per
trap); they are checked here by shape only.
-/

namespace Scc.Test.BoardLower

open Scc.IR

/-- The IR of a WeakCore source lowered by `lowerChecked` (what `scc` compiles). -/
def low (arch : Arch) (host : Host) (src : String) : Except String Program := do
  let c ← match Frontend.run src with
    | .ok c => pure c
    | .error _ => throw "frontend error"
  let l ← Lower.lowerChecked { arch, host } c
  pure l.ir

def startX : Except String Program := low .x64 .raw (w_src% "Scc/Test/devpage/board_start.w")
def startA : Except String Program := low .arm .raw (w_src% "Scc/Test/devpage/board_start.w")
def virtioX : Except String Program := low .x64 .raw (w_src% "Scc/Test/devpage/board_virtio.w")
def virtioA : Except String Program := low .arm .raw (w_src% "Scc/Test/devpage/board_virtio.w")

/-- The function names of the program, or the error. -/
def names (r : Except String Program) : List String :=
  match r with
  | .ok p => p.funcs.map (·.name)
  | .error e => [e]

/-- The error of a refused lowering (`"accepted"` if it was not refused). -/
def refusal (r : Except String Program) : String :=
  match r with
  | .ok _ => "accepted"
  | .error e => e

/-- `scc_rt_main` of the program. -/
def mainF (r : Except String Program) : Option Func :=
  match r with
  | .ok p => p.funcs.find? (·.name == "scc_rt_main")
  | .error _ => none

/-- The displacements of the loads from `blk`, in block order. -/
def blkLoads (f : Func) : List Int :=
  f.blocks.flatMap fun b => b.insts.filterMap fun
    | .load .plain .w64 _ ⟨"blk", d⟩ => some d
    | _ => none

/-- The conditional branches: `(is eq, the compared operand is blk, the immediate, the target)`. -/
def branches (f : Func) : List (Bool × Bool × UInt64 × Label) :=
  f.blocks.filterMap fun b => match b.term with
    | .br c a (.imm v) t _ => some (c == .eq, a == .reg "blk", v, t)
    | _ => none

/-- The calls: callee, number of arguments, and the last argument if an immediate. -/
def calls (f : Func) : List (Sym × Nat × Option UInt64) :=
  f.blocks.flatMap fun b => b.insts.filterMap fun
    | .call _ g as => some (g, as.length, match as.getLast? with | some (.imm v) => some v | _ => none)
    | _ => none

/-- The instructions of the block labelled `l`. -/
def blockInsts (f : Func) (l : Label) : List Inst :=
  ((f.blocks.find? (·.label == l)).map (·.insts)).getD []

/-- The shape facts of `scc_rt_main` for a start argument of `n` words. -/
def mainOk (r : Except String Program) (n : Nat) : Bool :=
  match mainF r with
  | none => false
  | some f =>
    let bs := branches f
    let stops := bs.map (·.2.2.2)
    f.params == ["tcb", "blk"] &&
    blkLoads f == [0, 8, 16] ++ (List.range n).map (fun i => Int.ofNat (64 + 8 * i)) &&
    bs.map (fun (e, _, v, _) => (e, v)) ==
      [(true, 0), (false, 0x3154525453434353), (false, 2), (false, UInt64.ofNat n)] &&
    (bs.head?.map (·.2.1)) == some true &&
    stops.all (· == stops.head!) &&
    blockInsts f stops.head! == [.call [] "scc_rt_abort" [.imm 6]]

/-- No system call, `clone` or `switchTo`, no thread trampoline, no runtime data. -/
def rawOk (r : Except String Program) : Bool :=
  match r with
  | .ok p => p.host == .raw && p.data.isEmpty && p.start == "scc_rt_main" &&
      p.funcs.all (fun f => !f.name.startsWith "scc_rt_thr_") &&
      p.funcs.all fun f => f.blocks.all fun b =>
        b.insts.all (fun | .syscall .. | .clone .. => false | _ => true) &&
        (match b.term with | .switchTo .. => false | _ => true)
  | .error _ => false

/-- info: ["scc_rt_main", "wc_setup", "wc_main"] -/
#guard_msgs in
#eval names startX

#guard names startA == names startX
#guard names virtioX == names startX && names virtioA == names startX
#guard mainOk startX 3 && mainOk startA 3
#guard mainOk virtioX 9 && mainOk virtioA 9
#guard rawOk startX && rawOk startA && rawOk virtioX && rawOk virtioA

#guard (mainF startX).map calls == some [("wc_setup", 3, none), ("wc_main", 4, some 0),
  ("scc_rt_exit_process", 1, none), ("scc_rt_abort", 1, some 6)]

#guard (mainF virtioX).map calls == some [("wc_setup", 9, none), ("wc_main", 4, some 0),
  ("scc_rt_exit_process", 1, none), ("scc_rt_abort", 1, some 6)]

#guard (mainF virtioA).map calls == (mainF virtioX).map calls

/-! ## Refusals -/

/-- info: "a device start ('main(m : CA * ThreadId)' with the block 'setup' and a device declaration) needs --host raw: it reads the kernel's start block, and --host linux has no start block and no device" -/
#guard_msgs in
#eval refusal (low .x64 .linux (w_src% "Scc/Test/devpage/board_virtio.w"))

#guard refusal (low .arm .linux (w_src% "Scc/Test/devpage/board_start.w")) ==
  refusal (low .x64 .linux (w_src% "Scc/Test/devpage/board_virtio.w"))

/-- `board_start.w` with `main`'s body replaced by `body`. -/
def withMain (body : String) : String :=
  ((w_src% "Scc/Test/devpage/board_start.w").splitOn "def main").head! ++
  "def main(m : (exists d. Dev[d] * Reg[d, 32, ro] * Reg[d, 32, rw]) * ThreadId) : Int =\n" ++ body

/-- `main` wakes the device thread. -/
def unparkSrc : String := withMain "  let (ca, d) = m\n  let u = unpark d\n  let z = 0\n  ret z\n"
/-- `main` passes the device thread id on (in a pair). -/
def passSrc : String := withMain "  let (ca, d) = m\n  let r = (ca, d)\n  let z = 0\n  ret z\n"
/-- `main` uses its whole argument. -/
def wholeSrc : String := withMain "  let r = m\n  let z = 0\n  ret z\n"
/-- `main` splits its argument and uses only the package. -/
def splitSrc : String := withMain "  let (ca, d) = m\n  let r = ca\n  let z = 0\n  ret z\n"

/-- info: "a device start's 'main' may not use its device thread id yet: there is no device thread (the hardware stands for the device); write 'main(m : CA * ThreadId)' as 'let (ca, d) = m' and do not use 'd' or 'm' after it" -/
#guard_msgs in
#eval refusal (low .x64 .raw unparkSrc)

#guard refusal (low .x64 .raw passSrc) == refusal (low .x64 .raw unparkSrc)
#guard refusal (low .arm .raw wholeSrc) == refusal (low .x64 .raw unparkSrc)
#guard refusal (low .x64 .raw splitSrc) == "accepted"

end Scc.Test.BoardLower
