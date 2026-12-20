import Scc.Lower.LvbProgram
import Scc.Test.Src

/-!
# Tests of the lowering of a device start (`Scc.Lower.lowerBoard`, `Runtime.boardMainF`)

On `Scc/Test/devpage/board_virtio.w` (the carved 9-word virtio-net package, `--start
virtio-net`) and `Scc/Test/devpage/board_rtl8168.w` (the carved 18-word RTL8168 package,
`--start rtl8168`), for both architectures with `--host raw`: `scc_rt_main` takes `tcb` and
`blk`; it branches to one stop block on a null block and on a wrong magic, version (2, resp. 3)
or `n_words` (loads at 0, 8 and 16); it
loads the start words at `blk + 64 + 8·i`, calls `setup` on them, calls `main` on `setup`'s
package words and the word 0, and exits by `scc_rt_exit_process`; the stop block calls
`scc_rt_abort(6)`. The program has no system call, no thread trampoline and no runtime data.

Refusals: `--host linux`, a `main` that uses its device thread id (`unpark`, passing it
on, using the whole argument), and a start type other than the `--start` layout's
(`Raw.startCheck`: a word count, swapped packages, a width, a stride; `board_start.w`'s 3-word
start matches no layout), a missing or unknown `--start`. The trap paths themselves need execution (a start block per
trap); they are checked here by shape only.
-/

namespace Scc.Test.BoardLower

open Scc.IR

/-- The IR of a WeakCore source lowered by `lowerChecked` (what `scc` compiles). -/
def low (arch : Arch) (host : Host) (src : String) (start : Option String := some "virtio-net") :
    Except String Program := do
  let c ← match Frontend.run src with
    | .ok c => pure c
    | .error _ => throw "frontend error"
  let l ← Lower.lowerChecked { arch, host } c start
  pure l.ir

def virtioX : Except String Program := low .x64 .raw (w_src% "Scc/Test/devpage/board_virtio.w")
def virtioA : Except String Program := low .arm .raw (w_src% "Scc/Test/devpage/board_virtio.w")
def rtlX : Except String Program :=
  low .x64 .raw (w_src% "Scc/Test/devpage/board_rtl8168.w") (some "rtl8168")
def rtlA : Except String Program :=
  low .arm .raw (w_src% "Scc/Test/devpage/board_rtl8168.w") (some "rtl8168")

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

/-- The shape facts of `scc_rt_main` for a start argument of `n` words and layout version `v`. -/
def mainOk (r : Except String Program) (v n : Nat) : Bool :=
  match mainF r with
  | none => false
  | some f =>
    let bs := branches f
    let stops := bs.map (·.2.2.2)
    f.params == ["tcb", "blk"] &&
    blkLoads f == [0, 8, 16] ++ (List.range n).map (fun i => Int.ofNat (64 + 8 * i)) &&
    bs.map (fun (e, _, v, _) => (e, v)) ==
      [(true, 0), (false, 0x3154525453434353), (false, UInt64.ofNat v), (false, UInt64.ofNat n)] &&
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
#eval names virtioX

#guard names virtioA == names virtioX
#guard names rtlX == names virtioX && names rtlA == names virtioX
#guard mainOk virtioX 2 9 && mainOk virtioA 2 9
#guard mainOk rtlX 3 18 && mainOk rtlA 3 18
#guard rawOk virtioX && rawOk virtioA && rawOk rtlX && rawOk rtlA

#guard (mainF rtlX).map calls == some [("wc_setup", 18, none), ("wc_main", 6, some 0),
  ("scc_rt_exit_process", 1, none), ("scc_rt_abort", 1, some 6)]

#guard (mainF rtlA).map calls == (mainF rtlX).map calls

#guard (mainF virtioX).map calls == some [("wc_setup", 9, none), ("wc_main", 4, some 0),
  ("scc_rt_exit_process", 1, none), ("scc_rt_abort", 1, some 6)]

#guard (mainF virtioA).map calls == (mainF virtioX).map calls

/-! ## Refusals -/

/-- info: "a device start ('main(m : CA * ThreadId)' with the block 'setup' and a device declaration) needs --host raw: it reads the kernel's start block, and --host linux has no start block and no device" -/
#guard_msgs in
#eval refusal (low .x64 .linux (w_src% "Scc/Test/devpage/board_virtio.w"))

#guard refusal (low .arm .linux (w_src% "Scc/Test/devpage/board_start.w")) ==
  refusal (low .x64 .linux (w_src% "Scc/Test/devpage/board_virtio.w"))

/-- `board_virtio.w` with `main`'s body replaced by `body`. -/
def withMain (body : String) : String :=
  ((w_src% "Scc/Test/devpage/board_virtio.w").splitOn "def main").head! ++
  "def main(m : (exists d. Dev[d] * Reg[d, 8, ro] * Blk[d, 2, 16, wo, stride 4]) * ThreadId) : Int =\n" ++ body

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

/-! ## The start type against the `--start` layout (`Raw.startCheck`) -/

/-- A device start whose `setup` passes its start argument of type `T` on whole. -/
def passOn (T : String) : String :=
  "device def nic(x : Int) : Unit =\n  ret ()\n\n" ++
  s!"def setup(a : {T}) : ({T}) * Int =\n  let z = 0\n  let r = (a, z)\n  ret r\n\n" ++
  s!"def main(m : ({T}) * ThreadId) : Int =\n  let z = 0\n  ret z\n"

/-- The virtio-net start type with leaves 6 and 7 replaced by `l6`, `l7` and the last by `l8`. -/
def virtioTy (l6 l7 l8 : String) : String :=
  "exists d. Dev[d] * Blk[d, 4, 32, rw] * Blk[d, 2, 16, rw] * Blk[d, 2, 8, rw] * " ++
  s!"Blk[d, 5, 16, rw] * Blk[d, 6, 32, rw] * {l6} * {l7} * {l8}"

def okTy : String := virtioTy "Reg[d, 8, ro]" "Blk[d, 6, 8, ro]" "Blk[d, 2, 16, wo, stride 4]"

-- The layout's own type passes the check (its 10 result words go by reference).
#guard refusal (low .x64 .raw (passOn okTy)) == "accepted"

/-- info: "a device start with --start virtio-net (start.h, version 2): word 6 of the start argument is 'Blk[d, 6, 8, ro, stride 1]', the layout has 'Reg[d, 8, ro]'" -/
#guard_msgs in
#eval refusal (low .x64 .raw (passOn (virtioTy "Blk[d, 6, 8, ro]" "Reg[d, 8, ro]" "Blk[d, 2, 16, wo, stride 4]")))

/-- info: "a device start with --start virtio-net (start.h, version 2): word 6 of the start argument is 'Reg[d, 16, ro]', the layout has 'Reg[d, 8, ro]'" -/
#guard_msgs in
#eval refusal (low .x64 .raw (passOn (virtioTy "Reg[d, 16, ro]" "Blk[d, 6, 8, ro]" "Blk[d, 2, 16, wo, stride 4]")))

/-- info: "a device start with --start virtio-net (start.h, version 2): word 8 of the start argument is 'Blk[d, 2, 16, wo, stride 2]', the layout has 'Blk[d, 2, 16, wo, stride 4]'" -/
#guard_msgs in
#eval refusal (low .arm .raw (passOn (virtioTy "Reg[d, 8, ro]" "Blk[d, 6, 8, ro]" "Blk[d, 2, 16, wo]")))

/-- info: "a device start with --start virtio-net (start.h, version 2) needs a start argument of 9 words, 'exists d. Dev[d] * Blk[d, 4, 32, rw, stride 4] * Blk[d, 2, 16, rw, stride 2] * Blk[d, 2, 8, rw, stride 1] * Blk[d, 5, 16, rw, stride 2] * Blk[d, 6, 32, rw, stride 4] * Reg[d, 8, ro] * Blk[d, 6, 8, ro, stride 1] * Blk[d, 2, 16, wo, stride 4]'; this one has 3" -/
#guard_msgs in
#eval refusal (low .x64 .raw (w_src% "Scc/Test/devpage/board_start.w"))

#guard (refusal (low .arm .raw (w_src% "Scc/Test/devpage/board_start.w") (some "rtl8168"))).startsWith
  "a device start with --start rtl8168 (start.h, version 3) needs a start argument of 18 words"
#guard (refusal (low .x64 .raw (w_src% "Scc/Test/devpage/board_virtio.w") (some "rtl8168"))).endsWith
  "this one has 9"
#guard (refusal (low .x64 .raw (w_src% "Scc/Test/devpage/board_rtl8168.w"))).endsWith
  "this one has 18"

/-- info: "a device start needs --start virtio-net | rtl8168 | fnpkg | fnpkg2: the start block's layout (runtime/efi/stub/start.h)" -/
#guard_msgs in
#eval refusal (low .x64 .raw (w_src% "Scc/Test/devpage/board_virtio.w") none)

/-- info: "--start e1000: unknown start layout (available: virtio-net, rtl8168, fnpkg, fnpkg2)" -/
#guard_msgs in
#eval refusal (low .x64 .raw (w_src% "Scc/Test/devpage/board_virtio.w") (some "e1000"))

/-! ## A by-reference result (`setup` returns more than `maxRets` words)

`board_byref.w` (`--start rtl8168`): `setup` returns 8 words (a 7-word package with a heap
reference, and an integer). `setup` stores them into `scc_start_res` and returns nothing;
`scc_rt_main` calls it with no result, loads the package's 7 words from the block, zeroes its 8
words, and calls `main` on the package and 0. The block is the program's only data item. -/

def byrefX : Except String Program :=
  low .x64 .raw (w_src% "Scc/Test/devpage/board_byref.w") (some "rtl8168")
def byrefA : Except String Program :=
  low .arm .raw (w_src% "Scc/Test/devpage/board_byref.w") (some "rtl8168")

/-- The program's data items: name, alignment, zero bytes (`none` if not zero-filled). -/
def dataOf (r : Except String Program) : List (String × Nat × Option Nat) :=
  match r with
  | .ok p => p.data.map fun d => (d.name, d.align, match d.init with | .zero n => some n | _ => none)
  | .error e => [(e, 0, none)]

/-- The `ret` operand counts of the functions whose names start with `pre`. -/
def retCounts (r : Except String Program) (pre : String) : List Nat :=
  match r with
  | .ok p => (p.funcs.filter (·.name.startsWith pre)).flatMap fun f =>
      f.blocks.filterMap fun b => match b.term with | .ret vs => some vs.length | _ => none
  | .error _ => [99]

/-- The stores of `scc_rt_main`: (displacement, stored operand is the immediate 0). -/
def mainStores (r : Except String Program) : List (Int × Bool) :=
  match mainF r with
  | some f => f.blocks.flatMap fun b => b.insts.filterMap fun
      | .store .plain .w64 ⟨_, d⟩ v => some (d, v == .imm 0)
      | _ => none
  | none => []

/-- The `.call` result counts of `scc_rt_main`, by callee. -/
def callRets (r : Except String Program) : List (Sym × Nat) :=
  match mainF r with
  | some f => f.blocks.flatMap fun b => b.insts.filterMap fun
      | .call rs g _ => some (g, rs.length)
      | _ => none
  | none => []

#guard names byrefX == names virtioX && names byrefA == names virtioX
#guard mainOk byrefX 3 18 && mainOk byrefA 3 18
#guard dataOf byrefX == [("scc_start_res", 16, some 64)] && dataOf byrefA == dataOf byrefX
#guard retCounts byrefX "wc_setup" ≠ [] && (retCounts byrefX "wc_setup").all (· == 0)
#guard (retCounts byrefA "wc_setup").all (· == 0)
#guard (mainF byrefX).map calls == some [("wc_setup", 18, none), ("wc_main", 8, some 0),
  ("scc_rt_exit_process", 1, none), ("scc_rt_abort", 1, some 6)]
#guard (mainF byrefA).map calls == (mainF byrefX).map calls
#guard (callRets byrefX).head? == some ("wc_setup", 0)
#guard mainStores byrefX == (List.range 8).map (fun i => (Int.ofNat (8 * i), true))
#guard mainStores byrefA == mainStores byrefX
-- by value (at most 6 words), no data item and setup returns its words
#guard dataOf rtlX == [] && (callRets rtlX).head? == some ("wc_setup", 6)

/-- `board_byref.w` with a block `again` of `setup`'s type, inserted before `main`, whose body
is `body`. -/
def byrefWith (body : String) : String :=
  let src := w_src% "Scc/Test/devpage/board_byref.w"
  let hdr := ((src.splitOn "def setup").getD 1 "").splitOn " =\n" |>.head!
  let parts := src.splitOn "def main"
  parts.head! ++ "def again" ++ hdr ++ " =\n" ++ body ++ "\ndef main" ++ parts[1]!

/-- info: "a device start: 'setup' returns 8 words (more than 6), so its result is passed by reference and only scc_rt_main may call it ('again' names it)" -/
#guard_msgs in
#eval refusal (low .x64 .raw (byrefWith "  tail setup(a)\n") (some "rtl8168"))

#guard refusal (low .arm .raw (byrefWith "  let r = setup(a)\n  ret r\n") (some "rtl8168")) ==
  refusal (low .x64 .raw (byrefWith "  tail setup(a)\n") (some "rtl8168"))

-- a raw collector: refused with a by-reference result holding trace words (scc refuses `--gc lvb`
-- with `--host raw` before the lowering; this is the lowering's own refusal)
/-- info: "--gc lvb: a device start whose setup result is passed by reference holds trace words in scc_start_res, which is no GC root" -/
#guard_msgs in
#eval match Frontend.run (w_src% "Scc/Test/devpage/board_byref.w") with
  | .ok c => match Lower.lowerCheckedLvb .on { arch := .x64, host := .raw } c (some "rtl8168") with
    | .ok _ => "accepted"
    | .error e => e
  | .error _ => "frontend error"
#guard (Lower.Raw.byRefTrace <$> (Frontend.run (w_src% "Scc/Test/devpage/board_byref.w")).toOption) == some true
#guard (Lower.Raw.byRefTrace <$> (Frontend.run (w_src% "Scc/Test/devpage/board_rtl8168.w")).toOption) == some false

/-! ## A binding start (start version 4, `Frontend.Entry.lines`)

`board_bind.w`: the RTL8168 package, one line at budgets 8 4. `scc_rt_main` checks version 4 and
`n_words = 18 + 1 + 2`, loads the line count at `64 + 8·18` (stop unless 1), then the slot and
line words (stop on 0), and passes them after the package (5 words) and the word 0: 8 words. -/

def bindX : Except String Program :=
  low .x64 .raw (w_src% "Scc/Test/devpage/board_bind.w") (some "rtl8168")

#guard (mainF bindX).map blkLoads ==
  some ([0, 8, 16] ++ (List.range 18).map (fun i => Int.ofNat (64 + 8 * i)) ++ [208, 216, 224])
#guard (mainF bindX).map (fun f => (branches f).map fun (e, _, v, _) => (e, v)) ==
  some [(true, 0), (false, 0x3154525453434353), (false, 4), (false, 21), (false, 1), (true, 0), (true, 0)]
#guard (mainF bindX).any fun f =>
  let stops := (branches f).map (·.2.2.2)
  stops.all (· == stops.head!) && blockInsts f stops.head! == [.call [] "scc_rt_abort" [.imm 6]]
#guard (mainF bindX).map calls == some [("wc_setup", 18, none), ("wc_main", 8, none),
  ("scc_rt_exit_process", 1, none), ("scc_rt_abort", 1, some 6)]
#guard rawOk bindX
-- `main` binds the handler by the kernel routine of slot 17 (4 words in, 2 out)
#guard match bindX with
  | .ok p => (p.funcs.find? (·.name == "wc_main")).any fun f => f.blocks.any fun b =>
      b.insts.any fun | .call rs "scc_rt_rebind" as => rs.length == 2 && as.length == 4 | _ => false
  | .error _ => false

-- refused: the virtio-net layout has no binding start; arm has no slot 17; `main` using `d`
#guard (refusal (low .x64 .raw (w_src% "Scc/Test/devpage/board_bind.w") (some "virtio-net"))).startsWith
  "a device start with --start virtio-net"
-- (arm: refused with every device-memory routine by `DevMem.check`, which scc runs first)
/-- info: "device memory (`Ptr dev`, `devNew`) is lowered for x86-64 only" -/
#guard_msgs in
#eval match Frontend.run (w_src% "Scc/Test/devpage/board_bind.w") with
  | .ok c => match Lower.lowerCheckedLvb .off { arch := .arm, host := .raw } c (some "rtl8168") with
    | .ok _ => "accepted"
    | .error e => e
  | .error _ => "frontend error"

/-- `board_bind.w` with `main`'s use of `d` added after its split. -/
def bindUseD : String :=
  (w_src% "Scc/Test/devpage/board_bind.w").replace "  let <l, g> = unpack pk\n"
    "  let u = unpark d\n  let <l, g> = unpack pk\n"

#guard (refusal (low .x64 .raw bindUseD (some "rtl8168"))).startsWith
  "a binding start's 'main' may not use its device thread id yet"

/-- info: "--gc lvb: a binding start (handler binding) passes main the runtime's line slots, which are no heap objects" -/
#guard_msgs in
#eval match Frontend.run (w_src% "Scc/Test/devpage/board_bind.w") with
  | .ok c => match Lower.lowerCheckedLvb .on { arch := .x64, host := .raw } c (some "rtl8168") with
    | .ok _ => "accepted"
    | .error e => e
  | .error _ => "frontend error"

end Scc.Test.BoardLower
