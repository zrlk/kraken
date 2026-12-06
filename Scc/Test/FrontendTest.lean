import Scc.Frontend
import Scc.Lower.Program

/-!
# Tests of the scc frontend and lowering

Elaboration-time checks of the fragment check, the `Int` addition analysis
and the lowering of small programs.  The end-to-end tests (compile, assemble,
run) are `Scc/Test/run.sh`.
-/

namespace Scc.Test
open Scc.Frontend

/-- The frontend's verdict on a source text, as text. -/
def verdict (src : String) : String :=
  match run src with
  | .ok c =>
      let adds := c.adds.map fun s => s!"{s.x}:{if s.boundable then "boundable" else "unbounded"}"
      s!"accepted; + sites {adds}"
  | .error ds => "; ".intercalate (ds.map (·.render "t.w"))

/-- An array index bounded by the array's length: the `+` is boundable by
index facts (and still keeps its check, below). -/
def boundedSrc : String := "
def step{i, d}(a : {Loc pub Array[i+1+d] LanesU8 | ini >= i+1+d} * Int[i]) : Int =
  let (s, iv) = a
  let j = iv + 1
  ret j

def main(u : Unit) : Int =
  let x = 3
  let y = x + 4
  ret y
"

/-- info: "accepted; + sites [j:boundable, y:unbounded]" -/
#guard_msgs in #eval verdict boundedSrc

/-- info: "t.w:3:3: error: `bits msb16` is not in the accepted fragment (in 'main', binding 'v')" -/
#guard_msgs in #eval verdict "
def main(u : Unit) : Int =
  let v = bits msb16 1 2
  ret 0
"

-- Nullable references in own and pub modes are accepted, `null` and `ifnull` with them; the
-- `+` sites in both branches of an `ifnull` are found (`addSitesE`).
/-- info: "accepted; + sites [k:unbounded, b:unbounded]" -/
#guard_msgs in #eval verdict "
def f(a : Ptr? pub Int) : Int =
  ifnull a then
    let k = 1 + 2
    ret k
  else y =>
    let v = load y
    let b = v + 1
    ret b

def g(a : Ptr? own Int) : Int =
  ifnull a then
    ret 0
  else y =>
    let v = load y
    ret v

def main(u : Unit) : Int =
  let n = null : Ptr? pub Int
  let r = f(n)
  let m = null : Ptr? own Int
  let s = g(m)
  ret r
"

/-- info: "t.w:2:1: error: a region mode is not in the accepted fragment (in the signature of 'f')" -/
#guard_msgs in #eval verdict "
def f{r}(a : Ptr? [r] Int) : Int =
  ret 0

def main(u : Unit) : Int =
  ret 0
"

/-- info: "t.w:3:3: error: a region mode is not in the accepted fragment (in 'f', binding 'z')" -/
#guard_msgs in #eval verdict "
def f{r}(u : Unit) : Int =
  let z = null : Ptr? [r] Int
  ret 0

def main(u : Unit) : Int =
  ret 0
"

-- Device memory (WeakCore's mode `dev`) and its creation (`devNew`) are admitted by the frontend;
-- the lowering refuses them except on `--host raw`, x86-64 (`Scc.Lower.DevMem`).
/-- info: "accepted; + sites []" -/
#guard_msgs in #eval verdict "
def f(p : Ptr dev U32) : Int =
  ret 0

def main(u : Unit) : Int =
  ret 0
"

/-- info: "accepted; + sites []" -/
#guard_msgs in #eval verdict "
def f{d}(h : Dev[d]) : Int =
  let q = devNew[U32] h
  ret 0

def main(u : Unit) : Int =
  ret 0
"

-- WeakCore's checker refuses a device-memory array (`Ty.devMemCellOK`).
/-- info: "t.w:2:1: error: type error in 'f': devNew: device memory holds only 8/16/32/64-bit integer cells and records of them" -/
#guard_msgs in #eval verdict "
def f{d}(h : Dev[d]) : Int =
  let q = devNew[Array[4] U32] h
  ret 0

def main(u : Unit) : Int =
  ret 0
"

/-- info: "t.w:3:3: error: a device handle in a memory cell is not in the accepted fragment (in 'f', binding 'z')" -/
#guard_msgs in #eval verdict "
def f{d}(u : Unit) : Int =
  let z = null : Ptr? pub Reg[d, 32, ro]
  ret 0

def main(u : Unit) : Int =
  ret 0
"

-- A device handle bound inside an `ifnull` branch is found (`devE` follows both branches).
/-- info: "t.w:7:5: error: a device handle in a memory cell is not in the accepted fragment (in 'keep', binding 'p')" -/
#guard_msgs in #eval verdict "
def keep{d}(a : Ptr? pub Int * Reg[d, 32, ro]) : Int =
  let (o, r) = a
  ifnull o then
    ret 0
  else y =>
    let p = new[Reg[d, 32, ro]] r
    ret 0

def main(u : Unit) : Int =
  ret 0
"

-- A shared cell holding a locative inline, bound inside either branch of an `ifnull`, is found
-- (`homogE` follows both branches).
/-- info: "t.w:13:5: error: the shared cell type `Loc pub Ptr pub Int` holds a locative inline, which is not supported: its base and offset words live in different regions and a racing access could tear them (in 'main', binding 'ep')" -/
#guard_msgs in #eval verdict "
def main(u : Unit) : Int =
  let n = null : Ptr? pub Int
  ifnull n then
    let z = zero[Int]
    let c = new[Int] z
    let p = publish c
    let q = (p, 1)
    let d = new[Ptr pub Int * Int[1]] q
    let dp = publish d
    let l = fld 0 dp
    let e = new[Loc pub Ptr pub Int] l
    let ep = publish e
    ret 0
  else y =>
    ret 1
"

/-- info: "t.w:15:5: error: the shared cell type `Loc pub Ptr pub Int` holds a locative inline, which is not supported: its base and offset words live in different regions and a racing access could tear them (in 'main', binding 'ep')" -/
#guard_msgs in #eval verdict "
def main(u : Unit) : Int =
  let n = null : Ptr? pub Int
  ifnull n then
    ret 1
  else y =>
    let z = zero[Int]
    let c = new[Int] z
    let p = publish c
    let q = (p, 1)
    let d = new[Ptr pub Int * Int[1]] q
    let dp = publish d
    let l = fld 0 dp
    let e = new[Loc pub Ptr pub Int] l
    let ep = publish e
    ret 0
"

/-- info: "t.w:3:3: error: spawn: unknown block 'nobody'" -/
#guard_msgs in #eval verdict "
def main(u : Unit) : Int =
  let t = spawn{nobody}(u)
  ret 0
"

/-- The IR function names of a lowered program. -/
def funcNames (src : String) : List String :=
  match run src with
  | .ok c => match Lower.lowerProgram {} c with
    | .ok p => p.funcs.map (·.name)
    | .error e => [s!"lowering error: {e}"]
  | .error _ => ["rejected"]

/--
info: ["scc_rt_start", "scc_rt_main", "scc_rt_alloc", "scc_rt_alloc_tcb", "scc_rt_thread_reserve", "scc_rt_thread_init",
 "scc_rt_stack_take", "scc_rt_stack_release", "scc_rt_grow", "scc_rt_print", "scc_rt_park", "scc_rt_unpark",
 "scc_rt_abort", "scc_rt_abort_overflow", "scc_rt_abort_heap", "scc_rt_abort_stack", "scc_rt_abort_write",
 "scc_rt_abort_threads", "wc_main"]
-/
#guard_msgs in #eval funcNames "
def main(u : Unit) : Int =
  ret 0
"

/-- The lowered body of a block: its instructions and terminators, one block per line. -/
def lowered (src fn : String) : List String :=
  match run src with
  | .ok c => match Lower.lowerProgram {} c with
    | .ok p => match p.funcs.find? (·.name == Lower.Names.user fn) with
      | some f => f.blocks.map fun b => s!"{b.label}: {b.insts.length} insts; {repr b.term}"
      | none => ["no such function"]
    | .error e => [s!"lowering error: {e}"]
  | .error _ => ["rejected"]

-- An unsigned fixed-width division is one IR division (no sign extension, no mask).
/-- info: ["entry: 1 insts; Scc.IR.Term.ret [Scc.IR.Operand.reg \"t%0\"]"] -/
#guard_msgs in #eval lowered "
def main(u : Unit) : Int =
  let a = cvt U64 7
  let b = cvt U64 0
  let q = fop div a b
  let r = toInt q
  ret r
" "main"

/-- The checked additions (`Inst.addChk`) in the lowering of block `fn`. -/
def addChks (src fn : String) : Nat :=
  match run src with
  | .ok c => match Lower.lowerProgram {} c with
    | .ok p => match p.funcs.find? (·.name == Lower.Names.user fn) with
      | some f => (f.blocks.flatMap (·.insts)).countP fun | .addChk .. => true | _ => false
      | none => 0
    | .error _ => 0
  | .error _ => 0

-- Index arithmetic keeps its overflow check even where index facts bound it
-- (hello-world's `printL` has the same `iv + 1` shape).
/-- info: (1, 1) -/
#guard_msgs in #eval (addChks boundedSrc "step", addChks boundedSrc "main")

-- A buffer of a literal length is rejected when a region would take 4 GiB
-- (`2^29` one-word elements, `8·2^29 = 2^32` bytes); one element fewer is
-- accepted (the allocator's `2^lenBits` bound aborts it at run time).
/-- info: "t.w:3:3: error: the buffer of 536870912 elements would take 4 GiB or more in a region, beyond the 32-bit byte offsets of its locatives (in 'main', binding 'b')" -/
#guard_msgs in #eval verdict "
def main(u : Unit) : Int =
  let b = newBuf[Int] 536870912
  ret 0
"
/-- info: "accepted; + sites []" -/
#guard_msgs in #eval verdict "
def main(u : Unit) : Int =
  let b = newBuf[Int] 536870911
  ret 0
"

-- Index literals in the types an operation names are checked too.
/-- info: "t.w:3:3: error: the index literal 18446744073709551616 does not fit in 64 bits (in 'main', binding 'z')" -/
#guard_msgs in #eval verdict "
def main(u : Unit) : Int =
  let z = newBuf[Int[18446744073709551616]] 1
  ret 0
"

/-- The lowering's verdict on an arena of `bytes` bytes, for a trivial program. -/
def arenaVerdict (bytes : Nat) : String :=
  match run "
def main(u : Unit) : Int =
  ret 0
" with
  | .ok c => match Lower.lowerProgram { layout := { heapBytes := bytes } } c with
    | .ok _ => "lowered"
    | .error m => m
  | .error _ => "rejected by the frontend"

-- The arena must stay below 4 GiB, so that no object region outgrows the
-- 32-bit offsets.
/-- info: ("lowered", "the heap arena of 4294967296 bytes is 4 GiB or more: locative offsets are 32-bit byte offsets") -/
#guard_msgs in #eval (arenaVerdict (2 ^ 32 - 16), arenaVerdict (2 ^ 32))

-- `scc --code` refuses a buffer of zero-word elements (the heap counter
-- counts source units); the compiler accepts it.
#guard (codeDiags "def main(u : Unit) : Int =\n  let b = newBuf[Unit] 3\n  ret 0\n"
  (match parse "def main(u : Unit) : Int =\n  let b = newBuf[Unit] 3\n  ret 0\n" with | .ok p => p | .error _ => [])).map (·.msg) ==
  ["a buffer of zero-word elements is outside the certified fragment of the code check (in 'main', binding 'b')"]

-- ... also inside an `ifnull` branch (`zeroBufs` follows both branches).
def zeroBufNullSrc : String :=
  "def main(u : Unit) : Int =\n  let n = null : Ptr? pub Int\n  ifnull n then\n    let b = newBuf[Unit] 3\n    ret 0\n  else y =>\n    ret 1\n"
#guard (codeDiags zeroBufNullSrc (match parse zeroBufNullSrc with | .ok p => p | .error _ => [])).map (·.msg) ==
  ["a buffer of zero-word elements is outside the certified fragment of the code check (in 'main', binding 'b')"]

-- Restricted declarations are accepted (`Scc.Lower.Restricted` lowers them); WeakCore's checker
-- (`typecheck`) refuses one that breaks its rules, here a call of a plain function.
/-- info: "accepted; + sites [y:unbounded]" -/
#guard_msgs in #eval verdict "
restricted[fuel 16, stack 4] def add3(x : Int) : Int =
  let t = 3
  let y = x + t
  ret y

def main(u : Unit) : Int =
  let z = 39
  let r = add3(z)
  ret r
"
/-- info: "t.w: error: type error in 'g': g: a restricted function may call only restricted functions" -/
#guard_msgs in #eval verdict "
def f(x : Int) : Int =
  let t = 3
  ret t

restricted[fuel 16, stack 4] def g(x : Int) : Int =
  let r = f(x)
  ret r

def main(u : Unit) : Int =
  let z = 39
  let r = g(z)
  ret r
"

/-! ## Device starts (`EntryArg.board`) -/

/-- The entry point's classification of a source text, or its diagnostics. -/
def entryVerdict (src : String) : String :=
  match run src with
  | .ok c => s!"{repr c.entry.arg}"
  | .error ds => "; ".intercalate (ds.map (·.render "t.w"))

/-- A device start: `setup` on an `Int` start argument, one device declaration, `main` on
`(ca, d)`. -/
def boardSrc (extra : String := "") (devTy : String := "Int") : String := s!"
device def nic(x : {devTy}) : Unit =
  ret ()

def setup(a : Int) : Int * Int =
  let r = (a, a)
  ret r

def main(m : Int * ThreadId) : Int =
  let (c, d) = m
  ret c
{extra}"

/-- info: "Scc.Frontend.EntryArg.board" -/
#guard_msgs in #eval entryVerdict (boardSrc)

-- A start argument of device packages (`exists d.`, one `Dev[d]` each): an index package with
-- device handles is in the fragment (`devBad`), and `DevPkgOK` holds.
/-- info: "Scc.Frontend.EntryArg.board" -/
#guard_msgs in #eval entryVerdict "
device def nic(x : Int) : Unit =
  ret ()

def setup(a : exists d. Dev[d] * Reg[d, 32, ro] * Reg[d, 32, rw]) : (exists d. Dev[d] * Reg[d, 32, ro] * Reg[d, 32, rw]) * Int =
  let z = 0
  let r = (a, z)
  ret r

def main(m : (exists d. Dev[d] * Reg[d, 32, ro] * Reg[d, 32, rw]) * ThreadId) : Int =
  let z = 0
  ret z
"

-- The same program without a device declaration is classified as before device starts: the
-- block `setup` does not start `main`.
/-- info: "t.w:6:1: error: 'main(a : S * ThreadId)' needs a setup block 'rodata(u : Unit) : S'" -/
#guard_msgs in #eval entryVerdict "
def setup(a : Int) : Int * Int =
  let r = (a, a)
  ret r

def main(m : Int * ThreadId) : Int =
  let (c, d) = m
  ret c
"
-- `entryOf` without `dev` ignores `setup`.
#guard (match parse (boardSrc) with
  | .ok p => ((entryOf "" (p.filter (·.kind != .device))).toOption.map (·.arg),
              (entryOf "" (p.filter (·.kind != .device)) true).toOption.map (·.arg))
  | .error _ => (none, none)) == (none, some .board)

-- With a device declaration, a `rodata` start without `setup` stays a `rodata` start.
/-- info: "Scc.Frontend.EntryArg.setupTid" -/
#guard_msgs in #eval entryVerdict "
device def nic(x : Int) : Unit =
  ret ()

def rodata(u : Unit) : Int =
  let z = 7
  ret z

def main(m : Int * ThreadId) : Int =
  let (c, d) = m
  ret c
"

-- Refused: `setup` and `rodata` together.
/-- info: "t.w:9:1: error: a device start's block 'setup' and a setup block 'rodata' cannot both start 'main'" -/
#guard_msgs in #eval entryVerdict (boardSrc "
def rodata(u : Unit) : Int =
  let z = 7
  ret z
")

-- Refused: two device declarations.
/-- info: "t.w:9:1: error: a device start needs exactly one device declaration (found 2: nic, nic2)" -/
#guard_msgs in #eval entryVerdict (boardSrc "
device def nic2(x : Int) : Unit =
  ret ()
")

-- Refused: the device declaration's argument type is not `setup`'s `DA`.
/-- info: "t.w:5:1: error: the device start (setup(a), spawn of 'nic', main(ca, d)) does not check: spawn: the argument does not have the stated type; t.w:5:1: error: the device start (setup(a), spawn of 'nic', main(ca, d)) does not check (`checkW`): spawn: the argument does not have the stated type" -/
#guard_msgs in #eval entryVerdict (boardSrc (devTy := "Unit"))

-- Refused: a start package with two `Dev[d]` (`DevPkgOK`).
/-- info: "t.w:5:1: error: the device start's argument type is not a list of device packages (each `exists d.` holds exactly one `Dev[d]` and uses `d` only as the whole index of its handles; no `Bus[d]`)" -/
#guard_msgs in #eval entryVerdict "
device def nic(x : Int) : Unit =
  ret ()

def setup(a : exists d. Dev[d] * Dev[d] * Reg[d, 32, ro]) : Int * Int =
  let z = 0
  let r = (z, z)
  ret r

def main(m : Int * ThreadId) : Int =
  let (c, d) = m
  ret c
"

-- Refused: a device handle package behind a reference.
/-- info: "t.w:2:1: error: a device handle in a memory cell is not in the accepted fragment (in the signature of 'peek')" -/
#guard_msgs in #eval verdict "
def peek(a : Ptr own (exists d. Dev[d] * Reg[d, 32, ro])) : Int =
  let z = 0
  ret z

def main(u : Unit) : Int =
  let z = 0
  ret z
"

-- Refused: a line token in a device start's argument type (`devBadO`; WeakCore's `Line[l]`).
/-- info: "t.w:5:1: error: a line token (`Line[l]`) is not in the accepted fragment (in the signature of 'setup')" -/
#guard_msgs in #eval entryVerdict "
device def nic(x : Int) : Unit =
  ret ()

def setup(a : (exists l. Line[l]) * Int) : Int * Int =
  let (g, z) = a
  let r = (z, z)
  ret r

def main(m : Int * ThreadId) : Int =
  let (c, d) = m
  ret c
"

-- Refused: the window handles (`devBadO`). This release's core parser reads no window text, so
-- these are checked on the types; and `boardNoWin` (WeakCore's `noWinArg`) refuses each in a
-- start argument type, at any depth, and admits a line token.
#guard Frontend.devBadO (.winD (.var 0) (.lit 16) 3 true .w64) == some "a device window (`Win[…]`)"
#guard Frontend.devBadO (.swin (.var 0) (.lit 16) 3 false .w32) == some "a shared device window (`SWin[…]`)"
#guard Frontend.devBadO (.sreg (.var 0) .w32 .ro) == some "a shared register (`SReg[…]`)"
#guard Frontend.devBadO (.line (.var 0)) == some "a line token (`Line[l]`)"
#guard Frontend.devBad (.iex (.prod (.opq (.dev (.var 0))) (.opq (.winD (.var 0) (.lit 16) 3 true .w64)))) ==
  some "a device window (`Win[…]`)"
#guard !Frontend.boardNoWin (.prod .int (.iex (.prod (.opq (.dev (.var 0))) (.opq (.winD (.var 0) (.lit 16) 3 true .w64)))))
#guard !Frontend.boardNoWin (.iex (.opq (.swin (.var 0) (.lit 16) 3 false .w32)))
#guard !Frontend.boardNoWin (.iex (.opq (.sreg (.var 0) .w32 .ro)))
#guard Frontend.boardNoWin (.iex (.opq (.line (.var 0))))
#guard Frontend.boardNoWin (.iex (.prod (.opq (.dev (.var 0))) (.opq (.regD (.var 0) .w32 .ro))))

end Scc.Test
