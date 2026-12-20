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

-- Refused: a line token in a device start's argument type (`boardChecks`; only the binding start
-- makes a `Line[l]`).
#guard ((entryVerdict "
device def nic(x : Int) : Unit =
  ret ()

def setup(a : (exists l. Line[l]) * Int) : Int * Int =
  let (g, z) = a
  let r = (z, z)
  ret r

def main(m : Int * ThreadId) : Int =
  let (c, d) = m
  ret c
").splitOn "holds a line token (`Line[l]`): only the binding start makes one").length > 1

-- The window handles (`devBadO`): the exclusive window is admitted in values, the shared window
-- refused; and `boardNoWin` (WeakCore's `noWin`) refuses each in a start argument type, at any
-- depth, and admits a line token.
#guard Frontend.devBadO (.winD (.var 0) (.lit 16) 3 true .w64) == none
#guard Frontend.devBadO (.swin (.var 0) (.lit 16) 3 false .w32) == some "a shared device window (`SWin[…]`)"
-- a window is refused in a memory cell and in a sum
#guard Frontend.tyBad (.ptr .own (.opq (.winD (.var 0) (.lit 16) 3 true .w64))) == some "a device handle in a memory cell"
#guard Frontend.tyBad (.ptr .pub (.prod .int (.opq (.winD (.var 0) (.lit 16) 3 true .w64)))) ==
  some "a device handle in a memory cell"
#guard Frontend.sumArmBad (.opq (.winD (.var 0) (.lit 16) 3 true .w64)) == some "a device window in a sum"
#guard Frontend.sumArmBad (.iex (.prod (.opq (.winD (.var 1) (.var 0) 12 false .w32)) (.intS (.var 0)))) ==
  some "a device window in a sum"
-- words: a window with its length is two words in values (`winPkg`), a piece three, a function
-- package 57, `k` packages 57k (the window start's argument, `TermStartP.pkgTy`)
#guard Frontend.words Frontend.boardCfgTy == some 2 && Frontend.words Frontend.boardPieceTy == some 3
#guard (List.range 4).all fun k => Frontend.words (Frontend.boardPkgTy k) == some (57 * k)
#guard (List.range 4).all fun k => Frontend.words (Frontend.boardPkgTy k) == Obj.valWords (Frontend.boardPkgTy k)
-- a coupled two-word package that is not a window with its length stays without a layout
#guard Frontend.words (.iex (.prod (.intS (.var 0)) (.intS (.var 0)))) == none
-- admitted in values: a shared register and a line token (handler binding)
#guard Frontend.devBadO (.sreg (.var 0) .w32 .ro) == none
#guard Frontend.devBadO (.line (.var 0)) == none
-- refused in a memory cell
#guard Frontend.tyBad (.ptr .pub (.opq (.line (.var 0)))) == some "a device handle in a memory cell"
#guard Frontend.devBad (.iex (.prod (.opq (.dev (.var 0))) (.opq (.winD (.var 0) (.lit 16) 3 true .w64)))) == none
#guard Frontend.devBad (.iex (.prod (.opq (.dev (.var 0))) (.opq (.swin (.var 0) (.lit 16) 3 true .w64)))) ==
  some "a shared device window (`SWin[…]`)"
#guard !Frontend.boardNoWin (.prod .int (.iex (.prod (.opq (.dev (.var 0))) (.opq (.winD (.var 0) (.lit 16) 3 true .w64)))))
#guard !Frontend.boardNoWin (.iex (.opq (.swin (.var 0) (.lit 16) 3 false .w32)))
#guard !Frontend.boardNoWin (.iex (.opq (.sreg (.var 0) .w32 .ro)))
#guard Frontend.boardNoWin (.iex (.opq (.line (.var 0))))
#guard Frontend.boardNoWin (.iex (.prod (.opq (.dev (.var 0))) (.opq (.regD (.var 0) .w32 .ro))))

/-! ## Sums (niche and wide tiers; `Scc.Lower.Sum`) -/

-- Niche and wide sums, `inl`/`inr` and `case` are in the fragment, both branches of `case`
-- checked (`exprDiags`); the `+` in a branch is found (`addSitesE` follows `case`).
/-- info: "accepted; + sites [w:unbounded]" -/
#guard_msgs in #eval verdict "
def f(s : Ptr pub Int + Unit) : Int =
  case s of
  | inl p =>
    let v = load p
    ret v
  | inr u =>
    let z = zero[Int]
    let w = z + 1
    ret w

def main(u : Unit) : Int =
  let k = 3
  let a = inl[Unit] k
  case a of
  | inl x =>
    ret x
  | inr y =>
    ret 0
"

-- A boxed sum (an arm of more than one word) is refused in a signature (`tyBad`).
/-- info: "t.w:2:1: error: a boxed sum (an arm of more than one word) is not in the accepted fragment (in the signature of 'f')" -/
#guard_msgs in #eval verdict "
def f(s : Int * Int + Unit) : Int =
  ret 0

def main(u : Unit) : Int =
  ret 0
"

-- A wide sum inline in a shared cell is refused (no 16-byte access yet), also when bound in a
-- `case` branch (`homogE` follows `case`).
/-- info: "t.w:9:5: error: the shared cell type `Int + Unit` holds a wide sum inline, which is not supported: a 16-byte single-copy-atomic access is not lowered yet (in 'main', binding 'p')" -/
#guard_msgs in #eval verdict "
def main(u : Unit) : Int =
  let z = zero[Int]
  let a = inl[Unit] z
  case a of
  | inl x =>
    let b = inl[Unit] x
    let c = new[Int + Unit] b
    let p = publish c
    ret 0
  | inr y =>
    ret 0
"

-- A niche sum of references is one word and may live in a shared cell.
/-- info: "accepted; + sites []" -/
#guard_msgs in #eval verdict "
def main(u : Unit) : Int =
  let z = zero[Int]
  let c = new[Int] z
  let p = publish c
  let s = inl[Unit] p
  let d = new[Ptr pub Int + Unit] s
  let dp = publish d
  ret 0
"

-- A zero value of a niche sum whose zero word is not 0 is refused (`zeroBad`): the zero arm of
-- `Ptr pub Int + Unit` is `Unit`, arm 1.  `Unit + Ptr pub Int` (zero arm 0) is accepted.
/-- info: "t.w:3:3: error: a zero value of a niche sum whose zero word is not 0 (its first payload-free arm is not its first arm) is not in the accepted fragment (in 'main', binding 'z')" -/
#guard_msgs in #eval verdict "
def main(u : Unit) : Int =
  let z = zero[Ptr pub Int + Unit]
  ret 0
"

/-- info: "accepted; + sites []" -/
#guard_msgs in #eval verdict "
def main(u : Unit) : Int =
  let z = zero[Unit + Ptr pub Int]
  ret 0
"

-- `zeroBad` looks through inline arrays as through products (WeakCore's checker already
-- refuses an array held by value in a zero value or a buffer slot, below, so this is a defence).
#guard (zeroBad (.array (.lit 2) (.sum (.ptr .pub .int) .unit))).isSome &&
  (zeroBad (.prod .int (.array (.lit 2) (.sum (.ptr .pub .int) .unit)))).isSome &&
  (zeroBad (.array (.lit 2) (.sum .unit (.ptr .pub .int)))).isNone

/-- info: "t.w:2:1: error: type error in 'main': z would hold an array by value (an array lives behind a Loc)" -/
#guard_msgs in #eval verdict "
def main(u : Unit) : Int =
  let z = zero[Array[2] (Ptr pub Int + Unit)]
  ret 0
"

-- … and in a binding's type that no signature or operation names (`sumE`, with a line): `inl` of
-- a two-word pair binds `(Int * Int) + Unit`.
/-- info: "t.w:5:3: error: a boxed sum (an arm of more than one word) is not in the accepted fragment (in 'main', binding 's')" -/
#guard_msgs in #eval verdict "
def main(u : Unit) : Int =
  let z = zero[Int]
  let pr = (z, z)
  let s = inl[Unit] pr
  ret 0
"

-- A niche sum of 256 arms is refused by the front end, in a binding's type (`sumE`) and in the
-- type an operation names (`tyBad`); 255 arms are accepted.
def unitsSrc : Nat → String
  | 0 => "Unit"
  | k + 1 => "Unit + " ++ unitsSrc k

/-- info: "t.w:3:3: error: a niche sum of 256 arms (at most 255) is not in the accepted fragment (in 'main', binding 'z')" -/
#guard_msgs in #eval verdict s!"
def main(u : Unit) : Int =
  let z = zero[{unitsSrc 255}]
  ret 0
"

/-- info: "accepted; + sites []" -/
#guard_msgs in #eval verdict s!"
def main(u : Unit) : Int =
  let z = zero[{unitsSrc 254}]
  ret 0
"

-- A 256-arm niche sum built by `inr` from a 255-arm one: its type appears in no signature or
-- operation, so the binding-type walk refuses it.
/-- info: "t.w:4:3: error: a niche sum of 256 arms (at most 255) is not in the accepted fragment (in 'main', binding 's')" -/
#guard_msgs in #eval verdict s!"
def main(u : Unit) : Int =
  let e = zero[{unitsSrc 254}]
  let s = inr[Unit] e
  ret 0
"

-- Nested sums are judged over WeakCore's flattened arms: the zero of `Unit + (Ptr + Unit)` is
-- arm 0 (word 0), and that of the wide `Int + (Ptr + Unit)` is tag 0 with a zero `Int`.
/-- info: "accepted; + sites []" -/
#guard_msgs in #eval verdict "
def main(u : Unit) : Int =
  let a = zero[Unit + (Ptr pub Int + Unit)]
  let b = zero[Int + (Ptr pub Int + Unit)]
  ret 0
"

/-! ## Handler binding's types and operations (WeakCore's binding start) -/

/-- A line's slot `Sl{r, l}` at budgets 16 5 (`TermStartL.slTy`), `r` = `.var i`, `l` = `.var j`. -/
def slotAt (i j : Nat) : CoreLang.Ty :=
  .ptr .pub (.prod (.word (.var i) Frontend.bindProto)
    (.prod (.ptr (.rgn (.var i)) (Frontend.bindHTy 16 5)) (.prod (.ptr .pub .tid) (.opq (.line (.var j))))))

/-- The line package at budgets 16 5 (`TermStartL.linePkgTy`). -/
def linePkgT : CoreLang.Ty := .iex (.prod (.iex (slotAt 0 1)) (.opq (.line (.var 0))))

-- the slot is one opaque word at any index variables; its parts stay refused elsewhere
#guard Frontend.slotTy (slotAt 0 1) && Frontend.slotTy (slotAt 2 5)
#guard Frontend.tyBad (slotAt 0 1) == none && Frontend.tyBad (slotAt 3 4) == none
#guard !Frontend.slotTy (.ptr .pub (.prod (.word (.var 0) Frontend.bindProto)
    (.prod (.ptr (.rgn (.var 1)) (Frontend.bindHTy 16 5)) (.prod (.ptr .pub .tid) (.opq (.line (.var 2)))))))
#guard Frontend.tyBad (.word (.var 0) Frontend.bindProto) == some "a protocol word"
-- the line package: two words in values, refused in a cell
#guard Frontend.linePkg linePkgT && Frontend.words linePkgT == some 2 && Frontend.tyBad linePkgT == none
#guard Frontend.tyBad (.ptr .own linePkgT) == some "a line's slot in a memory cell"
-- the handler package: two words in values, refused in a cell (also inside a product)
#guard Frontend.handlerPkg (Frontend.bindHTy 16 5) && Frontend.words (Frontend.bindHTy 16 5) == some 2
#guard Frontend.tyBad (Frontend.bindHTy 16 5) == none
#guard Frontend.tyBad (.ptr .pub (Frontend.bindHTy 16 5)) ==
  some "a two-word package of handler binding in a memory cell"
#guard Frontend.tyBad (.ptr .own (.prod .int (Frontend.bindHTy 8 4))) ==
  some "a two-word package of handler binding in a memory cell"
-- a read-only handler's package is not the slot's (WeakCore's slot spells `restricted F S`)
#guard !Frontend.handlerPkg (.tex { share := true, noOwn := true }
  (.prod (.code (.ptr .pub (.tvar 0)) .unit (.restricted 16 5 true)) (.ptr .pub (.tvar 0))))
-- code values: of restricted code only
#guard Frontend.tyBad (.code (.ptr .pub .int) .unit (.restricted 16 5 false)) == none
#guard Frontend.tyBad (.code (.ptr .pub .int) .unit .plain) == some "a code pointer type"

/-- A handler, its code value, the thread's own id and a shared register's type. -/
def handlerSrc : String := "
restricted[fuel 16, stack 5] def h(e : Ptr pub ThreadId) : Unit =
  let t = load e
  let u = unpark t
  ret ()

def mk(u : Unit) : Code(Ptr pub ThreadId, Unit; restricted 16 5) =
  let f = fnptr h
  ret f

def main(u : Unit) : Int =
  let me = current u
  let c = new[ThreadId] me
  let e = publish c
  let z = 0
  ret z
"

#guard (verdict handlerSrc).startsWith "accepted"

-- Refused: a code value of a block that is not restricted.
#guard ((verdict "
def g(u : Unit) : Unit =
  ret ()

def main(u : Unit) : Int =
  let f = fnptr g
  let z = 0
  ret z
").splitOn "`fnptr` of 'g', which is not a restricted declaration,").length > 1

/-! ## Copyable handles in cells (a handler's environment) -/

-- admitted in a cell: `Dev[d]` and `SReg[d, w, acc]`, alone or in an index package
#guard Frontend.tyBad (.ptr .pub (.opq (.sreg (.var 0) .w16 .rw))) == none
#guard Frontend.tyBad (.ptr .pub (.prod (.iex (.opq (.sreg (.var 0) .w16 .rw))) (.prod (.ptr .pub .int) .tid))) == none
#guard Frontend.tyBad (.ptr .own (.opq (.dev (.var 0)))) == none
-- refused: an affine register, a line token, a lent buffer's token, a window
#guard Frontend.tyBad (.ptr .pub (.opq (.regD (.var 0) .w16 .rw))) == some "a device handle in a memory cell"
#guard Frontend.tyBad (.ptr .own (.opq (.line (.var 0)))) == some "a device handle in a memory cell"
#guard Frontend.tyBad (.ptr .pub (.opq (.lent (.var 0) (.fix false .w64) (.var 1)))) == some "a device handle in a memory cell"
#guard Frontend.tyBad (.ptr .pub (.opq (.swin (.var 0) (.lit 16) 3 false .w32))) == some "a device handle in a memory cell"

/-! ## Lent buffers' tokens in own cells -/

/-- `Lent[d, U64, k]` at index variables `d = .var 0`, `k = .var 1`. -/
def lentT : CoreLang.Ty := .opq (.lent (.var 0) (.fix false .w64) (.var 1))

-- admitted: an own cell, an own buffer's slot, a pair in an own cell
#guard Frontend.tyBad (.ptr .own lentT) == none
#guard Frontend.tyBad (.refine (.loc .own (.array (.lit 16) lentT)) (.ini (.lit 0))) == none
#guard Frontend.tyBad (.ptr .own (.prod lentT (.fix false .w64))) == none
-- refused: a pub cell, a pub buffer, a pub reference inside an own cell, a device-memory cell
#guard Frontend.tyBad (.loc .pub (.array (.lit 16) lentT)) == some "a device handle in a memory cell"
#guard Frontend.tyBad (.ptr .own (.ptr .pub lentT)) == some "a device handle in a memory cell"
#guard Frontend.tyBad (.ptr .dev lentT) == some "a device handle in a memory cell"
-- other affine handles stay out of own cells
#guard Frontend.tyBad (.ptr .own (.opq (.line (.var 0)))) == some "a device handle in a memory cell"

/-- A ring of 16 lent buffers' tokens in an own buffer: lend, store the token at slot 3 by
`xchgAt`, take the old one out, take it back. -/
def lentRingSrc : String := "
def f{d, k}(a : Dev[d] * (Int[k] * {Loc own Array[16] Lent[d, U64, k] | ini >= 16})) : Unit =
  let (h, nr) = a
  let (n, ring) = nr
  let b = lnNew[d, U64] h n else ret ()
  let p = (h, b)
  let r = lend[d, U64, k] p
  let (t, w) = r
  let old = xchg ring[3] t
  let q = (old, n)
  let b2 = takeBack[d, U64, k] q
  ret ()

def main(u : Unit) : Int =
  ret 0
"

#guard (verdict lentRingSrc).startsWith "accepted"

-- Refused: a token cell made shared by `publish` (the published reference's binding type).
#guard ((verdict "
def f{d, k}(t : Lent[d, U64, k]) : Unit =
  let c = new[Lent[d, U64, k]] t
  let e = publish c
  ret ()

def main(u : Unit) : Int =
  ret 0
").splitOn "a device handle in a memory cell").length > 1

/-! ## The binding start (`Entry.lines`; WeakCore's `TermStartL`) -/

/-- WeakCore's binding start at budgets 8 4 with one line: a handler bound by `rebind` (accepted
by WeakCore's checker with every decidable `BoardOKL` field). -/
def bindSrc : String := "
device def nic(x : Int * ThreadId) : Unit =
  ret ()

def setup(a : Int) : Int * Int =
  let z = zero[Int]
  let r = (a, z)
  ret r

restricted[fuel 8, stack 4] def h(e : Ptr pub Int) : Unit =
  ret ()

def main(m : Int * (ThreadId * (exists l. (exists r. Ptr pub (Word[r, <0!, 1 ; 0->1, 1->0>] * (Ptr[r] (exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted 8 4) * Ptr pub E) * (Ptr pub ThreadId * Line[l])))) * Line[l]))) : Int =
  let (ca, dl) = m
  let (d, pk) = dl
  let <l, g> = unpack pk
  let (sp, ln) = g
  let <r, s> = unpack sp
  let z = zero[Int]
  let c0 = new[Int] z
  let e = publish c0
  let f = fnptr h
  let c = (f, e)
  let hp = pack c at [Int] : exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted 8 4) * Ptr pub E
  let sg = (s, ln)
  let a2 = (sg, hp)
  let res = rebind{r, l}(a2)
  ret z
"

#guard (run bindSrc).toOption.any (·.entry.lines == some (1, 8, 4))
#guard (run bindSrc).toOption.any (·.entry.arg == .board)
-- the compiled program holds the user's blocks only
#guard (run bindSrc).toOption.any fun c => (c.prog.map (·.name)) == ["setup", "h", "main"]

/-- Whether the frontend refuses `src` with a message containing `pat`. -/
def refusedWith (src pat : String) : Bool :=
  match run src with
  | .ok _ => false
  | .error ds => ds.any fun d => (d.msg.splitOn pat).length > 1

-- Refused: a user block with the name of one of the six routines.
#guard refusedWith (bindSrc ++ "
def lineRun(u : Unit) : Unit =
  ret ()
") "a block may not be named 'lineRun': the binding start supplies it"

-- Refused in every program: a block named `rebind` (the lowering's kernel routine), declared only or
-- also called; a block whose name merely starts with it is accepted.
#guard refusedWith "
def rebind(x : Int) : Int =
  ret x

def main(u : Unit) : Int =
  ret 0
" "a block may not be named 'rebind': it is handler binding's kernel routine"
#guard refusedWith "
def rebind(x : Int) : Int =
  ret x

def main(u : Unit) : Int =
  let z = 0
  let r = rebind(z)
  ret r
" "a block may not be named 'rebind': it is handler binding's kernel routine"
#guard (run "
def rebindX(x : Int) : Int =
  ret x

def main(u : Unit) : Int =
  let z = 0
  let r = rebindX(z)
  ret r
").toOption.isSome

-- Refused: a code value of the binding start's own handler `nop` (not compiled).
#guard refusedWith ((bindSrc.replace "let f = fnptr h" "let f = fnptr nop")) "'nop' is a routine of the binding start"

-- Refused: a binding start whose line budgets differ from the handler package's.
#guard !(run (bindSrc.replace "pack c at [Int] : exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted 8 4)"
    "pack c at [Int] : exists (E : {share, noOwn}). Code(Ptr pub E, Unit; restricted 8 5)")).toOption.isSome


/-! ## Handler binding and lending values: out of sums, slots out of cells, tokens out of type packages -/

/-- A type package `∃ α. Lent[d, U64, k] * α`. -/
def lentPkgT : CoreLang.Ty := .tex { share := true, noOwn := true } (.prod lentT (.tvar 0))

-- refused in a sum's arm until a sum layout of them is tested (`sumArmBad`), at any depth
#guard Frontend.tyBad (.sum (.code (.ptr .pub .int) .unit (.restricted 16 5 false)) .unit) ==
  some "a code value in a sum"
#guard Frontend.tyBad (.sum .unit (Frontend.bindHTy 16 5)) == some "a handler package in a sum"
#guard Frontend.tyBad (.sum (.prod .int (Frontend.bindHTy 8 4)) .unit) == some "a handler package in a sum"
#guard Frontend.tyBad (.sum linePkgT .unit) == some "a line package in a sum"
#guard Frontend.tyBad (.sum (slotAt 0 1) .unit) == some "a line's slot in a sum"
#guard Frontend.tyBad (.sum (.opq (.line (.var 0))) .unit) == some "a line token in a sum"
#guard Frontend.tyBad (.sum lentT .unit) == some "a lent buffer's token in a sum"
#guard Frontend.tyBad (.sum .unit (.sum (.prod .int lentT) .unit)) == some "a lent buffer's token in a sum"
#guard Frontend.tyBad (.ptr .own (.sum lentT .unit)) == some "a lent buffer's token in a sum"
-- binding types too, behind references (`sumBad`, `sumE`)
#guard Frontend.sumBad (.ptr .pub (.sum .unit (Frontend.bindHTy 16 5))) == some "a handler package in a sum"
#guard Frontend.sumBad (.prod .int (.sum lentT .unit)) == some "a lent buffer's token in a sum"
-- admitted: a sum of a reference to an own cell holding a token (the arm is the reference)
#guard Frontend.tyBad (.sum (.ptr .own lentT) .unit) == none
#guard Frontend.tyBad (.sum (.ptr .pub .int) .unit) == none

-- refused: a line's slot in a memory cell, own or pub, in a record or a buffer (`cellSlot`)
#guard Frontend.tyBad (.ptr .own (slotAt 0 1)) == some "a line's slot in a memory cell"
#guard Frontend.tyBad (.ptr .pub (slotAt 0 1)) == some "a line's slot in a memory cell"
#guard Frontend.tyBad (.ptr .own (.prod .int (slotAt 2 3))) == some "a line's slot in a memory cell"
#guard Frontend.tyBad (.refine (.loc .own (.array (.lit 4) (slotAt 0 1))) (.ini (.lit 0))) ==
  some "a line's slot in a memory cell"
#guard Frontend.devBad (.ptr .own (slotAt 0 1)) == some "a line's slot in a memory cell"

-- refused: a lent buffer's token inside a type package, in a value and in an own cell
#guard Frontend.tyBad lentPkgT == some "a device handle in an existential package"
#guard Frontend.devBad (.ptr .own lentPkgT) == some "a device handle in a memory cell"
#guard Frontend.tyBad (.ptr .own (.prod .int lentPkgT)) == some "a device handle in a memory cell"
#guard Frontend.devBad (.refine (.loc .own (.array (.lit 4) lentPkgT)) (.ini (.lit 0))) ==
  some "a device handle in a memory cell"

/-! ## Windows: the four exclusive operations, and the binding start with window packages -/

/-- The exclusive window operations, admitted in a plain block (the program is not a start). -/
def winOpsSrc : String := "def rd{d, a}(x : (Win[d, a, align 3, ro, 64] * Int[a]) * U64) : U32 + Unit =
  let r = winReadAtD[d, a, 3, ro, 64, 32, ro, plain] x
  let (wb, fv) = r
  let (f, v) = fv
  if f = 0 then
    let u = inr[U32] ()
    ret u
  else
    let u = inl[Unit] v
    ret u

def sd{d, a}(q : (Win[d, a, align 12, ro, 32] * Int[a]) * U64) : Unit =
  let r = winSplitD[d, a, 12, ro, 32, 2] q
  ret ()

def sp{d}(w : Win[d, 16, align 3, rw, 64]) : Unit =
  let p = (w, 8)
  let t = winSplit[d, 8, 8, 3, rw, 64] p
  let (h, tl) = t
  let r = winReg[d, 8, 3, rw, 64, 32, rw] h
  ret ()

def main(u : Unit) : Int =
  ret 0
"
#guard (run winOpsSrc).isOk
-- refused: the share (the shared forms are a later step), a window in a memory cell
#guard refusedWith (winOpsSrc ++ "
def sh{d}(a : Win[d, 16, align 3, rw, 64]) : Unit =
  let p = (a, 16)
  let s = winShare[d, 16, 3, rw, 64] p
  ret ()
") "an extern call is not in the accepted fragment (in 'sh'"
#guard refusedWith (winOpsSrc ++ "
def cell{d}(a : Win[d, 16, align 3, rw, 64]) : Unit =
  let c = new[Win[d, 16, align 3, rw, 64]] a
  ret ()
") "memory cell"
-- a window as a thread's argument: `spawn` refuses it (its argument must be copyable), `spawnI`
-- (own-free arguments) passes it on, as WeakCore's check does: the window is affine, so the
-- spawner gives it up, and it is one scalar word among the thread's argument words
#guard refusedWith "def t(w : exists d. Win[d, 16, align 3, rw, 64]) : Unit =
  ret ()

def sp(w : exists d. Win[d, 16, align 3, rw, 64]) : Unit =
  let x = spawn{t}(w)
  ret ()

def main(u : Unit) : Int =
  ret 0
" "spawn: the argument must be copyable"
#guard (run "def t{d}(w : Win[d, 16, align 3, rw, 64]) : Unit =
  ret ()

def sp{d}(w : Win[d, 16, align 3, rw, 64]) : Unit =
  let x = spawnI t{d}(w) : Win[d, 16, align 3, rw, 64]
  ret ()

def main(u : Unit) : Int =
  ret 0
").isOk
#guard (run "def t(w : exists d. Win[d, 16, align 3, rw, 64]) : Unit =
  ret ()

def sp(w : exists d. Win[d, 16, align 3, rw, 64]) : Unit =
  let x = spawnI t(w) : exists d. Win[d, 16, align 3, rw, 64]
  ret ()

def main(u : Unit) : Int =
  ret 0
").isOk

/-- A binding start with `k` function packages and one line at budgets 8 4 (WeakCore's
`TermStartLP.BoardOKLP` at `nFn = k`): `setup` drops the packages, `main` takes the line package. -/
def winStartSrc (k : Nat) (devTy : String := "Int * ThreadId") (l : String := "Unit") : String :=
  s!"device def dev(x : {devTy}) : Unit =\n  ret ()\n\n" ++
  s!"def setup(a : {l} * ({Syntax.showType (Frontend.boardPkgTy k)})) : Unit * Int =\n" ++
  "  let (l, q) = a\n  let z = 0\n  let u = ()\n  let r = (u, z)\n  ret r\n\n" ++
  s!"def main(m : Unit * (ThreadId * ({Syntax.showType (Frontend.bindLinePkgTy 8 4)}))) : Int =\n" ++
  "  let z = 0\n  ret z\n"

#guard [1, 2].all fun k => Frontend.boardPkgCount (.prod .unit (Frontend.boardPkgTy k)) == some k
#guard Frontend.boardPkgCount (.prod .unit .int) == none && Frontend.boardPkgCount (Frontend.boardPkgTy 1) == none
#guard [1, 2].all fun k => Frontend.boardPkgArgOK k (.prod .unit (Frontend.boardPkgTy k))
#guard !Frontend.boardPkgArgOK 1 (.prod .unit (Frontend.boardPkgTy 2))
-- the witnesses: one and two function packages pass the whole front end, as binding starts
#guard [1, 2].all fun k => (run (winStartSrc k)).toOption.any fun c => c.entry.lines == some (1, 8, 4)
-- the two-package witness passes `bindChecksP` at `nFn = 2` directly, and fails it at `nFn = 1`
#guard match Syntax.parseProg (winStartSrc 2) with
  | .ok p => Frontend.bindChecksP p "dev" (.prod .int .tid) (.prod .unit (Frontend.boardPkgTy 2)) 2 1 8 4 == [] &&
      Frontend.bindChecksP p "dev" (.prod .int .tid) (.prod .unit (Frontend.boardPkgTy 2)) 1 1 8 4 != []
  | .error _ => false
-- refused: a window in the device's argument type (`pkgDev`), in the non-PCI part (`pkg`)
#guard refusedWith (winStartSrc 2 (devTy := "(exists d. Win[d, 8, align 3, rw, 64]) * ThreadId"))
  "the window start's device argument type holds a window"
#guard refusedWith (winStartSrc 2 (l := "(exists d. Win[d, 8, align 3, rw, 64])"))
  "is not a window-free part beside exactly the packages of 2 function(s)"
-- a device start without lines refuses window packages (`boardChecks`' `noWinArg`)
#guard refusedWith ("device def dev(x : Int * ThreadId) : Unit =\n  ret ()\n\n" ++
  s!"def setup(a : Unit * ({Syntax.showType (Frontend.boardPkgTy 1)})) : Unit * Int =\n" ++
  "  let (l, q) = a\n  let z = 0\n  let u = ()\n  let r = (u, z)\n  ret r\n\n" ++
  "def main(m : Unit * ThreadId) : Int =\n  let z = 0\n  ret z\n") "window"

end Scc.Test
