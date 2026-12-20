import Scc.Lower.LvbProgram
import WeakCore.TermStartP

/-!
# Tests of the window lowering (uncertified)

The window operations (`Scc.Lower.lowerOp`'s `winSplit`, `winReg`, `winShare`, `winSplitD`,
`winReadAtD`, `winReadS`), the window start layouts (`Runtime.startFnPkg`, `--start fnpkg` and
`--start fnpkg2`), and the start argument by reference (`lowerDeclMarksRef`,
`Runtime.boardMainF`). The blocks here are read by WeakCore's core parser and lowered one by one
(`Lower.lowerDecl`), and the start pieces are called directly, so the lowering is tested apart
from the front end's checks (which admit window starts, `bindChecksP`, and the exclusive window
operations; see `FrontendTest`).

* The restated package types are WeakCore's (`TermStartP.pieceTy`, `cfgTy`, `fnPkgTy`, `pkgTy k`),
  and the window starts' types pass `TermStartP.pkgArgOK`.
* A checked read makes exactly one device access, on the bounds check's success path, through
  the check's address register; its failure path makes none and gives flag 0 and value 0. A
  run-time split makes no access; its failure path gives split point 0, the base and the whole
  length. The check blocks have no abort edge (`Device.noAbort`), and every lowered block passes
  the device rules (`Device.checkFunc`).
* Window operations are refused off `--host raw` x86-64 (`DevMem.check`).
* A `setup` of more than `maxArgs` words (40, 57, 114) takes its argument by reference: one
  parameter, from which its entry loads every word in order; by value it is refused.
* `scc_rt_main` of a binding start passes `blk + 64` to such a `setup`, checks the version and
  `n_words` = n + 1 + 2L, also with no line (the count word is there and is checked to be 0).
* The window starts' layouts are offered (`--start fnpkg`, `fnpkg2`): the configuration window has
  its two-word layout, a package 57 words, and a window start's `setup` takes its argument by
  reference.
-/

namespace Scc.Test.WindowLower

open Scc.IR CoreLang CoreTerm

/-! ## The package types are WeakCore's -/

#guard Lower.Runtime.pieceTy == TermStartP.pieceTy
#guard Lower.Runtime.cfgTy == TermStartP.cfgTy
#guard Lower.Runtime.fnPkgTy == TermStartP.fnPkgTy
#guard (List.range 4).all fun k => Lower.Runtime.pkgTy k == TermStartP.pkgTy k
#guard [1, 2].all fun k => TermStartP.pkgArgOK k (.prod .unit (Lower.Runtime.pkgTy k))
#guard Lower.Runtime.startFnPkg1.words == 57 && Lower.Runtime.startFnPkg2.words == 114

/-! ## The window operations -/

/-- Blocks using every window operation: a checked read, a run-time split, a static split and a
register carve, a share and a shared read. -/
def winSrc : String := "def rd{d, a}(x : (Win[d, a, align 3, ro, 64] * Int[a]) * U64) : U32 =
  let r = winReadAtD[d, a, 3, ro, 64, 32, ro, plain] x
  let (wb, fv) = r
  let (f, v) = fv
  ret v

def sd{d, a}(q : (Win[d, a, align 12, ro, 32] * Int[a]) * U64) : Unit =
  let r = winSplitD[d, a, 12, ro, 32, 2] q
  ret ()

def sp{d}(w : Win[d, 16, align 3, rw, 64]) : Unit =
  let p = (w, 8)
  let t = winSplit[d, 8, 8, 3, rw, 64] p
  let (h, tl) = t
  let r = winReg[d, 8, 3, rw, 64, 32, rw] h
  ret ()

def sr{d}(a : Win[d, 16, align 3, rw, 64] * U64) : U32 =
  let (w, o) = a
  let p = (w, 16)
  let s = winShare[d, 16, 3, rw, 64] p
  let (sw, n) = s
  let q1 = (sw, n)
  let q = (q1, o)
  let r1 = winReadS[d, 16, 3, rw, 64, 32, ro, plain] q
  let (f, v) = r1
  ret v"

def winProg : Prog := match Syntax.parseProg winSrc with
  | .ok p => p
  | .error _ => []

#guard winProg.length == 4

/-- The lowered blocks, by name. -/
def lowered : Except String (List Func) := winProg.mapM fun d => Lower.lowerDecl winProg [] d

def fn (n : String) : Option Func :=
  match lowered with
  | .ok fs => fs.find? (·.name == Lower.Names.user n)
  | .error _ => none

/-- The device accesses of `f`: (block label, is a load, width). -/
def devAccesses (f : Func) : List (Label × Bool × Width) :=
  f.blocks.flatMap fun b => b.insts.filterMap fun
    | .load _ w _ a => if f.devRegs.contains a.base then some (b.label, true, w) else none
    | .store _ w a _ => if f.devRegs.contains a.base then some (b.label, false, w) else none
    | _ => none

def blockOf (f : Func) (pre : String) : Option Block := f.blocks.find? (·.label.startsWith pre)

#guard lowered.isOk
-- every lowered block passes the device rules
#guard match lowered with | .ok fs => fs.all fun f => (Lower.Device.checkFunc f).isOk | .error _ => false
-- a checked read: one 32-bit device load, in the success block only, through the check's address
#guard (fn "rd").any fun f => (devAccesses f).map (fun (l, ld, w) => (l.startsWith "rdok", ld, w)) == [(true, true, .w32)]
#guard (fn "rd").any fun f => f.devRegs.length == 1
-- its failure block: flag and value 0, no access
#guard (fn "rd").any fun f => (blockOf f "rdfail").any fun b =>
  b.insts.length == 2 && b.insts.all (fun | .mov _ (.imm 0) => true | _ => false)
-- the check (length, offset, alignment, address) has no abort edge and branches to the failure block
#guard (fn "rd").any fun f =>
  let chk := f.blocks.filter fun b => b.label.startsWith "rd" && !b.label.startsWith "rdok" &&
    !b.label.startsWith "rdfail" && !b.label.startsWith "rdjoin"
  chk.length == 4 && Lower.Device.noAbort chk
-- a run-time split: no device access; failure gives split point 0, the base and the whole length
#guard (fn "sd").any fun f => devAccesses f == [] && f.devRegs == []
#guard (fn "sd").any fun f => (blockOf f "splitfail").any fun b => b.insts.length == 3 &&
  (b.insts.headD (.mov "" (.imm 1)) matches .mov _ (.imm 0))
-- a static split and a carve: address arithmetic only
#guard (fn "sp").any fun f => devAccesses f == [] && f.blocks.length == 1
-- a shared read: one device load on the success path
#guard (fn "sr").any fun f => (devAccesses f).map (fun (l, ld, w) => (l.startsWith "rdok", ld, w)) == [(true, true, .w32)]

-- windows are lowered for `--host raw` x86-64 only
#guard (Lower.DevMem.check { arch := .x64, host := .raw } winProg).isOk
#guard !(Lower.DevMem.check { arch := .arm, host := .raw } winProg).isOk
#guard !(Lower.DevMem.check { arch := .x64, host := .linux } winProg).isOk

/-! ## Values: the lowered operations compute `TermRun`'s extern results

A small evaluator of the IR these blocks use runs `rd`, `sr` and `sd` from their entry on given
argument words and a device memory. The values it ends with are compared with WeakCore's
`TermRun.winOk`, `winFlag` (the reads) and `splitPt` (the split), the functions `ExtName.Admits`
states those externs' results with: the flag, the value read (the device's word at `b + o`, of the
read's width, on success; 0 on failure, with no access), and the split `[b, s, b + s, A - s]`. -/

/-- The evaluator's state: the registers, newest first, and the device loads' addresses in order. -/
structure RunSt where
  regs : List (Reg × UInt64) := []
  loads : List UInt64 := []

def RunSt.get (s : RunSt) : Operand → Option UInt64
  | .imm v => some v
  | .reg r => s.regs.lookup r

/-- The value of the register last written whose name is `hint%…` (`Lower.fresh`). -/
def RunSt.reg (s : RunSt) (hint : String) : Option UInt64 :=
  (s.regs.find? (·.1.startsWith (hint ++ "%"))).map (·.2)

def widthMask : Width → UInt64
  | .w8 => 0xff | .w16 => 0xffff | .w32 => 0xffffffff | .w64 => 0xffffffffffffffff

/-- The unsigned comparisons and `eq`/`ne`; `none` (so the guards below fail) for a signed one,
which the window lowering does not use. -/
def condHolds : Cond → UInt64 → UInt64 → Option Bool
  | .eq, a, b => some (a == b) | .ne, a, b => some (a != b)
  | .ult, a, b => some (a < b) | .ule, a, b => some (a ≤ b)
  | .ugt, a, b => some (a > b) | .uge, a, b => some (a ≥ b)
  | _, _, _ => none

def binFn : BinOp → Option (UInt64 → UInt64 → UInt64)
  | .add => some (· + ·) | .sub => some (· - ·) | .and => some (· &&& ·) | _ => none

/-- One instruction; `none` for one the evaluator does not model. -/
def stepInst (mem : UInt64 → UInt64) (s : RunSt) : Inst → Option RunSt
  | .mov d a => do pure { s with regs := (d, ← s.get a) :: s.regs }
  | .bin op d a b => do
      let f ← binFn op
      pure { s with regs := (d, f (← s.get a) (← s.get b)) :: s.regs }
  | .load _ w d ⟨r, o⟩ => do
      let ad := (← s.get (.reg r)) + o.toNat.toUInt64
      pure { regs := (d, mem ad &&& widthMask w) :: s.regs, loads := s.loads ++ [ad] }
  | .comment _ => some s
  | _ => none

/-- Run `f` from its first block on the argument words `args`: the state and the returned values at
its `ret`, or `none` (an instruction or terminator not modelled, or no `ret` within `fuel` blocks). -/
def run (f : Func) (args : List UInt64) (mem : UInt64 → UInt64) (fuel : Nat := 64) :
    Option (RunSt × List UInt64) :=
  go fuel (f.blocks.headD default) { regs := f.params.zip args }
where
  go : Nat → Block → RunSt → Option (RunSt × List UInt64)
    | 0, _, _ => none
    | n + 1, b, s => do
      let s ← b.insts.foldlM (stepInst mem) s
      match b.term with
      | .ret vs => pure (s, ← vs.mapM s.get)
      | .jmp l => go n (← f.blocks.find? (·.label == l)) s
      | .br c x y t e =>
        let l := if ← condHolds c (← s.get x) (← s.get y) then t else e
        go n (← f.blocks.find? (·.label == l)) s
      | _ => none

/-- A device memory with a distinct word at each address. -/
def devMem (a : UInt64) : UInt64 := a * 0x10001 + 7

def base0 : UInt64 := 0x40000000

/-- A 32-bit checked read at `o` of a window of length `A` ran as `TermRun` says: the flag, the
value (and one device load at `b + o`) on success, 0 and no access on failure. -/
def readAgrees (r : Option (RunSt × List UInt64)) (A o : Nat) : Bool :=
  match r with
  | some (s, rs) =>
    let ok := TermRun.winOk .w32 A o
    s.reg "flag" == some (TermRun.winFlag .w32 A o).toUInt64 &&
      rs == [if ok then devMem (base0 + o.toUInt64) &&& 0xffffffff else 0] &&
      s.loads == (if ok then [base0 + o.toUInt64] else [])
  | none => false

/-- In range, at the end, past the end, misaligned, a short or empty window, and an offset whose
sum with the width wraps 64 bits. -/
def readCases : List (Nat × Nat) :=
  [(16, 0), (16, 4), (16, 12), (16, 13), (16, 14), (16, 16), (4, 0), (3, 0), (0, 0),
   (16, 2 ^ 64 - 4), (2 ^ 63, 2 ^ 63 - 4)]

#guard (fn "rd").any fun f => f.params.length == 3 &&
  readCases.all fun (A, o) => readAgrees (run f [base0, A.toUInt64, o.toUInt64] devMem) A o
#guard (fn "sr").any fun f => f.params.length == 2 &&
  [0, 4, 12, 13, 14, 16, 2 ^ 64 - 4].all fun o => readAgrees (run f [base0, o.toUInt64] devMem) 16 o

/-- In range at the start, middle and end, past the end, misaligned, and a wrapping offset. -/
def splitCases : List (Nat × Nat) :=
  [(8192, 0), (8192, 4096), (8192, 8192), (8192, 12288), (8192, 101), (8192, 102), (4096, 2 ^ 64 - 4096)]

-- the run-time split (`sd`'s alignment 2^2): `[b, s, b + s, A - s]` with `s = splitPt A o 2`, no access
#guard (fn "sd").any fun f => f.params.length == 3 && splitCases.all fun (A, o) =>
  match run f [base0, A.toUInt64, o.toUInt64] devMem with
  | some (s, _) =>
    let sp := TermRun.splitPt A o 2
    s.loads == [] && s.reg "split" == some sp.toUInt64 &&
      s.reg "tail" == some (base0 + sp.toUInt64) && s.reg "tlen" == some (A - sp).toUInt64
  | none => false

/-! ## The window start: layouts, argument by reference, `scc_rt_main` -/

-- the layouts' start types are accepted, others refused
#guard (Lower.Raw.startCheck Lower.Runtime.startFnPkg1 (.prod .unit (Lower.Runtime.pkgTy 1))).isOk
#guard (Lower.Raw.startCheck Lower.Runtime.startFnPkg2 (.prod .unit (Lower.Runtime.pkgTy 2))).isOk
#guard !(Lower.Raw.startCheck Lower.Runtime.startFnPkg1 (.prod .unit (Lower.Runtime.pkgTy 2))).isOk
#guard !(Lower.Raw.startCheck Lower.Runtime.startFnPkg2 (.prod .unit (Lower.Runtime.pkgTy 1))).isOk
#guard !(Lower.Raw.startCheck Lower.Runtime.startFnPkg1 (.prod .int (Lower.Runtime.pkgTy 1))).isOk
#guard !(Lower.Raw.startCheck Lower.Runtime.startFnPkg1 (Lower.Runtime.pkgTy 1)).isOk

/-- `setup` over `n` integer words (the argument sizes of window starts, 57 and 114 words, and one
in between). -/
def bigSetup? (n : Nat) : Option Decl :=
  let src := s!"def setup(a : {Syntax.showType (Lower.Runtime.prodN .int n)}) : Unit =\n  ret ()"
  match Syntax.parseProg src with
  | .ok [d] => some d
  | _ => none

#guard [40, 57, 114].all fun n => (bigSetup? n).any (Obj.valWords ·.argTy == some n)

/-- The loads of `scc.arg` at the entry, by displacement. -/
def argLoads (f : Func) : List Int :=
  (f.blocks.headD default).insts.filterMap fun
    | .load .plain .w64 _ ⟨"scc.arg", d⟩ => some d
    | _ => none

-- by reference: one parameter, the entry loads every word in order; by value: refused
#guard [40, 57, 114].all fun n => (bigSetup? n).any fun d =>
  match Lower.lowerDeclMarksRef [d] [] d with
  | .ok (f, _) => f.params == ["scc.arg"] &&
      argLoads f == (List.range n).map (fun i => ((8 * i : Nat) : Int))
  | .error _ => false
#guard [40, 57, 114].all fun n => (bigSetup? n).any fun d => !(Lower.lowerDeclMarks [d] [] d).isOk
-- at most `maxArgs` words: `lowerDeclMarks` takes them by value as before
#guard (bigSetup? 32).any fun d => (Lower.lowerDeclMarks [d] [] d).isOk

/-- `scc_rt_main` of a binding start with an `n`-word start argument, version `v` and `L` lines
(`main(m : Unit * (ThreadId * lines))`). -/
def mainOf (n v L : Nat) : Except String Func :=
  let line : Ty := .iex (.prod (.iex (.ptr .pub .unit)) (.opq (.line (.var 0))))
  Lower.Runtime.boardMainF false v (Lower.Runtime.prodN .int n) (.prod .unit .unit) .unit L
    (Lower.Runtime.prodN line L) (bind := true)

/-- The header checks of `scc_rt_main`: the immediates compared with the loads at 8 and 16. -/
def hdr (f : Func) : List UInt64 :=
  f.blocks.filterMap fun b => match b.term with
    | .br .ne (.reg r) (.imm v) _ _ =>
      if b.insts.any (fun | .load _ _ d ⟨"blk", o⟩ => d == r && (o == 8 || o == 16) | _ => false) then some v else none
    | _ => none

def setupCall (f : Func) : List (List Operand) :=
  f.blocks.flatMap fun b => b.insts.filterMap fun
    | .call _ g as => if g == Lower.Names.user "setup" then some as else none
    | _ => none

/-- The line count word's check: the immediate compared with the load at `64 + 8·n`. -/
def countCheck (f : Func) (n : Nat) : List UInt64 :=
  f.blocks.filterMap fun b => match b.term with
    | .br .ne (.reg r) (.imm v) _ _ =>
      if b.insts.any (fun | .load _ _ d ⟨"blk", o⟩ => d == r && o == Int.ofNat (64 + 8 * n) | _ => false)
      then some v else none
    | _ => none

-- `n_words` = n + 1 + 2L, also with no line; the count word is checked (0 with no line)
#guard (mainOf 57 5 0).toOption.any fun f => hdr f == [5, 58] && countCheck f 57 == [0]
#guard (mainOf 57 5 1).toOption.any fun f => hdr f == [5, 60] && countCheck f 57 == [1]
#guard (mainOf 114 6 0).toOption.any fun f => hdr f == [6, 115] && countCheck f 114 == [0]
#guard (mainOf 114 6 2).toOption.any fun f => hdr f == [6, 119] && countCheck f 114 == [2]
-- more than `maxArgs` words: `setup` gets one argument, `blk + 64`
#guard [57, 114].all fun n => (mainOf n 5 0).toOption.any fun f =>
  (setupCall f).map List.length == [1] && f.blocks.any fun b =>
    b.insts.any fun | .bin .add _ (.reg "blk") (.imm 64) => true | _ => false
-- at most `maxArgs` words: by value, as before
#guard (mainOf 20 5 0).toOption.any fun f => (setupCall f).map List.length == [20]
-- an 18-word binding start with lines (the rtl8168 shape, version 4): `n_words` = 18 + 1 + 2L as
-- before, the argument by value
#guard (mainOf 18 4 1).toOption.any fun f =>
  hdr f == [4, 21] && countCheck f 18 == [1] && (setupCall f).map List.length == [18]
#guard (mainOf 18 4 2).toOption.any fun f => hdr f == [4, 23] && countCheck f 18 == [2]
-- not a binding start: no count word (as before)
#guard (Lower.Runtime.boardMainF false 3 (Lower.Runtime.prodN .int 18) (.prod .unit .unit) .unit).toOption.any
  fun f => hdr f == [3, 18] && countCheck f 18 == []

/-! ## The window starts are offered

The configuration window `∃n. Win[d, n, …] * Int[n]` is laid out as two scalar words (`Obj.winPair`),
so a function package is 57 words and `k` packages 57k, the layouts' `words`; `--start fnpkg` and
`fnpkg2` are offered (`Runtime.startLayouts`). -/
#guard Obj.valWords Lower.Runtime.cfgTy == some 2
#guard (List.range 4).all fun k => Obj.valWords (Lower.Runtime.pkgTy k) == some (57 * k)
#guard Lower.Runtime.startLayouts.map (·.name) == ["virtio-net", "rtl8168", "fnpkg", "fnpkg2"]
#guard (Lower.Runtime.startLayout? "fnpkg").any (fun l =>
    l.name == Lower.Runtime.startFnPkg1.name && l.version == Lower.Runtime.startFnPkg1.version &&
    l.words == Lower.Runtime.startFnPkg1.words) &&
  (Lower.Runtime.startLayout? "fnpkg2").any (fun l =>
    l.name == Lower.Runtime.startFnPkg2.name && l.version == Lower.Runtime.startFnPkg2.version &&
    l.words == Lower.Runtime.startFnPkg2.words)

/-- `setup` over a window start's argument, `Unit * pkgTy k`. -/
def pkgSetup? (k : Nat) : Option Decl :=
  let src := s!"def setup(a : Unit * ({Syntax.showType (Lower.Runtime.pkgTy k)})) : Unit =\n  ret ()"
  match Syntax.parseProg src with
  | .ok [d] => some d
  | _ => none

-- its argument (57k words) by reference: one parameter, every word loaded in order
#guard [1, 2].all fun k => (pkgSetup? k).any fun d =>
  match Lower.lowerDeclMarksRef [d] [] d with
  | .ok (f, _) => f.params == ["scc.arg"] &&
      argLoads f == (List.range (57 * k)).map (fun i => ((8 * i : Nat) : Int))
  | .error _ => false

end Scc.Test.WindowLower
