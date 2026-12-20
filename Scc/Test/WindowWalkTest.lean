import Scc.Test.WindowLowerTest

/-!
# Window walks at a run-time offset: the 8-byte split and a 64-bit register (untrusted test)

A driver finds its register blocks at run time (a capability register gives an offset) and then
carves registers there. `sd8` is the run-time split at alignment 2^3 on a read-write window of
alignment 3 and access width 64, and `walk64` is the whole walk on such a window: the split at a
run-time offset, the check that the split happened there (a refused split splits at 0, so the
head's length must equal the offset), a comparison on the tail's length, the static split and the
carve of a 64-bit read-write register, one write and one read back through it.

Checked here:
- `sd8` splits where `TermRun.splitPt A o 3` says, with no device access: at every multiple of 8 in
  range, and at 0 for an offset that is not a multiple of 8, past the end, or wrapping. The
  expected split points are also written out by hand, so a change of `splitPt` shows.
- `walk64` lowers, passes the device check, and accesses the device exactly twice, a 64-bit store
  and then a 64-bit load, in one block that holds none of the failure exits' constants (a proxy
  for the success path, not a reachability check): a 64-bit register is written with one 8-byte
  access, not two 4-byte ones.
-/

namespace Scc.Test.WindowWalk

open Scc.IR CoreLang CoreTerm
open Scc.Test.WindowLower (run devMem base0 devAccesses)

def walkSrc : String := "def sd8{d, a}(q : (Win[d, a, align 3, rw, 64] * Int[a]) * U64) : Unit =
  let r = winSplitD[d, a, 3, rw, 64, 3] q
  ret ()

def walk64{d}(a : Dev[d] * (((exists a. Win[d, a, align 3, rw, 64] * Int[a]) * U64) * U64)) : U64 =
  let (dv, rest) = a
  let (q, v) = rest
  let (pw, o64) = q
  let <n, w0> = unpack pw
  let oi = toInt o64
  let q0 = (w0, o64)
  let r1 = winSplitD[d, n, 3, rw, 64, 3] q0
  let <s, r1b> = unpack r1
  let <r, pr> = unpack r1b
  let (hd, tl) = pr
  let (hw, hn) = hd
  let (tw, tn) = tl
  if hn = oi then
    iflt 7 < tn as z then
      if z = 7 then
        let q2 = (tw, 8)
        let sp = winSplit[d, 8, z_d, 3, rw, 64] q2
        let (w8, rest2) = sp
        let reg = winReg[d, 8, 3, rw, 64, 64, rw] w8
        let c = (reg, v)
        let cw = (dv, c)
        let reg2 = mmioWriteD[d, 64, rw, plain] cw
        let g = (dv, reg2)
        let h = mmioReadD[d, 64, rw, plain] g
        let (reg3, x) = h
        ret x
      else
        let e1 = cvt U64 1
        ret e1
    else
      let e2 = cvt U64 2
      ret e2
  else
    let e3 = cvt U64 3
    ret e3"

def walkProg : Prog := match Syntax.parseProg walkSrc with
  | .ok p => p
  | .error _ => []

#guard walkProg.length == 2

def lowered : Except String (List Func) := walkProg.mapM fun d => Lower.lowerDecl walkProg [] d

def fn (n : String) : Option Func :=
  match lowered with
  | .ok fs => fs.find? (·.name == Lower.Names.user n)
  | .error _ => none

#guard lowered.isOk
#guard match lowered with | .ok fs => fs.all fun f => (Lower.Device.checkFunc f).isOk | .error _ => false
#guard (Lower.DevMem.check { arch := .x64, host := .raw } walkProg).isOk

/-! ## `sd8`: the run-time split at alignment 2^3 -/

/-- (window length, offset, the split point by hand). Accepted: 0, 8, 40h and 80h (the
operational-register offsets of two controllers), 2020h (a register set past a 32-byte-aligned
offset), the end. Refused (split at 0): 4, 0Ch, 44h, 81h, past the end, and a wrapping offset. -/
def sd8Cases : List (Nat × Nat × Nat) :=
  [(65536, 0, 0), (65536, 8, 8), (65536, 0x40, 0x40), (65536, 0x80, 0x80), (65536, 0x2020, 0x2020),
   (65536, 65536, 65536),
   (65536, 4, 0), (65536, 0xC, 0), (65536, 0x44, 0), (65536, 0x81, 0), (65536, 65544, 0),
   (65536, 2 ^ 64 - 8, 0)]

#guard sd8Cases.all fun (A, o, sp) => TermRun.splitPt A o 3 == sp

#guard (fn "sd8").any fun f => f.params.length == 3 && devAccesses f == [] &&
  sd8Cases.all fun (A, o, sp) =>
    match run f [base0, A.toUInt64, o.toUInt64] devMem with
    | some (s, _) =>
      s.loads == [] && s.reg "split" == some sp.toUInt64 &&
        s.reg "tail" == some (base0 + sp.toUInt64) && s.reg "tlen" == some (A - sp).toUInt64
    | none => false

/-! ## `walk64`: one 8-byte store and one 8-byte load, on the success path only -/

#guard (fn "walk64").any fun f =>
  (devAccesses f).map (fun (_, ld, w) => (ld, w)) == [(false, .w64), (true, .w64)]

-- both accesses in one block, and that block loads none of the failure exits' result constants
-- (1, 2, 3): a proxy for "on the success path", not a reachability check
#guard (fn "walk64").any fun f =>
  match devAccesses f with
  | [(l1, _, _), (l2, _, _)] => l1 == l2 &&
      (f.blocks.find? (·.label == l1)).any fun b =>
        !(b.insts.any fun | .mov _ (.imm v) => v == 1 || v == 2 || v == 3 | _ => false)
  | _ => false

end Scc.Test.WindowWalk
