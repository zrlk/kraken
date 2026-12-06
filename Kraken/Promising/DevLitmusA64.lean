/-
Device litmus tests for AArch64 (the device observer): each test asks whether an
outcome (final registers and the peripherals' arrival orders, `devTrace`) is
reachable under `Arch.armv8` with device windows, and checks the answer against
the verdict derived from the Arm ARM M.d (B2.4.1.1 Peripheral arrival order,
p. B2-288; B2.3 ordering relations; B2.10.2 Device memory).

Layout: `x` = 0x1000 (Normal, X1); peripheral P = [0x9000, 0x9100) Device-nGnRE
(registers r0 = 0x9000 in X2, r1 = 0x9004 in X3); peripheral Q = [0xA000, 0xA100)
(r0 in X4). Device reads return 0 or 1.
-/
import Kraken.AArch64.Parser
import Kraken.Promising.AArch64

namespace DevLitmusA64

open Kraken Kraken.Promising Kraken.Promising.AArch64

def P : DevWin := { base := 0x9000, len := 0x100, periph := 0x9000, attr := .nGnRE, vals := .some [0, 1] }
def Q : DevWin := { base := 0xA000, len := 0x100, periph := 0xA000, attr := .nGnRE, vals := .some [0, 1] }

abbrev Arr := List (BitVec 64 × DevDir × Loc × Val)

def regs0 : Reg64s := { X1 := 0x1000, X2 := 0x9000, X3 := 0x9004, X4 := 0xA000, X8 := 0x1100 }

/-- Final (W5, W6) of each thread, and the arrivals. -/
abbrev Out := List (Nat × Nat) × Arr

def run (dw : List DevWin) (progs : List Program) (init : List (Loc × Val) := []) (regs : Reg64s := regs0) :
    Except String (List Out) := do
  let states : List State := progs.zipIdx.map fun (p, i) => mkState i p regs
  let c0 : Config (isaD dw) := Config.init (I := isaD dw) states init
  let r ← exploreD Arch.armv8 dw c0 fun c =>
    ((c.threads.toList.map fun t =>
      let s : State := t.st
      (s.st.1.regs.X5.toBitVec.toNat % 2 ^ 32, s.st.1.regs.X6.toBitVec.toNat % 2 ^ 32)),
     devTrace c.mem)
  if !r.faults.isEmpty then throw s!"faults: {r.faults}"
  if r.boundHit then throw "bound hit"
  return r.finals

/-- The index of the first arrival `(dir, register, value)`. -/
def idx (a : Arr) (d : DevDir) (reg : BitVec 64) (v : Nat) : Option Nat :=
  a.findIdx? fun (_, d', r, v') => d' == d && r.addr == reg && v'.toNat == v

def bef (a : Arr) (e1 e2 : DevDir × BitVec 64 × Nat) : Bool :=
  match idx a e1.1 e1.2.1 e1.2.2, idx a e2.1 e2.2.1 e2.2.2 with
  | some i, some j => i < j
  | _, _ => false

def w5 (o : Out) (tid : Nat) : Nat := (o.1[tid]?.map (·.1)).getD 999
def w6 (o : Out) (tid : Nat) : Nat := (o.1[tid]?.map (·.2)).getD 999

/-- A test: name, windows, programs, outcome asked, expected reachability. -/
structure T where
  name : String
  dw : List DevWin := [P, Q]
  progs : List Program
  init : List (Loc × Val) := []
  asked : Out → Bool
  allowed : Bool

def r0 : BitVec 64 := 0x9000
def r1 : BitVec 64 := 0x9004
def q0 : BitVec 64 := 0xA000

def tests : List T := [
  { name := "D1 nR-po WW", progs := [parseAArch64("
      MOV W9,#1
      MOV W10,#2
      STR W9,[X2]
      STR W10,[X3]")],
    asked := fun o => bef o.2 (.wr, r1, 2) (.wr, r0, 1), allowed := false },
  { name := "D2 nR-po WR", progs := [parseAArch64("
      MOV W9,#1
      STR W9,[X2]
      LDR W5,[X3]")],
    asked := fun o => bef o.2 (.rd, r1, w5 o 0) (.wr, r0, 1), allowed := false },
  { name := "D3 mixed nGnRnE/nGnRE",
    dw := [{ base := 0x9000, len := 0x20, periph := 0x9000, attr := .nGnRnE, vals := .some [0, 1] },
           { base := 0x9020, len := 0xE0, periph := 0x9000, attr := .nGnRE, vals := .some [0, 1] }],
    progs := [parseAArch64("
      MOV W9,#1
      MOV W10,#2
      MOV X3,#0x9020
      STR W9,[X2]
      STR W10,[X3]")],
    asked := fun o => bef o.2 (.wr, 0x9020, 2) (.wr, r0, 1), allowed := false },
  { name := "D4 cross-peripheral", progs := [parseAArch64("
      MOV W9,#1
      STR W9,[X2]
      STR W9,[X4]"), parseAArch64("
      MOV W9,#2
      STR W9,[X4]
      STR W9,[X2]")],
    asked := fun o => bef o.2 (.wr, r0, 2) (.wr, r0, 1) && bef o.2 (.wr, q0, 1) (.wr, q0, 2), allowed := true },
  { name := "D5 dmb sy chain", progs := [parseAArch64("
      MOV W9,#1
      STR W9,[X2]
      DMB SY
      STR W9,[X1]"), parseAArch64("
      LDR W5,[X1]
      DMB SY
      MOV W9,#2
      STR W9,[X2]")],
    asked := fun o => w5 o 1 == 1 && bef o.2 (.wr, r0, 2) (.wr, r0, 1), allowed := false },
  { name := "D6 dmb st / dmb ld", progs := [parseAArch64("
      MOV W9,#1
      STR W9,[X2]
      DMB ST
      STR W9,[X1]"), parseAArch64("
      LDR W5,[X1]
      DMB LD
      MOV W9,#2
      STR W9,[X2]")],
    asked := fun o => w5 o 1 == 1 && bef o.2 (.wr, r0, 2) (.wr, r0, 1), allowed := false },
  { name := "D7 dmb st does not order a device read", progs := [parseAArch64("
      LDR W6,[X2]
      DMB ST
      MOV W9,#1
      STR W9,[X1]"), parseAArch64("
      LDR W5,[X1]
      DMB SY
      MOV W9,#2
      STR W9,[X2]")],
    asked := fun o => w5 o 1 == 1 && bef o.2 (.wr, r0, 2) (.rd, r0, w6 o 0), allowed := true },
  { name := "D8 dmb ld orders a device read", progs := [parseAArch64("
      LDR W6,[X2]
      DMB LD
      MOV W9,#1
      STR W9,[X1]"), parseAArch64("
      LDR W5,[X1]
      DMB SY
      MOV W9,#2
      STR W9,[X2]")],
    asked := fun o => w5 o 1 == 1 && bef o.2 (.wr, r0, 2) (.rd, r0, w6 o 0), allowed := false },
  { name := "D9 release / acquire", progs := [parseAArch64("
      MOV W9,#1
      STR W9,[X2]
      STLR W9,[X1]"), parseAArch64("
      LDAR W5,[X1]
      MOV W9,#2
      STR W9,[X2]")],
    asked := fun o => w5 o 1 == 1 && bef o.2 (.wr, r0, 2) (.wr, r0, 1), allowed := false },
  { name := "D10 acquire device read", progs := [parseAArch64("
      LDAR W6,[X2]
      MOV W9,#1
      STR W9,[X1]"), parseAArch64("
      LDR W5,[X1]
      DMB SY
      MOV W9,#2
      STR W9,[X2]")],
    asked := fun o => w5 o 1 == 1 && bef o.2 (.wr, r0, 2) (.rd, r0, w6 o 0), allowed := false },
  { name := "D11 MP through memory", progs := [parseAArch64("
      LDR W6,[X2]
      DMB LD
      LDR W5,[X1]"), parseAArch64("
      MOV W9,#1
      STR W9,[X1]
      DMB SY
      MOV W10,#2
      STR W10,[X2]")],
    asked := fun o => w5 o 0 == 0 && bef o.2 (.wr, r0, 2) (.rd, r0, w6 o 0), allowed := false },
  { name := "D12 device read early", progs := [parseAArch64("
      LDR W5,[X1]
      LDR W6,[X2]"), parseAArch64("
      MOV W9,#2
      STR W9,[X2]
      DMB SY
      MOV W10,#1
      STR W10,[X1]")],
    asked := fun o => w5 o 0 == 1 && bef o.2 (.rd, r0, w6 o 0) (.wr, r0, 2), allowed := true },
  { name := "D13 device write early", progs := [parseAArch64("
      LDR W5,[X1]
      MOV W9,#1
      STR W9,[X2]"), parseAArch64("
      MOV W9,#2
      STR W9,[X2]
      DMB SY
      MOV W10,#1
      STR W10,[X1]")],
    asked := fun o => w5 o 0 == 1 && bef o.2 (.wr, r0, 1) (.wr, r0, 2), allowed := true },
  { name := "D14a reads not coherent (r0=0 after writing 1)", progs := [parseAArch64("
      MOV W9,#1
      STR W9,[X2]
      LDR W5,[X2]
      LDR W6,[X2]")],
    asked := fun o => w5 o 0 == 0, allowed := true },
  { name := "D14b CoRR on a register (1 then 0)", progs := [parseAArch64("
      MOV W9,#1
      STR W9,[X2]
      LDR W5,[X2]
      LDR W6,[X2]")],
    asked := fun o => w5 o 0 == 1 && w6 o 0 == 0, allowed := true },
  { name := "D15 no gathering", progs := [parseAArch64("
      MOV W9,#1
      STR W9,[X2]
      MOV W9,#2
      STR W9,[X2]")],
    asked := fun o => (o.2.filter fun (_, d, r, _) => d == .wr && r.addr == r0).length != 2, allowed := false },
  { name := "D18 ctrl -> device read (formal: Allowed; B2-324: Forbidden)", progs := [parseAArch64("
      LDR W5,[X1]
      CBZ W5,skip
      LDR W6,[X2]
    skip:
      MOV W7,#0"), parseAArch64("
      MOV W9,#2
      STR W9,[X2]
      DMB SY
      MOV W10,#1
      STR W10,[X1]")],
    asked := fun o => w5 o 0 == 1 && bef o.2 (.rd, r0, w6 o 0) (.wr, r0, 2), allowed := false },
  { name := "D18a as D18, x = 1 initially", init := [(⟨0x1000, 4⟩, 1)], progs := [parseAArch64("
      LDR W5,[X1]
      CBZ W5,skip
      LDR W6,[X2]
    skip:
      MOV W7,#0"), parseAArch64("
      MOV W9,#2
      STR W9,[X2]
      DMB SY
      MOV W10,#1
      STR W10,[X1]")],
    asked := fun o => w5 o 0 == 1 && bef o.2 (.rd, r0, w6 o 0) (.wr, r0, 2), allowed := true },
  { name := "D18b branch on an earlier device read of Q", progs := [parseAArch64("
      LDR W5,[X1]
      LDR W7,[X4]
      CBZ W7,skip
      LDR W6,[X2]
    skip:
      MOV W9,#0"), parseAArch64("
      MOV W9,#2
      STR W9,[X2]
      DMB SY
      MOV W10,#1
      STR W10,[X1]")],
    asked := fun o => w5 o 0 == 1 && bef o.2 (.rd, r0, w6 o 0) (.wr, r0, 2), allowed := true },
  { name := "D18c branch on a read of the thread's own store", progs := [parseAArch64("
      LDR W5,[X1]
      MOV W9,#1
      STR W9,[X8]
      LDR W7,[X8]
      CBZ W7,skip
      LDR W6,[X2]
    skip:
      MOV W9,#0"), parseAArch64("
      MOV W9,#2
      STR W9,[X2]
      DMB SY
      MOV W10,#1
      STR W10,[X1]")],
    asked := fun o => w5 o 0 == 1 && bef o.2 (.rd, r0, w6 o 0) (.wr, r0, 2), allowed := true },
  { name := "D18d device write after the branch (ctrl -> W)", progs := [parseAArch64("
      LDR W5,[X1]
      CBZ W5,skip
      MOV W9,#1
      STR W9,[X2]
    skip:
      MOV W7,#0"), parseAArch64("
      MOV W9,#2
      STR W9,[X2]
      DMB SY
      MOV W10,#1
      STR W10,[X1]")],
    asked := fun o => w5 o 0 == 1 && bef o.2 (.wr, r0, 1) (.wr, r0, 2), allowed := false },
  { name := "D18e address dependency on the Normal read (addr -> R, in ob)", progs := [parseAArch64("
      LDR W5,[X1]
      EOR X11,X5,X5
      ADD X12,X2,X11
      LDR W6,[X12]"), parseAArch64("
      MOV W9,#2
      STR W9,[X2]
      DMB SY
      MOV W10,#1
      STR W10,[X1]")],
    asked := fun o => w5 o 0 == 1 && bef o.2 (.rd, r0, w6 o 0) (.wr, r0, 2), allowed := false },
  { name := "D18f pick (CSEL) address on the Normal read (pick-addr -> R, in ob)", progs := [parseAArch64("
      LDR W5,[X1]
      CMP W5,#1
      CSEL X12,X2,X4,EQ
      LDR W6,[X12]"), parseAArch64("
      MOV W9,#2
      STR W9,[X2]
      DMB SY
      MOV W10,#1
      STR W10,[X1]")],
    asked := fun o => w5 o 0 == 1 && bef o.2 (.rd, r0, w6 o 0) (.wr, r0, 2), allowed := false }
]

/-- `(name, expected, got)` per test, or the error. -/
def results : List (String × Bool × Except String Bool) :=
  tests.map fun t => (t.name, t.allowed, (run t.dw t.progs t.init).map fun fs => fs.any t.asked)

/-- The refusal of an unexplorable window (`DevVals.any`). -/
def refusal : Bool :=
  match run [{ P with vals := .any }] [parseAArch64("LDR W5,[X2]")] with
  | .error _ => true
  | .ok _ => false

-- The verdicts, pinned: a changed verdict, an error or a lost refusal fails the build.
/-- info: OK   D1 nR-po WW: expected Forbidden, model Forbidden
OK   D2 nR-po WR: expected Forbidden, model Forbidden
OK   D3 mixed nGnRnE/nGnRE: expected Forbidden, model Forbidden
OK   D4 cross-peripheral: expected Allowed, model Allowed
OK   D5 dmb sy chain: expected Forbidden, model Forbidden
OK   D6 dmb st / dmb ld: expected Forbidden, model Forbidden
OK   D7 dmb st does not order a device read: expected Allowed, model Allowed
OK   D8 dmb ld orders a device read: expected Forbidden, model Forbidden
OK   D9 release / acquire: expected Forbidden, model Forbidden
OK   D10 acquire device read: expected Forbidden, model Forbidden
OK   D11 MP through memory: expected Forbidden, model Forbidden
OK   D12 device read early: expected Allowed, model Allowed
OK   D13 device write early: expected Allowed, model Allowed
OK   D14a reads not coherent (r0=0 after writing 1): expected Allowed, model Allowed
OK   D14b CoRR on a register (1 then 0): expected Allowed, model Allowed
OK   D15 no gathering: expected Forbidden, model Forbidden
OK   D18 ctrl -> device read (formal: Allowed; B2-324: Forbidden): expected Forbidden, model Forbidden
OK   D18a as D18, x = 1 initially: expected Allowed, model Allowed
OK   D18b branch on an earlier device read of Q: expected Allowed, model Allowed
OK   D18c branch on a read of the thread's own store: expected Allowed, model Allowed
OK   D18d device write after the branch (ctrl -> W): expected Forbidden, model Forbidden
OK   D18e address dependency on the Normal read (addr -> R, in ob): expected Forbidden, model Forbidden
OK   D18f pick (CSEL) address on the Normal read (pick-addr -> R, in ob): expected Forbidden, model Forbidden
refusal of DevVals.any: true
-/
#guard_msgs in
#eval show IO Unit from do
  for ((n, e, g) : String × Bool × Except String Bool) in results do
    match g with
    | Except.ok b => IO.println s!"{if b == e then "OK  " else "FAIL"} {n}: expected {if e then "Allowed" else "Forbidden"}, model {if b then "Allowed" else "Forbidden"}"
    | Except.error m => IO.println s!"ERR  {n}: {m}"
  IO.println s!"refusal of DevVals.any: {refusal}"

/-- The fault message of a run (an unaligned device access must fault). -/
def faultOf (progs : List Program) (regs : Reg64s) : String :=
  match run [P, Q] progs (regs := regs) with
  | .error m => m
  | .ok _ => "no fault"

/-- Unaligned device accesses (Arm ARM M.d B2.8.2, p. B2-312). -/
def unaligned : List (String × String) := [
  ("4-byte load at 0x9001", faultOf [parseAArch64("LDR W5,[X2]")] { regs0 with X2 := 0x9001 }),
  ("4-byte store at 0x9001", faultOf [parseAArch64("
      MOV W9,#1
      STR W9,[X2]")] { regs0 with X2 := 0x9001 }),
  ("2-byte load at 0x9003", faultOf [parseAArch64("LDRH W5,[X2]")] { regs0 with X2 := 0x9003 }),
  ("2-byte store at 0x9003", faultOf [parseAArch64("
      MOV W9,#1
      STRH W9,[X2]")] { regs0 with X2 := 0x9003 })]

-- Pinned: each unaligned device access faults.
/-- info: 4-byte load at 0x9001: faults: [unaligned access to a device window, unaligned access to a device window]
4-byte store at 0x9001: faults: [unaligned access to a device window, unaligned access to a device window]
2-byte load at 0x9003: faults: [unaligned access to a device window, unaligned access to a device window]
2-byte store at 0x9003: faults: [unaligned access to a device window, unaligned access to a device window]
-/
#guard_msgs in
#eval show IO Unit from do
  for (n, m) in unaligned do
    IO.println s!"{n}: {m}"

end DevLitmusA64
