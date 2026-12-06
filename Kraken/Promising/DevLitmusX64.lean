/-
Device litmus tests for x86-64 (the device observer): UC device windows under
`Arch.tso`, checked against the Intel SDM Vol. 3A §11.2.2 (p. 11-7) and §14.3
(p. 14-6).

Layout: `x` = 0x1000 (WB, in rbx); peripheral P = [0x9000, 0x9100) UC, register
r0 = 0x9000 (in rcx). Device reads return 0 or 1.
-/
import Kraken.X64.Parser
import Kraken.Promising.X64

namespace DevLitmusX64

open Kraken Kraken.Promising Kraken.Promising.X64
open Kraken.X64.Parser

def prog (code : String) : Program :=
  match parse code with
  | .ok p => p
  | .error e => panic! s!"parse error: {e}"

def P : DevWin := { base := 0x9000, len := 0x100, periph := 0x9000, attr := .uc, vals := .some [0, 1] }

abbrev Arr := List (BitVec 64 × DevDir × Loc × Val)
abbrev Out := List (Nat × Nat) × Arr

def regs0 : Reg64s := { rbx := 0x1000, rcx := 0x9000 }

def run (dw : List DevWin) (progs : List Program) : Except String (List Out) := do
  let states : List State := progs.zipIdx.map fun (p, i) => mkState i p regs0
  let c0 : Config (isaD dw) := Config.init (I := isaD dw) states []
  let r ← exploreD Arch.tso dw c0 fun c =>
    ((c.threads.toList.map fun t =>
      let s : State := t.st
      (s.st.1.regs.rax.toNat % 2 ^ 32, s.st.1.regs.rdx.toNat % 2 ^ 32)),
     devTrace c.mem)
  if !r.faults.isEmpty then throw s!"faults: {r.faults}"
  if r.boundHit then throw "bound hit"
  return r.finals

def idx (a : Arr) (d : DevDir) (reg : BitVec 64) (v : Nat) : Option Nat :=
  a.findIdx? fun (_, d', r, v') => d' == d && r.addr == reg && v'.toNat == v

def bef (a : Arr) (e1 e2 : DevDir × BitVec 64 × Nat) : Bool :=
  match idx a e1.1 e1.2.1 e1.2.2, idx a e2.1 e2.2.1 e2.2.2 with
  | some i, some j => i < j
  | _, _ => false

def eax (o : Out) (tid : Nat) : Nat := (o.1[tid]?.map (·.1)).getD 999
def edx (o : Out) (tid : Nat) : Nat := (o.1[tid]?.map (·.2)).getD 999

def r0 : BitVec 64 := 0x9000

structure T where
  name : String
  progs : List Program
  asked : Out → Bool
  allowed : Bool

def tests : List T := [
  -- SB shape: the WB load passes the earlier UC store (SDM 11-7); the model
  -- takes this weaker reading of 14-6.
  { name := "D16 UC store -> WB load", progs := [prog "
      movl $1,(%rcx)
      movl (%rbx),%eax", prog "
      movl $1,(%rbx)
      mfence
      movl (%rcx),%edx"],
    asked := fun o => eax o 0 == 0 && bef o.2 (.rd, r0, edx o 1) (.wr, r0, 1), allowed := true },
  { name := "D17 UC write order", progs := [prog "
      movl $1,(%rcx)
      movl $1,(%rbx)", prog "
      movl (%rbx),%eax
      movl $2,(%rcx)"],
    asked := fun o => eax o 1 == 1 && bef o.2 (.wr, r0, 2) (.wr, r0, 1), allowed := false },
  { name := "D2x UC write then UC read, same peripheral", progs := [prog "
      movl $1,(%rcx)
      movl 4(%rcx),%eax"],
    asked := fun o => bef o.2 (.rd, r0 + 4, eax o 0) (.wr, r0, 1), allowed := false }
]

def results : List (String × Bool × Except String Bool) :=
  tests.map fun t => (t.name, t.allowed, (run [P] t.progs).map fun fs => fs.any t.asked)

-- The verdicts, pinned: a changed verdict, an error or a lost refusal fails the build.
/-- info: OK   D16 UC store -> WB load: expected Allowed, model Allowed
OK   D17 UC write order: expected Forbidden, model Forbidden
OK   D2x UC write then UC read, same peripheral: expected Forbidden, model Forbidden
-/
#guard_msgs in
#eval show IO Unit from do
  for ((n, e, g) : String × Bool × Except String Bool) in results do
    match g with
    | Except.ok b => IO.println s!"{if b == e then "OK  " else "FAIL"} {n}: expected {if e then "Allowed" else "Forbidden"}, model {if b then "Allowed" else "Forbidden"}"
    | Except.error m => IO.println s!"ERR  {n}: {m}"

/-- The fault message of a run (an unaligned device access must fault). -/
def faultOf (progs : List Program) : String :=
  match run [P] progs with
  | .error m => m
  | .ok _ => "no fault"

/-- Unaligned UC accesses (Intel SDM Vol. 3A §11.1.1). -/
def unaligned : List (String × String) := [
  ("4-byte load at 0x9001", faultOf [prog "movl 1(%rcx),%eax"]),
  ("4-byte store at 0x9001", faultOf [prog "movl $1,1(%rcx)"]),
  ("2-byte load at 0x9003", faultOf [prog "movw 3(%rcx),%ax"]),
  ("2-byte store at 0x9003", faultOf [prog "movw $1,3(%rcx)"])]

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

end DevLitmusX64
