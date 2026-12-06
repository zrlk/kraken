/-
Tests of address aliases (`Kraken/Promising/Alias.lean`): x86-64 under `Arch.tso`, colours
in bits 44-46 of lower-half addresses, one thread each, the aliased ISA `ISA.aliasedG` with
no `noAlias` range (`cfg1`, the upper-half placement) and with ranges (`cfg2`):
- a store through colour 1 is read back through colour 0: one location (mask 0: two);
- private memory: `cfg1` keeps it in the upper half (W2), where nothing is coloured; `cfg2`
  keeps it in the lower half inside `noAlias`, and a coloured access to it faults;
- device windows: `cfg1` keeps them in the upper half (W1): a coloured lower-half address never
  reaches one; `cfg2` keeps one in the lower half inside `noAlias`: a coloured access faults;
- `norm` leaves upper-half addresses (bit 47 set) and mask 0 alone; mask 0 is the identity.
-/
import Kraken.X64.Parser
import Kraken.Promising.X64
import Kraken.Promising.Alias

namespace AliasTest

open Kraken Kraken.Promising Kraken.Promising.X64
open Kraken.X64.Parser

def prog (code : String) : Program :=
  match parse code with
  | .ok p => p
  | .error e => panic! s!"parse error: {e}"

/-- Colours in bits 44-46, `lowerBit` 47, no `noAlias` range. -/
def cfg1 : AliasCfg := { mask := 7 <<< 44 }

/-- The same, with private memory at `[0x2000, 0x3000)` and a window at `[0x9000, 0x9100)` as
`noAlias` ranges. -/
def cfg2 : AliasCfg := { mask := 7 <<< 44, noAlias := [(0x2000, 0x1000), (0x9000, 0x100)] }

/-- Mask 0. -/
def cfg0 : AliasCfg := { noAlias := [(0x2000, 0x1000)] }

def c1 : BitVec 64 := 1 <<< 44
def c2 : BitVec 64 := 2 <<< 44

/-! ### `norm` -/

#guard cfg1.norm (0x1000 ||| c1) == 0x1000
#guard cfg1.norm (0x1000 ||| c1 ||| c2) == 0x1000
#guard cfg1.norm 0x1000 == 0x1000
-- upper half (bit 47 set): unchanged, colour bits included
#guard cfg1.norm (0x800000001000 ||| c1) == (0x800000001000 ||| c1)
#guard cfg1.norm 0xffff900000001000 == 0xffff900000001000
-- mask 0: unchanged
#guard (({} : AliasCfg).norm (0x1000 ||| c1)) == (0x1000 ||| c1)
-- the offset rule, and where it stops: a piece across the 2^44 boundary changes colour
#guard cfg1.norm (0x100000001ff8 + 8) == cfg1.norm 0x100000001ff8 + 8
#guard cfg1.norm (0x0ffffffffff8 + 8) == 0 && cfg1.norm 0x0ffffffffff8 + 8 == 0x100000000000

/-! ### Runs -/

abbrev Out := List (Nat × Nat) × List (BitVec 64 × DevDir × Loc × Val)

/-- The aliased x64 ISA with windows `dw`. -/
abbrev isa1 (dw : List DevWin) : ISA := (isaD dw).aliasedG cfg1 fun s : State => s.decls
abbrev isa2 (dw : List DevWin) : ISA := (isaD dw).aliasedG cfg2 fun s : State => s.decls
abbrev isa3 (dw : List DevWin) : ISA := (isaD dw).aliasedG cfg0 fun s : State => s.decls

def finish {α : Type} (r : ExploreResult α) : Except String (List α) := do
  if !r.faults.isEmpty then throw s!"faults: {r.faults}"
  if r.boundHit then throw "bound hit"
  return r.finals

def proj {I : ISA} (h : I.State = State) (c : Config I) : Out :=
  ((c.threads.toList.map fun t =>
    let s : State := h ▸ t.st
    (s.st.1.regs.rax.toNat, s.st.1.regs.rdx.toNat)),
   devTrace c.mem)

/-- Run under `cfg1` (`v = 1`), `cfg2` (`v = 2`), mask 0 (`v = 3`) or the unaliased ISA (`v = 0`). -/
def run (v : Nat) (dw : List DevWin) (regs : Reg64s) (dmem : DataMem) (p : Program) :
    Except String (List Out) :=
  let s := mkState 0 p regs (dmem := dmem) (decls := {})
  match v with
  | 1 => finish (explore Arch.tso (Config.init (I := isa1 dw) [s] []) (proj rfl))
  | 2 => finish (explore Arch.tso (Config.init (I := isa2 dw) [s] []) (proj rfl))
  | 3 => finish (explore Arch.tso (Config.init (I := isa3 dw) [s] []) (proj rfl))
  | _ => finish (explore Arch.tso (Config.init (I := isaD dw) [s] []) (proj rfl))

def raxs (r : Except String (List Out)) : List Nat :=
  match r with
  | .ok os => os.map fun o => (o.1[0]?.map (·.1)).getD 999
  | .error _ => []

def faulted (r : Except String (List Out)) : Bool :=
  match r with
  | .ok _ => false
  | .error e => e.startsWith "faults:"

def devAddrs (r : Except String (List Out)) : List (List (BitVec 64)) :=
  match r with
  | .ok os => os.map fun o => o.2.map fun (_, _, l, _) => l.addr
  | .error _ => []

/-! ### 1. One location through two colours -/

-- store 1 through colour 1 (rsi), load through colour 0 (rbx)
def storeLoad : Program := prog "
    movq $1,(%rsi)
    movq (%rbx),%rax"
def regsSL : Reg64s := { rbx := 0x1000, rsi := 0x100000001000 }

#guard raxs (run 1 [] regsSL ∅ storeLoad) == [1]
#guard raxs (run 2 [] regsSL ∅ storeLoad) == [1]
-- unaliased: two locations, the load sees the initial 0
#guard raxs (run 0 [] regsSL ∅ storeLoad) == [0]

/-! ### 2. Private memory -/

def loadP : Program := prog "
    movq (%rdi),%rax"

-- `cfg1`: private memory in the upper half (W2).
def dmU : DataMem := Mem.storeInt ∅ 0xffff800000002000 8 5
-- served privately at its (upper-half, never coloured) address
#guard raxs (run 1 [] { rdi := 0xffff800000002000 } dmU loadP) == [5]
-- bit 44 set in the upper half is not a colour: another (shared) address, initially 0, no fault
#guard raxs (run 1 [] { rdi := 0xffff900000002000 } dmU loadP) == [0]
-- a coloured lower-half address normalises into the lower half: shared, never private
#guard raxs (run 1 [] { rdi := 0x100000002000 } dmU loadP) == [0]

-- `cfg2`: private memory in the lower half, inside `noAlias`.
def dmL : DataMem := Mem.storeInt ∅ 0x2000 8 5
#guard faulted (run 2 [] { rdi := 0x100000002000 } dmL loadP)
#guard raxs (run 2 [] { rdi := 0x2000 } dmL loadP) == [5]
-- unaliased: the coloured address is another (shared) location, initially 0, no fault
#guard raxs (run 0 [] { rdi := 0x100000002000 } dmL loadP) == [0]

/-! ### 3. Device windows -/

def devStore1 : Program := prog "
    movl $1,(%rcx)"

-- `cfg1`: a window in the upper half (W1).
def PU : DevWin :=
  { base := 0xffff800000009000, len := 0x100, periph := 0xffff800000009000, attr := .uc, vals := .some [0, 1] }
-- reached at its own address
#guard devAddrs (run 1 [PU] { rcx := 0xffff800000009000 } ∅ devStore1) == [[0xffff800000009000]]
-- a coloured lower-half address never reaches it: an ordinary store at 0x9000
#guard devAddrs (run 1 [PU] { rcx := 0x200000009000 } ∅ devStore1) == [[]]

-- `cfg2`: a window in the lower half, inside `noAlias`.
def PL : DevWin := { base := 0x9000, len := 0x100, periph := 0x9000, attr := .uc, vals := .some [0, 1] }
#guard faulted (run 2 [PL] { rcx := 0x200000009000 } ∅ devStore1)
#guard devAddrs (run 2 [PL] { rcx := 0x9000 } ∅ devStore1) == [[0x9000]]
-- unaliased: the coloured address is outside the window, an ordinary store
#guard devAddrs (run 0 [PL] { rcx := 0x200000009000 } ∅ devStore1) == [[]]

/-! ### Mask 0 is the identity, whatever `noAlias` says -/

#guard raxs (run 3 [] regsSL ∅ storeLoad) == raxs (run 0 [] regsSL ∅ storeLoad)
#guard raxs (run 3 [] { rdi := 0x100000002000 } dmL loadP) == raxs (run 0 [] { rdi := 0x100000002000 } dmL loadP)
#guard devAddrs (run 3 [PL] { rcx := 0x200000009000 } ∅ devStore1) == devAddrs (run 0 [PL] { rcx := 0x200000009000 } ∅ devStore1)

end AliasTest
