/-
Tests (AArch64, FEAT_LSE2 `isaLSE2`): **16-byte accesses and mixed sizes under address
aliases**. TBI colours in the top byte (`lowerBit` 55); the coloured alias
`C = 0x0100000000001000` of `0x1000`. Each guard shows every run of the instruction's event
tree (`AArch64.showRuns`, `[i]` = `choose` branch) or the distinct `address/bytes` of its events
(`locs`). The x86-64 half is `AliasPairTestX64.lean`.

The adapter decides "one 16-byte access" (`pairIsOneLoc`, `caspIsOneLoc`) on the raw address.

Empty declarations (scc's threads):

| case, at `C` or `0x1000` | flag off | `pairUndeclOne` |
|---|---|---|
| `ldp` / `stp` / `caspal` | two 8-byte halves `0x1000`, `0x1008` (not one access) | ONE 16-byte access at `0x1000` |
| 8-byte `ldr` / `casal` on a half | its own 8-byte location, no fault | the same |

Declared 16-byte location at `0x1000`:

| case | coloured, flag off | coloured, `pairUndeclOne` | uncoloured |
|---|---|---|---|
| `ldp` / `stp` / `caspal` | mixed-size fault (split on the raw address) | ONE 16-byte access | ONE 16-byte access |
| `ldp` onto two declared 8-byte cells | two 8-byte loads | **fault** (one 16-byte footprint) | two 8-byte loads |
| `and x1, x1, #0xffffffffffffff` first (strip) | ONE 16-byte access | — | — |
| 8-byte `ldr` / `casal` on a half | fault | fault | fault |

and `pairUndeclOne` on an uncoloured undeclared pair: one 16-byte footprint, while an 8-byte
access to its half is another location (no fault).
-/
import Kraken.AArch64.Parser
import Kraken.Promising.AArch64
import Kraken.Promising.Alias

namespace AliasPairTest

open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.AArch64.Parser

def prog (code : String) : Program :=
  match parse code with
  | .ok p => p
  | .error e => panic! s!"parse error: {e}"

def cfg : AliasCfg := { mask := 0xff <<< 56, lowerBit := 55 }
abbrev aI (c : AliasCfg) : ISA := isaLSE2.aliasedG c fun s : State => s.decls

def e0 : Decls := {}
def eU : Decls := { pairUndeclOne := true }
def d16 : Decls := { locs := [⟨0x1000, 16⟩] }
def d16u : Decls := { d16 with pairUndeclOne := true }
def d88 : Decls := { locs := [⟨0x1000, 8⟩, ⟨0x1008, 8⟩] }
def d88u : Decls := { d88 with pairUndeclOne := true }

/-- Every run of the instruction's tree. -/
def ev (I : ISA) (s : I.State) : List String :=
  match I.exec s with
  | some t => showRuns [] t
  | none => ["none"]

/-- The second instruction's tree, after a first one with no event. -/
def ev2 (I : ISA) (s : I.State) : List String :=
  match I.exec s with
  | some (.done s') => ev I s'
  | some _ => ["first not done"]
  | none => ["none"]

/-- The distinct `address/bytes` of the events of every run, in order of appearance. -/
def locs (l : List String) : List String :=
  (l.filterMap fun s => ((s.splitOn " ").filter (·.startsWith "0x")).head?).eraseDups

def regs (a : BitVec 64) : Reg64s :=
  (((((({} : Reg64s).setXReg .X1 a).setXReg .X2 1).setXReg .X3 2).setXReg .X4 3).setXReg .X5 4)

def st (code : String) (a : BitVec 64) (ds : Decls := d16) : State := mkState 0 (prog code) (regs a) (decls := ds)

def C : BitVec 64 := 0x0100000000001000

def pairs : List String := ["ldp x2, x3, [x1]", "stp x2, x3, [x1]", "caspal x2, x3, x4, x5, [x1]"]
def one16 : List String := ["0x0000000000001000/16"]
def two8 : List String := ["0x0000000000001000/8", "0x0000000000001008/8"]

def load16 : List String := ["load 0x0000000000001000/16 = 0x00000000000000000000000000000000", "done"]
def store16 : List String := ["store 0x0000000000001000/16 := 0x00000000000000020000000000000001", "done"]
def rmw16 : List String := ["rmw 0x0000000000001000/16 old 0x00000000000000000000000000000000 → no write", "done"]
def mixedLo : List String := ["fault: mixed-size access: 8 bytes at 0x0000000000001000, declared 16 bytes"]
def mixedHi : List String :=
  ["fault: mixed-size access: 8 bytes at 0x0000000000001008 overlaps the location of 16 bytes at 0x0000000000001000"]
def loads88 : List String :=
  ["load 0x0000000000001000/8 = 0x00000000000000000000000000000000",
   "load 0x0000000000001008/8 = 0x00000000000000000000000000000000", "done"]

/-! ### Empty declarations -/

-- flag off: two 8-byte halves, coloured or not, no fault
#guard [C, 0x1000].all fun a => pairs.all fun p => locs (ev (aI cfg) (st p a e0)) == two8
-- `pairUndeclOne`: one 16-byte access at the normal address, coloured or not, no fault
#guard [C, 0x1000].all fun a => pairs.all fun p => locs (ev (aI cfg) (st p a eU)) == one16
#guard [e0, eU].all fun d => [C, 0x1000].all fun a => pairs.all fun p =>
  !(ev (aI cfg) (st p a d)).any (·.startsWith "fault")
-- an 8-byte load or CAS on a half: its own location, no fault
#guard [e0, eU].all fun d => [C, 0x1000].all fun a =>
  locs (ev (aI cfg) (st "ldr x2, [x1]" a d)) == ["0x0000000000001000/8"] &&
  locs (ev (aI cfg) (st "ldr x2, [x1, #8]" a d)) == ["0x0000000000001008/8"] &&
  locs (ev (aI cfg) (st "casal x2, x3, [x1]" a d)) == ["0x0000000000001000/8"]

/-! ### Declared 16-byte location: uncoloured baseline, one 16-byte access -/

#guard ev (aI cfg) (st "ldp x2, x3, [x1]" 0x1000) == load16
#guard ev (aI cfg) (st "stp x2, x3, [x1]" 0x1000) == store16
#guard ev (aI cfg) (st "caspal x2, x3, x4, x5, [x1]" 0x1000) == rmw16

/-! ### Coloured, flag off: the adapter splits the pair on the raw address -/

#guard ev (aI cfg) (st "ldp x2, x3, [x1]" C) == mixedLo
#guard ev (aI cfg) (st "stp x2, x3, [x1]" C) == mixedLo
#guard ev (aI cfg) (st "caspal x2, x3, x4, x5, [x1]" C) ==
  ["[0] [0] " ++ mixedLo.head!, "[0] [1] " ++ mixedHi.head!, "[1] [0] " ++ mixedLo.head!, "[1] [1] " ++ mixedHi.head!]

/-! ### Strip the colour first: one 16-byte access -/

#guard ev2 (aI cfg) (st "and x1, x1, #0xffffffffffffff\nldp x2, x3, [x1]" C) == load16
#guard ev2 (aI cfg) (st "and x1, x1, #0xffffffffffffff\ncaspal x2, x3, x4, x5, [x1]" C) == rmw16

/-! ### `pairUndeclOne`: one 16-byte access re-resolved to the declared location ... -/

#guard ev (aI cfg) (st "ldp x2, x3, [x1]" C d16u) == load16
#guard ev (aI cfg) (st "stp x2, x3, [x1]" C d16u) == store16
#guard ev (aI cfg) (st "caspal x2, x3, x4, x5, [x1]" C d16u) == rmw16
-- ... but a coloured pair whose normal address is two declared 8-byte cells faults, where the
-- uncoloured pair is two 8-byte loads
#guard ev (aI cfg) (st "ldp x2, x3, [x1]" C d88u) ==
  ["fault: mixed-size access: 16 bytes at 0x0000000000001000, declared 8 bytes"]
#guard ev (aI cfg) (st "ldp x2, x3, [x1]" 0x1000 d88u) == loads88
#guard ev (aI cfg) (st "ldp x2, x3, [x1]" C d88) == loads88
-- an uncoloured undeclared pair becomes one 16-byte footprint, and an 8-byte access to its half
-- is another location, with no fault from `resolve`
#guard ev (aI cfg) (st "ldp x2, x3, [x1]" 0x2000 d16u) ==
  ["load 0x0000000000002000/16 = 0x00000000000000000000000000000000", "done"]
#guard ev (aI cfg) (st "ldp x2, x3, [x1]" 0x2000 d16) ==
  ["load 0x0000000000002000/8 = 0x00000000000000000000000000000000",
   "load 0x0000000000002008/8 = 0x00000000000000000000000000000000", "done"]
#guard ev (aI cfg) (st "ldr x2, [x1]" 0x2000 d16u) ==
  ["load 0x0000000000002000/8 = 0x00000000000000000000000000000000", "done"]

/-! ### An 8-byte load or CAS on one half of the declared location: a fault, every case -/

#guard [d16, d16u].all fun d => [C, 0x1000].all fun a =>
  ev (aI cfg) (st "ldr x2, [x1]" a d) == mixedLo && ev (aI cfg) (st "ldr x2, [x1, #8]" a d) == mixedHi &&
  ev (aI cfg) (st "casal x2, x3, [x1]" a d) == mixedLo

end AliasPairTest
