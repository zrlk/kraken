/-
Tests (x86-64): **16-byte accesses and mixed sizes under address aliases**. Colours in bits
44-46 (`lowerBit` 47); the coloured alias `C = 0x100000001000` of `0x1000`. Each guard lists
the first run of the instruction's event tree (`X64.showRun`) or the distinct
`address/bytes` of its events (`locs`). The AArch64 half is `AliasPairTest.lean`.

Declared 16-byte location at `0x1000`:

| case | coloured | uncoloured |
|---|---|---|
| `lock cmpxchg16b`, `movdqa` load / store | ONE 16-byte event at `0x1000` | the same |
| `movups` load / store (two 8-byte pieces) | mixed-size fault | mixed-size fault |
| 8-byte `movq` load / `lock cmpxchgq` (the heal) on a half | mixed-size fault | mixed-size fault |

Empty declarations (scc's threads), with or without `pairUndeclOne` (which only the AArch64
adapter reads):

| case | coloured | uncoloured |
|---|---|---|
| `lock cmpxchg16b`, `movdqa` load / store | ONE 16-byte event at `0x1000` | the same |
| `movups` load / store | two 8-byte events at `0x1000`, `0x1008` | the same |
| 8-byte load / CAS on a half | its own 8-byte location, no fault | the same |
-/
import Kraken.X64.Parser
import Kraken.Promising.X64
import Kraken.Promising.Alias

namespace AliasPairTestX64

open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.X64.Parser

def prog (code : String) : Program :=
  match parse code with
  | .ok p => p
  | .error e => panic! s!"parse error: {e}"

def cfg : AliasCfg := { mask := 7 <<< 44 }
abbrev aI (c : AliasCfg) : ISA := isa.aliasedG c fun s : State => s.decls
def d16 : Decls := { locs := [⟨0x1000, 16⟩] }

/-- The first run of the instruction's tree. -/
def ev (I : ISA) (s : I.State) : List String :=
  match I.exec s with
  | some t => showRun [] t
  | none => ["none"]

/-- The distinct `address/bytes` of the events, in order of appearance. -/
def locs (l : List String) : List String :=
  (l.filterMap fun s => ((s.splitOn " ").filter (·.startsWith "0x")).head?).eraseDups

def st (code : String) (a : BitVec 64) (ds : Decls := d16) : State :=
  mkState 0 (prog code) { rdi := UInt64.ofBitVec a, rcx := 7 } (decls := ds)

def C : BitVec 64 := 0x100000001000

def mixedLo : List String := ["fault: mixed-size access: 8 bytes at 0x0000000000001000, declared 16 bytes"]
def mixedHi : List String :=
  ["fault: mixed-size access: 8 bytes at 0x0000000000001008 overlaps the location of 16 bytes at 0x0000000000001000"]

/-! ### Declared 16-byte location: one 16-byte event at the normal location -/

def rmw16 : List String :=
  ["rmw 0x0000000000001000/16 old 0x00000000000000000000000000000000 → (some 00000000000000070000000000000000)", "done"]
#guard ev (aI cfg) (st "lock cmpxchg16b (%rdi)" C) == rmw16
#guard ev (aI cfg) (st "lock cmpxchg16b (%rdi)" 0x1000) == rmw16
-- unaliased: the coloured address is its own (undeclared) 16-byte location
#guard ev isa (st "lock cmpxchg16b (%rdi)" C) ==
  ["rmw 0x0000100000001000/16 old 0x00000000000000000000000000000000 → (some 00000000000000070000000000000000)", "done"]
#guard ev (aI cfg) (st "movdqa (%rdi),%xmm0" C) == ["load 0x0000000000001000/16 = 0x00000000000000000000000000000000", "done"]
#guard ev (aI cfg) (st "movdqa %xmm0,(%rdi)" C) == ["store 0x0000000000001000/16 := 0x00000000000000000000000000000000", "done"]

/-! ### `movups` (two 8-byte pieces, not single-copy atomic): a fault on the 16-byte location -/

#guard [C, 0x1000].all fun a => ev (aI cfg) (st "movups (%rdi),%xmm0" a) == mixedLo
#guard [C, 0x1000].all fun a => ev (aI cfg) (st "movups %xmm0,(%rdi)" a) == mixedLo

/-! ### An 8-byte load or CAS on one half: a fault, coloured or not -/

#guard [C, 0x1000].all fun a =>
  ev (aI cfg) (st "movq (%rdi),%rax" a) == mixedLo && ev (aI cfg) (st "movq 8(%rdi),%rax" a) == mixedHi &&
  ev (aI cfg) (st "lock cmpxchgq %rcx,(%rdi)" a) == mixedLo && ev (aI cfg) (st "lock cmpxchgq %rcx,8(%rdi)" a) == mixedHi

/-! ### Empty declarations, with or without `pairUndeclOne` -/

def es : List Decls := [{}, { pairUndeclOne := true }]

#guard es.all fun d => [C, 0x1000].all fun a =>
  ["lock cmpxchg16b (%rdi)", "movdqa (%rdi),%xmm0", "movdqa %xmm0,(%rdi)"].all fun p =>
    locs (ev (aI cfg) (st p a d)) == ["0x0000000000001000/16"]
#guard es.all fun d => [C, 0x1000].all fun a =>
  ["movups (%rdi),%xmm0", "movups %xmm0,(%rdi)"].all fun p =>
    locs (ev (aI cfg) (st p a d)) == ["0x0000000000001000/8", "0x0000000000001008/8"]
#guard es.all fun d => [C, 0x1000].all fun a =>
  locs (ev (aI cfg) (st "movq (%rdi),%rax" a d)) == ["0x0000000000001000/8"] &&
  locs (ev (aI cfg) (st "movq 8(%rdi),%rax" a d)) == ["0x0000000000001008/8"] &&
  locs (ev (aI cfg) (st "lock cmpxchgq %rcx,(%rdi)" a d)) == ["0x0000000000001000/8"] &&
  locs (ev (aI cfg) (st "lock cmpxchgq %rcx,8(%rdi)" a d)) == ["0x0000000000001008/8"]

end AliasPairTestX64
