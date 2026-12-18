/-!
# Certificate tables: root maps, block successors, restart descriptors (format only)

The data types of the three tables a
certificate will carry once a consumer (the collector track, inline allocation) needs them. Nothing
here is emitted: no emitter, runtime or trusted file reads these types. Where the tables will live in
the image (`.rodata` or a section of their own) is decided when bytes are emitted.

* **Root maps** (`RootMap`), one per safe point (`SafePt`): block entries, calls (keyed at the
  call's return address, as the `scc_stackmap` entry, `Scc/IR/StackMap.lean`, whose slots are the
  map's slot part; the return address also gets its own block-entry map since a thread can be
  preempted there) and `ret` instructions. A map lists the locations (`Loc`: a machine register by number, or a frame slot by
  signed byte offset from the frame record) that hold a heap reference or a stack address
  (`Tag`), and the derived-pointer pairs (`Derived`: a derived heap address and the location of its
  base, both live at the safe point).
* **Block successors** (`Succs`): per block entry, the addresses of the safe points control reaches
  next, and the functions a tail jump enters (by symbol: their entries; at most two in all for a
  conditional branch; none after `ret` or a trap).
* **Restart descriptors** (`Rseq`): `(start, commit, restart, fail, kind)` per inline restartable
  sequence. A torn-read window is one: `start` its word load `S`, `commit` the instruction after its
  final jump `C`, `restart` its observation `R` (the instruction just before `S`), `fail` the final
  jump's target `F` (outside `[R, C]`, so a debugger can step over the window without decoding it), with a
  sequence-start map at `R` (`Tables.windowsShape`, `Tables.g2Ok`). scc emits none yet: its
  frontend refuses `validate`, so its tables have none (`Tables.g1Ok`).

Addresses are byte offsets from the start of the text (as `Scc.Sem.X64.Asm.labelOffs`), so that the
tables do not depend on where the text is linked. Registers are numbered by ISA (`Loc.reg`): x64
`%rax` = 0 … `%r15` = 15 in encoding order; AArch64 `x0` … `x30` = 0 … 30.

Untrusted: the theorem does not depend on these tables yet. A failed check fails a certificate,
it never makes one unsound.
-/

namespace Scc.Cert.Maps

/-- A location that may hold a root at a safe point. -/
inductive Loc where
  /-- A machine register, by its ISA number. -/
  | reg (n : Nat)
  /-- A frame slot: the 8-byte word at this signed byte offset from the frame record
  (x64 `%rbp`, AArch64 `x29`). At a frameless function entry, where the record does not exist
  yet, the offset is from the record the prologue will build (x64 `sp - 8`, AArch64
  `sp - 16`): there only the stack parameters are slots, at `16 + 8j`. -/
  | slot (off : Int)
  deriving Repr, BEq, DecidableEq, Inhabited, Hashable

/-- What a location holds. -/
inductive Tag where
  /-- A heap reference (the collector traces and may rewrite it). -/
  | heap
  /-- A stack address (the stack move rewrites it). -/
  | stack
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A derived heap address: `derived` holds an address inside (or one past) the object whose
base `base` holds. Both are live at the safe point. -/
structure Derived where
  derived : Loc
  base : Loc
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The kind of a safe point. -/
inductive Kind where
  /-- The first instruction of a basic block. -/
  | blockEntry
  /-- A call, keyed at its return address (the address of the instruction after the call
  instruction, where a thread stopped in the callee resumes). Its slot part equals the
  `scc_stackmap` entry keyed at the same address, which is also a block entry with a map of its
  own (listed after the call's). -/
  | call
  /-- A `ret` instruction (its own address). -/
  | ret
  /-- The `start` of an armed restartable sequence (none yet). -/
  | seqStart
  deriving Repr, BEq, DecidableEq, Inhabited

/-- A safe point: its kind and its address (byte offset from the start of the text). -/
structure SafePt where
  kind : Kind
  addr : Nat
  deriving Repr, BEq, DecidableEq, Inhabited

/-- **A root map**: the tagged locations and the derived pairs at one safe point, and whether the
function's own frame record is absent there (`frameless`: at the function's entry, before the
prologue sets the record up, and at every `ret`, after the epilogue tore it down; the reader then
finds the caller's frame record in the frame pointer, and the return address on the stack (x64)
or in the link register (AArch64)). The bit is exactly `kind = ret`, or the function's entry
(`FnTags.paramPts`'s first label), as `Scc.Cert.Maps.fnMapsW` sets it: the reader reads only the
bit, never the kind, to tell a frameless point. A slot root at a frameless entry is relative to
the frame record the prologue will build (x64 `sp - 8`, AArch64 `sp - 16`; `Loc.slot`); a `ret`
map lists no slot. -/
structure RootMap where
  pt : SafePt
  roots : List (Loc × Tag)
  derived : List Derived := []
  frameless : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The number of a kind in the serialised tables. -/
def Kind.num : Kind → Nat
  | .blockEntry => 0
  | .call => 1
  | .ret => 2
  | .seqStart => 3

/-- **The kind word of a map** in the serialised tables: the kind's number, plus 256 if the point
is frameless (bit 8). -/
def RootMap.kindWord (m : RootMap) : Nat := m.pt.kind.num + 256 * (if m.frameless then 1 else 0)

/-- **A block's successors**: the safe-point addresses control reaches from the block entered at
`addr` without passing another block entry (`next`), and the functions it enters by a tail jump
(`tail`: their symbols, whose entries are the successors; a name needs no rebasing, so a slice's
tables keep their own coordinates). At most two in all. In the bytes a tail name is one more
successor word, its label (`Scc.Cert.Maps.tableItems`). -/
structure Succs where
  addr : Nat
  next : List Nat
  tail : List String := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- **What a restart descriptor describes**, so that a reader (the checker, the kernel's
rewind) treats each entry by its kind. -/
inductive RseqKind where
  /-- A torn-read window: `restart` is its observation, the instruction just before `start`;
  the range has no store (`windowsOk`). -/
  | window
  /-- An inline allocation sequence: the range ends with its commit store. Reserved: no
  table admits one yet (`Tables.windowsShape` refuses it). -/
  | alloc
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The number of a descriptor kind in the serialised tables. -/
def RseqKind.num : RseqKind → Nat
  | .window => 0
  | .alloc => 1

/-- **A restart descriptor**: an armed sequence `[start, commit)`, restarted at `restart`, left at
`fail` when it fails (a window's final jump target), of kind `kind`. -/
structure Rseq where
  start : Nat
  commit : Nat
  restart : Nat
  fail : Nat
  kind : RseqKind := .window
  deriving Repr, BEq, DecidableEq, Inhabited

/-- **The tables of one text.** Each list is sorted by address, as a reader would search it by
bisection. -/
structure Tables where
  maps : List RootMap
  succs : List Succs
  rseq : List Rseq := []
  deriving Repr, BEq, DecidableEq, Inhabited

/-- Sorted strictly ascending (by the given key). -/
def sortedBy {α : Type} (key : α → Nat) : List α → Bool
  | a :: b :: rest => key a < key b && sortedBy key (b :: rest)
  | _ => true

/-- The format's shape conditions, independent of the text: the successor and descriptor tables
strictly sorted by address (the root maps are sorted by address but may repeat one: a block entry
can also be a call's return address), at most two successors per block (addresses and tail names
together), and each descriptor a
non-empty range whose restart point lies outside it. -/
def Tables.shapeOk (t : Tables) : Bool :=
  sortedBy Succs.addr t.succs &&
  t.succs.all (fun s => s.next.length + s.tail.length ≤ 2) &&
  sortedBy Rseq.start t.rseq &&
  t.rseq.all (fun r => r.start < r.commit && !(r.start ≤ r.restart && r.restart < r.commit))

/-- **At most two maps at one address, and then a call's and a block entry's**, in that order (a
call's return address is also a block entry): no other kinds share an address, so a reader picks
by the kind at a shared address only between those two. -/
def dupsOk : List RootMap → Bool
  | a :: b :: rest =>
    (a.pt.addr != b.pt.addr ||
      (a.pt.kind == .call && b.pt.kind == .blockEntry &&
        (rest.head?.all fun c => c.pt.addr != b.pt.addr))) && dupsOk (b :: rest)
  | _ => true

/-- scc emits no restartable sequence yet; the maps share an address only as `dupsOk` allows. -/
def Tables.g1Ok (t : Tables) : Bool := t.shapeOk && t.rseq.isEmpty && dupsOk t.maps

/-- **No map key inside `[lo, hi)`** (a window's `[start, commit)`). -/
def noKeyIn (ms : List RootMap) (lo hi : Nat) : Bool :=
  ms.all fun m => !(lo ≤ m.pt.addr && m.pt.addr < hi)

/-- **Descriptors that do not overlap**: each commit at most the next restart point, so that a
reader that searches by restart point (the runtime's rewind) finds the descriptor whose `[restart, commit)` holds
an address. -/
def rseqDisjoint : List Rseq → Bool
  | a :: b :: rest => a.commit ≤ b.restart && rseqDisjoint (b :: rest)
  | _ => true

/-- **The table side of a torn-read window** (the text side is `windowsOk`, MapsCheckX64 and
MapsCheckA64): every descriptor is a window (an allocation sequence is refused until inline allocation exists), and
restarts strictly before its start (the observation `R` is the
instruction just before `S`), fails outside `[restart, commit]` (`F` is neither in the window nor
`C`), the descriptors do not overlap, no map is keyed inside a
descriptor's `[start, commit)` (no safe point, call or allocation in the window), and the
sequence-start maps are exactly one per descriptor, at its restart point, none frameless. -/
def Tables.windowsShape (t : Tables) : Bool :=
  t.rseq.all (fun r => r.kind == .window && r.restart < r.start &&
    !(r.restart ≤ r.fail && r.fail ≤ r.commit) && noKeyIn t.maps r.start r.commit) &&
  rseqDisjoint t.rseq &&
  (t.maps.filter (·.pt.kind == .seqStart)).map (·.pt.addr) == t.rseq.map (·.restart) &&
  t.maps.all (fun m => m.pt.kind != .seqStart || !m.frameless)

/-- **The format's shape with torn-read windows**: `shapeOk`, `dupsOk` (so a sequence-start map
shares its address with no other map: a window does not start a block) and `windowsShape`.
Without descriptors and sequence-start maps it is `g1Ok` (`g1Ok_g2Ok`). -/
def Tables.g2Ok (t : Tables) : Bool := t.shapeOk && dupsOk t.maps && t.windowsShape

/-! ## Window labels

A torn-read window's four reserved labels, `.Lscc_tw.<part>.<id>` (part `R`, `S`, `C` or `F`), which
both ISAs' window checks read (`Scc.Cert.MapsX64.windowsOk`, `Scc.Cert.MapsA64.windowsOk`). -/

/-- The reserved prefix of window labels, as bytes. -/
def twPre : List UInt8 := ".Lscc_tw.".toUTF8.data.toList

/-- **A window label**: its part (`R`, `S`, `C` or `F`, as the byte) and its id, if `l` is
`.Lscc_tw.<part>.<id>` with a non-empty id. -/
def twLabel? (l : String) : Option (UInt8 × String) :=
  let b := l.toUTF8.data.toList
  if twPre.isPrefixOf b then
    match b.drop twPre.length with
    | c :: dot :: rest =>
      if dot == 46 && (c == 82 || c == 83 || c == 67 || c == 70) && !rest.isEmpty then
        (String.fromUTF8? (ByteArray.mk rest.toArray)).map (c, ·)
      else none
    | _ => none
  else none

/-- The window label of part `p` and id `id`. -/
def twName (p id : String) : String := ".Lscc_tw." ++ p ++ "." ++ id

/-- Every tail name of the tables is one of the function symbols `names`. -/
def Tables.tailsIn (t : Tables) (names : List String) : Bool :=
  t.succs.all fun s => s.tail.all names.contains

/-! ## Tests -/

/-- info: true -/
#guard_msgs in
#eval ({ maps := [], succs := [⟨0, [8, 16], []⟩, ⟨8, [], []⟩] } : Tables).g1Ok

/-- info: false -/
#guard_msgs in
#eval ({ maps := [], succs := [⟨8, [], []⟩, ⟨0, [], []⟩] } : Tables).g1Ok

-- A tail name counts as a successor: two addresses and a name are too many.
#guard ({ maps := [], succs := [⟨0, [8], ["f"]⟩] } : Tables).g1Ok
#guard !({ maps := [], succs := [⟨0, [8, 16], ["f"]⟩] } : Tables).g1Ok
#guard ({ maps := [], succs := [⟨0, [8], ["f"]⟩] } : Tables).tailsIn ["g", "f"]
#guard !({ maps := [], succs := [⟨0, [8], ["f"]⟩] } : Tables).tailsIn ["g"]

/-- info: false -/
#guard_msgs in
#eval ({ maps := [], succs := [], rseq := [{ start := 0, commit := 4, restart := 8, fail := 12 }] } : Tables).g1Ok

-- A call's and a block entry's map at one address are allowed, in that order; a `ret`'s and a
-- block entry's, a block entry before a call, or three maps at one address are not.
#guard dupsOk [{ pt := ⟨.call, 8⟩, roots := [] }, { pt := ⟨.blockEntry, 8⟩, roots := [] },
  { pt := ⟨.ret, 12⟩, roots := [], frameless := true }]
#guard !dupsOk [{ pt := ⟨.blockEntry, 8⟩, roots := [] }, { pt := ⟨.ret, 8⟩, roots := [] }]
#guard !dupsOk [{ pt := ⟨.blockEntry, 8⟩, roots := [] }, { pt := ⟨.call, 8⟩, roots := [] }]
#guard !dupsOk [{ pt := ⟨.call, 8⟩, roots := [] }, { pt := ⟨.blockEntry, 8⟩, roots := [] },
  { pt := ⟨.blockEntry, 8⟩, roots := [] }]
-- The kind word: bit 8 is the frame state.
#guard ({ pt := ⟨.ret, 12⟩, roots := [], frameless := true } : RootMap).kindWord == 258
#guard ({ pt := ⟨.blockEntry, 0⟩, roots := [], frameless := true } : RootMap).kindWord == 256
#guard ({ pt := ⟨.call, 8⟩, roots := [] } : RootMap).kindWord == 1

/-- A one-window toy: descriptor `(start 8, commit 20, restart 4, fail 24)`, its sequence-start map at 4. -/
def winToy : Tables :=
  { maps := [{ pt := ⟨.blockEntry, 0⟩, roots := [] }, { pt := ⟨.seqStart, 4⟩, roots := [(.reg 3, .heap)] },
             { pt := ⟨.blockEntry, 20⟩, roots := [] }], succs := [], rseq := [{ start := 8, commit := 20, restart := 4, fail := 24 }] }
def ssMap (a : Nat) : RootMap := { pt := ⟨.seqStart, a⟩, roots := [] }
#guard winToy.g2Ok && !winToy.g1Ok
-- Refused: no sequence-start map, one at another address, a map keyed inside, a frameless one,
-- restart after start, overlapping descriptors, a sequence start at a block entry, a
-- sequence-start map with no descriptor.
#guard !({ winToy with maps := [] }).g2Ok
#guard !({ winToy with maps := [ssMap 0] }).g2Ok
#guard !({ winToy with maps := [ssMap 4, { pt := ⟨.blockEntry, 12⟩, roots := [] }] }).g2Ok
#guard !({ winToy with maps := [{ ssMap 4 with frameless := true }] }).g2Ok
#guard !({ winToy with maps := [ssMap 24], rseq := [{ start := 8, commit := 20, restart := 24, fail := 28 }] }).g2Ok
#guard !({ winToy with maps := [ssMap 4, ssMap 12], rseq := [{ start := 8, commit := 20, restart := 4, fail := 40 }, { start := 16, commit := 28, restart := 12, fail := 40 }] }).g2Ok
-- win_overlap_r: the next restart point inside the previous window (S_2 = C_1, R_2 = C_1 − 4).
#guard !({ winToy with maps := [ssMap 4, ssMap 16], rseq := [{ start := 8, commit := 20, restart := 4, fail := 40 }, { start := 20, commit := 32, restart := 16, fail := 40 }] }).g2Ok
-- The fail point inside [restart, commit] (at R, inside, at C) is refused; before R it is accepted.
#guard !({ winToy with rseq := [{ start := 8, commit := 20, restart := 4, fail := 4 }] }).g2Ok
#guard !({ winToy with rseq := [{ start := 8, commit := 20, restart := 4, fail := 12 }] }).g2Ok
#guard !({ winToy with rseq := [{ start := 8, commit := 20, restart := 4, fail := 20 }] }).g2Ok
#guard ({ winToy with rseq := [{ start := 8, commit := 20, restart := 4, fail := 0 }] }).g2Ok
#guard !({ winToy with maps := [{ pt := ⟨.blockEntry, 4⟩, roots := [] }, ssMap 4] }).g2Ok
#guard !({ winToy with rseq := [] }).g2Ok
-- An allocation sequence is refused.
#guard !({ winToy with rseq := [{ start := 8, commit := 20, restart := 4, fail := 24, kind := .alloc }] }).g2Ok
-- Two disjoint windows are accepted.
#guard ({ winToy with maps := [ssMap 4, ssMap 24], rseq := [{ start := 8, commit := 20, restart := 4, fail := 44 }, { start := 28, commit := 40, restart := 24, fail := 44 }] }).g2Ok

/-- **Without windows, `g2Ok` is `g1Ok`**: tables with no sequence-start map. -/
theorem g1Ok_g2Ok (t : Tables) (hs : t.maps.all (fun m => m.pt.kind != .seqStart) = true) :
    t.g1Ok = true → t.g2Ok = true := by
  intro h
  simp only [Tables.g1Ok, Bool.and_eq_true] at h
  obtain ⟨⟨hsh, hr⟩, hd⟩ := h
  have hr' : t.rseq = [] := List.isEmpty_iff.mp hr
  have hm : ∀ m ∈ t.maps, (m.pt.kind == .seqStart) = false := by
    intro m hm'
    have := List.all_eq_true.mp hs m hm'
    simpa [bne] using this
  have hf : t.maps.filter (·.pt.kind == .seqStart) = [] := by
    rw [List.filter_eq_nil_iff]
    intro m hm'
    simp [hm m hm']
  have hk : t.maps.all (fun m => m.pt.kind != .seqStart || !m.frameless) = true := by
    rw [List.all_eq_true]
    intro m hm'
    simp [bne, hm m hm']
  simp [Tables.g2Ok, Tables.windowsShape, hsh, hd, hr', hf, hk, rseqDisjoint]

theorem empty_g1Ok : ({ maps := [], succs := [] } : Tables).g1Ok = true := by decide

/-- info: 'Scc.Cert.Maps.empty_g1Ok' depends on axioms: [propext] -/
#guard_msgs in
#print axioms empty_g1Ok

end Scc.Cert.Maps
