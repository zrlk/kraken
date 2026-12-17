/-
Promising-ARM/RISC-V for Kraken: basic types.

This is the ISA-generic weak-memory layer of Kraken, after Pulte,
Pichon-Pharabod, Kang, Lee and Hur, "Promising-ARM/RISC-V: a simpler and
faster operational concurrency model" (PLDI 2019), appendix A. A thread is an
ISA interpreter (Kraken's `Executable.step` for x64 or AArch64) that emits
memory *events*; this layer interprets the events against a global
timestamped memory and per-thread views.

The ISA is abstracted by `Promising.ISA`: how to fetch and run one
instruction as an event tree, and the syntactic register dependencies of an
instruction. Architecture-specific choices that the paper makes with its
`a ∈ {ARM, RISC-V}` flag, together with the x86-TSO instantiation, are an
`Arch` profile.

The single-threaded semantics of the ISAs is untouched by this layer: shared
memory is simply left out of a thread's `dmem`, so every shared access reaches
this layer as the `nonmem_*`/`sync_*`/`rmw`/`fence` effect the ISA already
emits for unmapped memory.

Values and widths. Handoff note:
- A value is a `Val`, a `BitVec 128` payload: the access value zero-extended,
  so the bits above its width are zero. The width is not stored next to the
  payload: it is the `bytes` of the `Loc` the value travels with (every event
  and message carries one), so the two cannot disagree. Adapters store
  `v.setWidth 128` and load `v.setWidth w.bits`.
- A `Loc` is a footprint `(addr, bytes)` compared structurally. Adapters emit
  the real access footprint (`bytes` ∈ 1, 2, 4, 8, 16). `bytes = 0` is an
  *unsized* location: width-agnostic, every access width reaches the same
  location (herd's non-mixed default, which ignores access sizes). It is
  only ever created by a declaration, never by an access.
- Declarations (`Decls`) are the locations a test or program names. An
  access is resolved against them (`Decls.resolve`) before it becomes an
  event: a declared location is reached only at its own width (or at any
  width if unsized); an access at another width to a declared address, or
  overlapping a sized declaration at another address, is reported as a
  mixed-size fault rather than silently becoming another location.
- Pitfall: `Memory.initVal` looks a location up by structural equality and
  falls back to `0`. Build `Memory.init` from the same declarations as the
  adapters' `Decls` (`Decls.initMem`), so that every access to a declared
  location resolves to exactly the `Loc` the initial value is stored under.
- Two *undeclared* footprints that overlap (e.g. a 4-byte and an 8-byte
  access to an address no declaration names) are two locations to
  `resolve`, which does not see the memory; the explorer reports the second
  one as mixed-size (`Machine.overlapFault`). The merged link
  (`SeqLink*`) excludes such accesses by its layout condition
  `SharedLayout.Ok`.
- The litmus and `.kl` front ends (`Kraken/Litmus/Layout.lean`) declare
  every symbol: at its C type's width if the test types it (strict mode),
  otherwise unsized, in legacy mode if the test types no location.
- The model stays non-mixed-size: the rules never split or merge values.
-/
import Kraken.MemKinds

namespace Kraken.Promising

/-! ## Timestamps, views, locations, memory -/

/-- A timestamp: the position of a write in the global memory. `0` is the
initial write of every location. -/
abbrev Time := Nat

/-- A view is a timestamp: the latest write a thread (or register) has
"seen", in the sense that a later read must not observe anything older. -/
abbrev View := Nat

/-- A location is a footprint: an address and a width in bytes. Two accesses
are to the same location iff footprints are equal. `bytes = 0` is an
*unsized* location, which every access width reaches (see the header and
`Decls.resolve`); an access at another width to a declared location, or one
overlapping a sized declaration, is reported as mixed-size by
`Decls.resolve` (herd's non-mixed-size default). -/
structure Loc where
  addr : BitVec 64
  bytes : Nat
  deriving Repr, DecidableEq, Hashable, Inhabited

instance : Ord Loc where
  compare a b := (compare a.addr.toNat b.addr.toNat).then (compare a.bytes b.bytes)

/-- A value: a 128-bit payload, the access value zero-extended. Its width is
the `bytes` of its location (1, 2, 4, 8 or 16; any width up to 16 for an
unsized location). -/
abbrev Val := BitVec 128

/-- Values hash by their low 64 bits (the hash of a 64-bit `BitVec`). Core's
`BitVec` hash for widths above 64 shifts and truncates, i.e. does bignum
arithmetic, on every call, and the explorer hashes every message of every
configuration it visits: with core's hash the LockFree runs took about 30%
longer. -/
scoped instance (priority := high) instHashableVal : Hashable Val := ⟨fun v => v.toNat.toUInt64⟩

/-- The direction of a device access (an arrival at a peripheral). -/
inductive DevDir | rd | wr
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

/-- The tag of a device arrival: the peripheral (its base address) and the
direction. -/
structure DevTag where
  periph : BitVec 64
  dir : DevDir
  deriving Repr, DecidableEq, Hashable, Inhabited

/-- A write message. `dev` is `some` for an arrival at a peripheral (a device
read or write, `Thread.lean`); every other message has `dev = none`. -/
structure Msg where
  loc : Loc
  val : Val
  tid : Nat
  dev : Option DevTag := none
  deriving Repr, DecidableEq, Hashable, Inhabited

/-- The global memory: `mem[i]` is the message at timestamp `i + 1`.
Timestamp `0` is the initial state, held separately. -/
structure Memory where
  init : List (Loc × Val)
  msgs : Array Msg
  deriving Repr, BEq, Hashable, Inhabited

namespace Memory

/-- The latest timestamp in memory, `|M|`. -/
def last (m : Memory) : Time := m.msgs.size

/-- The message at timestamp `t ≥ 1`. -/
def get? (m : Memory) (t : Time) : Option Msg :=
  if t = 0 then none else m.msgs[t - 1]?

/-- The initial value of a location: as declared, else `0`. -/
def initVal (m : Memory) (l : Loc) : Val :=
  ((m.init.find? (·.1 == l)).map (·.2)).getD 0

/-- `read(M, l, t)`: the value a read of `l` at timestamp `t` returns, if `t`
is a write to `l` (or the initial write). -/
def read? (m : Memory) (l : Loc) (t : Time) : Option Val :=
  if t = 0 then some (m.initVal l)
  else match m.get? t with
    | some w => if w.loc == l then some w.val else none
    | none => none

/-- Is there a write to `l` with timestamp in `(lo, hi]`? -/
def writeIn (m : Memory) (l : Loc) (lo hi : Time) : Bool :=
  (List.range (hi - lo)).any fun i =>
    match m.get? (lo + i + 1) with
    | some w => w.loc == l
    | none => false

/-- `atomic(M, l, tid, tr, tw)`: an exclusive write to `l` at `tw` by `tid`
paired with an exclusive read at `tr` is atomic iff, when `tr` was a write
to `l`, every write to `l` strictly between them is by `tid`. -/
def atomic (m : Memory) (l : Loc) (tid : Nat) (tr tw : Time) : Bool :=
  match m.read? l tr with
  | none => true
  | some _ =>
    (List.range (tw - tr - 1)).all fun i =>
      match m.get? (tr + i + 1) with
      | some w => w.loc != l || w.tid == tid
      | none => true

/-- Append a message; its timestamp is the new `last`. -/
def append (m : Memory) (w : Msg) : Memory × Time :=
  ({ m with msgs := m.msgs.push w }, m.msgs.size + 1)

/-- The final value of every location: the last write, else the initial value. -/
def finalVal (m : Memory) (l : Loc) : Val :=
  match m.msgs.findRev? (·.loc == l) with
  | some w => w.val
  | none => m.initVal l

/-- Every location mentioned by the initial state or any message. -/
def locs (m : Memory) : List Loc :=
  (m.init.map (·.1) ++ m.msgs.toList.map (·.loc)).eraseDups

end Memory

/-! ## Declared locations -/

/-- The locations a test or program declares, and how an access to an
address no declaration names is resolved. The adapters resolve every access
against these (`resolve`) before it becomes an event. -/
structure Decls where
  /-- Declared locations, pairwise disjoint; `bytes = 0` is unsized. -/
  locs : List Loc := []
  /-- Legacy mode (herd's non-mixed default, today's litmus front ends): an
  undeclared address is an unsized location. Otherwise (strict, the default)
  an undeclared access is its own footprint. -/
  unsizedDefault : Bool := false
  /-- Opt-in (off by default), read by the AArch64 adapter only: in strict
  mode an `X`-register pair access (`LDP`/`STP`/`LDXP`/`STXP`/`CASP`) at a
  16-aligned address whose 16 bytes no declaration touches is one access of
  the 16-byte footprint, as an aligned 16-byte x86-64 access is with no
  declarations (`Kraken.Promising.AArch64.pairIsOneLoc`, `caspIsOneLoc`).
  It adds no mixed-size semantics: an 8-byte access to either half of such a
  granule is still its own footprint, an independent location, with no
  fault. A client that sets the flag must keep each granule at one footprint
  over the whole run, initial memory included (footprint stability); nothing
  may set the flag until that is proved for the client
  (`Kraken/Litmus/KNOWN_GAPS.md`, "Gaps of `Reachable`"). -/
  pairUndeclOne : Bool := false
  /-- Read by the AArch64 adapter only: the accesses are FEAT_LSE2's, so a
  scalar or atomic access is single-copy atomic when its bytes lie in one
  16-byte-aligned block (`Kraken.Promising.AArch64.atomicOK`). Set by
  `Kraken.Promising.AArch64.isaLSE2`, never by a client. -/
  lse2 : Bool := false
  deriving Repr, BEq, Hashable, Inhabited

namespace Decls

/-- Do the byte ranges `[a, a + n)` and `[b, b + m)` share a byte? -/
def overlaps (a : BitVec 64) (n : Nat) (b : BitVec 64) (m : Nat) : Bool :=
  a.toNat < b.toNat + m && b.toNat < a.toNat + n

/-- The location an access of `n` bytes at `addr` reaches, or a mixed-size
report:
- a declaration at `addr` of width `n`, or an unsized one, is the location
  (an unsized location is reached at any width up to 8 bytes; a wider access
  is reported, since an unsized location's values have no width to check
  it against: a 16-byte location must be declared with a 16-byte type);
- a declaration at `addr` of another width, or a sized declaration
  overlapping `[addr, addr + n)` at another address, is a mixed-size access;
- otherwise the access is undeclared: an unsized location in legacy mode
  (`unsizedDefault`), else its own footprint `⟨addr, n⟩`.

In strict mode two *undeclared* footprints at the same address (or
overlapping) with different widths become distinct locations here; the
explorer reports the access that overlaps a footprint already in memory
(`Machine.overlapFault`), since that needs the memory, which `resolve` does
not see. -/
def resolve (ds : Decls) (addr : BitVec 64) (n : Nat) : Except String Loc :=
  let here (b : BitVec 64) : String := s!"0x{b.toHex}"
  match ds.locs.find? (·.addr == addr) with
  | some l =>
    if l.bytes == n then .ok l
    else if l.bytes == 0 then
      if n ≤ 8 then .ok l
      else .error s!"mixed-size access: {n} bytes at {here addr}, declared unsized"
    else .error s!"mixed-size access: {n} bytes at {here addr}, declared {l.bytes} bytes"
  | none =>
    match ds.locs.find? (fun l => l.bytes != 0 && overlaps l.addr l.bytes addr n) with
    | some l =>
      .error s!"mixed-size access: {n} bytes at {here addr} overlaps the location of {l.bytes} bytes at {here l.addr}"
    | none =>
      if ds.unsizedDefault then
        if n ≤ 8 then .ok { addr, bytes := 0 }
        else .error s!"mixed-size access: {n} bytes at {here addr}, declared unsized"
      else .ok { addr, bytes := n }

/-- The declarations of an initial memory, plus further locations declared
without an initial value (initially `0`). Building `Memory.init` and the
adapters' `Decls` from one list keeps `Memory.initVal` from missing a
declared location. -/
def ofInit (init : List (Loc × Val)) (extra : List Loc := []) (unsizedDefault : Bool := false) : Decls :=
  { locs := (init.map (·.1) ++ extra).eraseDups, unsizedDefault }

/-- Strict, no declarations: every access is its own footprint. -/
theorem resolve_empty (addr : BitVec 64) (n : Nat) : resolve {} addr n = .ok { addr, bytes := n } := rfl

end Decls

/-- info: [Except.ok { addr := 0x0000000000001000#64, bytes := 8 },
 Except.error "mixed-size access: 4 bytes at 0x0000000000001000, declared 8 bytes",
 Except.error "mixed-size access: 4 bytes at 0x0000000000001004 overlaps the location of 8 bytes at 0x0000000000001000",
 Except.ok { addr := 0x0000000000001100#64, bytes := 0 },
 Except.ok { addr := 0x0000000000001100#64, bytes := 0 },
 Except.error "mixed-size access: 16 bytes at 0x0000000000001100, declared unsized",
 Except.ok { addr := 0x0000000000002000#64, bytes := 4 }] -/
#guard_msgs in
#eval
  let ds : Decls := { locs := [⟨0x1000, 8⟩, ⟨0x1100, 0⟩] }
  [ds.resolve 0x1000 8, ds.resolve 0x1000 4, ds.resolve 0x1004 4, ds.resolve 0x1100 4, ds.resolve 0x1100 8,
   ds.resolve 0x1100 16, ds.resolve 0x2000 4]

-- Legacy mode: undeclared addresses are unsized; a 16-byte access to one is reported.
/-- info: [Except.ok { addr := 0x0000000000002000#64, bytes := 0 },
 Except.error "mixed-size access: 16 bytes at 0x0000000000002000, declared unsized"] -/
#guard_msgs in
#eval
  let ds : Decls := { unsizedDefault := true }
  [ds.resolve 0x2000 4, ds.resolve 0x2000 16]

/-! ## Device windows

Memory-mapped peripherals, after the Arm ARM (DDI 0487 M.d) B2.4.1.1 "Peripheral
arrival order" (p. B2-288) and B2.10.2 "Device memory" (pp. B2-323 to B2-328), and
the x86 UC memory type (Intel SDM Vol. 3A §14.3, p. 14-6).

A *device window* is an address range of one peripheral; the peripheral is named by
its base address `periph`. An access inside a window does not touch shared memory:
it *arrives* at the peripheral. Every arrival, read or write, is a message at the
register's own location and width, tagged with the peripheral and the direction
(`Msg.dev = some ⟨periph, dir⟩`). So:
- the Peripheral arrival order of a peripheral, "a total order on all Memory Read
  Effects and Memory Write Effects to that peripheral" (B2-288), is the timestamp
  order of the messages tagged with it (`devTrace`);
- non-Reordering program order (B2-288, first clause; B2-327) is the thread's
  per-peripheral view `Views.pcoh`: every own access to the peripheral arrives
  above it and raises it;
- a device read is the `EvTree.devRead` event and a device write the
  `EvTree.devWrite` event (`Thread.lean`, `devSuccs`); a read's value is any of the
  window's `vals` (B2-288: values read "might not correspond to the last data
  value written"). Both may be promised.
- a store never fulfils an arrival and every message a store writes is untagged
  (`writeSuccs`); a load never reads an arrival because every CPU access an
  adapter builds lies outside the windows and every arrival inside one
  (`DevWin.WF`, `devAccess`). Windows are checked without 64-bit wrap-around
  (`Nat`), so `DevWin.WF` also requires that they do not wrap past the top of
  the address space and stay out of the first 64 bytes, where the wrapped pieces
  of an access land (limits: `Kraken/Litmus/KNOWN_GAPS.md`, "Address
  wrap-around").

Only non-Gathering, non-Reordering types are modelled: one access is one arrival
(no gathering, B2-288, B2-325/326). Gathering and Reordering types, Normal
Non-cacheable peripherals, mismatched XS attributes and DSB completion are not.

Speculation. B2-324: "Speculative data accesses are not permitted to any memory
location with any Device memory attribute." The reading trusted here for AArch64:
a device access arrives only on a path the thread takes. An early arrival is a
promise, and a promise must be certified by the thread's own run from the current
memory, so a device access after a branch on a value the thread cannot yet read
is not promised early. A device access's bound does not take the branch itself
(no `vCAP` in a device read's bound).

Open: the model treats Device-nGnRE and Device-nGnRnE alike, so a later access may
become visible before an earlier nGnRE write arrives. This relies on the note on
early write acknowledgement for nGnRE (B2-289); the alternative is to admit only
nGnRnE windows.
-/

/-- The device memory types modelled: Arm Device-nGnRnE and Device-nGnRE (B2.10.2,
B2-323) and x86 UC (SDM 14-6). All are non-Gathering and non-Reordering. -/
inductive DevAttr | nGnRnE | nGnRE | uc
  deriving Repr, BEq, DecidableEq, Hashable, Inhabited

/-- The values a device read may return. `any`: every value of the access width,
the semantics; never enumerated by the explorer (`DevWin.Exec`). `some vs`: a
finite oracle, for exploration. -/
inductive DevVals | any | some (vs : List Val)
  deriving Repr, Inhabited

/-- A device window `[base, base + len)` of the peripheral whose base address is
`periph`. A peripheral (one Arm peripheral of IMPLEMENTATION DEFINED size, B2-288,
B2-325) may have several windows. -/
structure DevWin where
  base : BitVec 64
  len : Nat
  periph : BitVec 64
  attr : DevAttr
  vals : DevVals := .any
  deriving Repr, Inhabited

namespace DevWin

/-- `[addr, addr + n)` lies inside the window. -/
def contains (w : DevWin) (addr : BitVec 64) (n : Nat) : Bool :=
  w.base.toNat ≤ addr.toNat && addr.toNat + n ≤ w.base.toNat + w.len

/-- The explorer may run these windows: every window has a finite oracle. -/
def Exec (dw : List DevWin) : Bool :=
  dw.all fun w => match w.vals with | .any => false | .some _ => true

/-- Well-formed windows for declarations `ds` and initial memory `init`:
- windows are non-empty and pairwise disjoint;
- no declared location and no initialised location overlaps a window;
- windows neither wrap past the top of the address space nor lie in its first
  64 bytes. -/
structure WF (dw : List DevWin) (ds : Decls) (init : List (Loc × Val)) : Prop where
  nonempty : ∀ w ∈ dw, 0 < w.len
  disjoint : dw.Pairwise fun w w' => !Decls.overlaps w.base w.len w'.base w'.len
  declsOut : ∀ l ∈ ds.locs, ∀ w ∈ dw, !Decls.overlaps l.addr (max l.bytes 1) w.base w.len
  initOut : ∀ p ∈ init, ∀ w ∈ dw, !Decls.overlaps p.1.addr (max p.1.bytes 1) w.base w.len
  /-- A window does not wrap past the top of the address space. -/
  below : ∀ w ∈ dw, w.base.toNat + w.len ≤ 2 ^ 64
  /-- No window in the first 64 bytes: the pieces of one access (at most 64
  bytes, at `addr + off` in `BitVec 64`) wrap only into `[0, 64)`, outside every
  window. -/
  noLow : ∀ w ∈ dw, 64 ≤ w.base.toNat

end DevWin

/-- Every value of `n` bytes for `any` (the semantics; `DevWin.Exec` keeps the
explorer from reaching it), the oracle for `some`. -/
def DevVals.list : DevVals → Nat → List Val
  | .any, n => (List.range (2 ^ (8 * n))).map (BitVec.ofNat 128)
  | .some vs, _ => vs

/-- Where an access `[addr, addr + n)` goes: `.ok none` if it touches no window,
`.ok (some w)` if it lies inside window `w`, an error if it straddles a window's
boundary. -/
def devRoute (dw : List DevWin) (addr : BitVec 64) (n : Nat) : Except String (Option DevWin) :=
  match dw.find? (fun w => Decls.overlaps w.base w.len addr (max n 1)) with
  | none => .ok none
  | some w =>
    if w.contains addr n then .ok (some w)
    else .error s!"device access of {n} bytes at 0x{addr.toHex} straddles a window boundary"

theorem devRoute_nil (addr : BitVec 64) (n : Nat) : devRoute [] addr n = .ok none := rfl

/-- The arrivals in timestamp order: (peripheral, direction, register, data). The
Peripheral arrival order of `p` (B2-288) is the subsequence whose first component
is `p`. -/
def devTrace (m : Memory) : List (BitVec 64 × DevDir × Loc × Val) :=
  m.msgs.toList.filterMap fun w => w.dev.map fun d => (d.periph, d.dir, w.loc, w.val)

/-! ## Memory events

The ISA's `Effects` trees are translated into this ISA-independent tree so
that the thread rules are written once. `undef` is finite nondeterminism
(`undefined Bool` of a spurious store-exclusive failure, an unknown flag);
the translation is partial and reports anything it cannot handle as `fault`.
-/

/-- A thread's event tree for one instruction, parameterised by the ISA's
machine state `σ`. -/
inductive EvTree (σ : Type) : Type
  | done (s : σ)
  | fault (msg : String)
  | choose (n : Nat) (k : Fin n → EvTree σ)
  | load (k : LoadKind) (xcl : Bool) (loc : Loc) (ret : Val → EvTree σ)
  | store (k : StoreKind) (xcl : Bool) (loc : Loc) (v : Val) (ret : Bool → EvTree σ)
  /-- A read-modify-write. `noRet`: the value read is discarded (herd's `NoRet`
  AArch64 atomics, destination `XZR`/`WZR`): the read is not ordered by
  `fence .ld` and is never an acquire (`runTree`). Always `false` on x86. -/
  | rmw (k : RmwKind) (noRet : Bool) (loc : Loc) (op : Val → Option Val) (ret : Val → EvTree σ)
  | fence (k : FenceKind) (ret : Unit → EvTree σ)
  /-- A read of the device register `loc` (in a `DevWin`) of the peripheral whose
  base address is `periph`: the value is any of `vals`; the read arrives at the
  peripheral as the message `⟨loc, v, tid, some ⟨periph, .rd⟩⟩` (`devSuccs`). -/
  | devRead (k : LoadKind) (periph : BitVec 64) (loc : Loc) (vals : List Val) (ret : Val → EvTree σ)
  /-- A write of `v` to the device register `loc` of the peripheral `periph`: it
  arrives as the message `⟨loc, v, tid, some ⟨periph, .wr⟩⟩` (`devSuccs`). -/
  | devWrite (k : StoreKind) (periph : BitVec 64) (loc : Loc) (v : Val) (ret : Unit → EvTree σ)

namespace EvTree

/-- An access of `n` bytes at `addr`, resolved against the declarations: the
event `k` builds from the location reached, or a mixed-size fault. The ISA
adapters build every load, store and RMW through this. -/
def access {σ : Type} (ds : Decls) (addr : BitVec 64) (n : Nat) (k : Loc → EvTree σ) : EvTree σ :=
  match ds.resolve addr n with
  | .ok l => k l
  | .error m => .fault m

/-- With no declarations (strict), an access is its own footprint. -/
theorem access_empty {σ : Type} (addr : BitVec 64) (n : Nat) (k : Loc → EvTree σ) :
    access {} addr n k = k { addr, bytes := n } := rfl

/-- Is an access of `n` bytes at `addr` naturally aligned (`addr` a multiple of
`n`)? -/
def naturallyAligned (n : Nat) (addr : BitVec 64) : Bool := addr.toNat % n == 0

/-- A naturally aligned access of `n` bytes, `n` dividing `m`, lies inside one
`m`-byte-aligned block. -/
theorem naturallyAligned_block {n m : Nat} {addr : BitVec 64} (hn : n ∣ m) (hm : 0 < m)
    (h : naturallyAligned n addr = true) : addr.toNat % m + n ≤ m := by
  simp only [naturallyAligned, beq_iff_eq] at h
  obtain ⟨k, hk⟩ := hn
  have hn0 : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; simp at hk; omega)
  have h1 : (addr.toNat % m) % n = 0 := by rw [Nat.mod_mod_of_dvd _ ⟨k, hk⟩]; exact h
  obtain ⟨j, hj⟩ := Nat.dvd_of_mod_eq_zero h1
  have hlt : n * j < n * k := by rw [← hj, ← hk]; exact Nat.mod_lt _ hm
  have hjk : j + 1 ≤ k := Nat.lt_of_mul_lt_mul_left hlt
  have := Nat.mul_le_mul_left n hjk
  rw [Nat.mul_add, Nat.mul_one] at this
  omega

/-- The second 8-byte piece of an 8-aligned 16-byte access is 8-aligned. -/
theorem naturallyAligned8_add8 {a : BitVec 64} (h : naturallyAligned 8 a = true) :
    naturallyAligned 8 (a + 8#64) = true := by
  simp only [naturallyAligned, beq_iff_eq] at h ⊢
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (by decide : 8 ∣ 2 ^ 64)]
  omega

/-- A 16-aligned address (`a % 16 = 0` on bit vectors) is naturally aligned for 16 bytes. -/
theorem naturallyAligned16_of_mod {a : BitVec 64} (h : a % 16#64 = 0#64) : naturallyAligned 16 a = true := by
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_umod, BitVec.toNat_ofNat] at this
  simpa [naturallyAligned] using this

/-- The fault of a shared access that the ISA does not make one single-copy
atomic access (`rule` names the ISA's rule). -/
def unalignedSharedMsg (rule : String) (n : Nat) (addr : BitVec 64) : String :=
  s!"unaligned shared access: {n} bytes at 0x{addr.toHex} ({rule})"

/-- `access` for a scalar or atomic access, which becomes one single-copy
atomic event: a fault unless `ok`, the ISA's verdict that the hardware makes
the access single-copy atomic (`X64.atomicOK`, `AArch64.atomicOK`). Kraken does
not model a torn access; it refuses one. Accesses served by the thread's
private memory never reach this. -/
def accessChecked {σ : Type} (ok : Bool) (rule : String) (ds : Decls) (addr : BitVec 64) (n : Nat)
    (k : Loc → EvTree σ) : EvTree σ :=
  if ok then access ds addr n k else .fault (unalignedSharedMsg rule n addr)

def map {σ τ : Type} (f : σ → τ) : EvTree σ → EvTree τ
  | .done s => .done (f s)
  | .fault m => .fault m
  | .choose n k => .choose n fun i => map f (k i)
  | .load k x l ret => .load k x l fun v => map f (ret v)
  | .store k x l v ret => .store k x l v fun b => map f (ret b)
  | .rmw k nr l op ret => .rmw k nr l op fun v => map f (ret v)
  | .fence k ret => .fence k fun u => map f (ret u)
  | .devRead k p l vs ret => .devRead k p l vs fun v => map f (ret v)
  | .devWrite k p l v ret => .devWrite k p l v fun u => map f (ret u)

/-- An access of `n` bytes at `addr` routed by the device windows `dw`: `normal`
outside every window, `dev w` inside window `w`, a fault if it straddles a
window boundary (`devRoute`). -/
def devAccess {σ : Type} (dw : List DevWin) (addr : BitVec 64) (n : Nat) (normal : EvTree σ)
    (dev : DevWin → EvTree σ) : EvTree σ :=
  match devRoute dw addr n with
  | .ok none => normal
  | .ok (some w) => dev w
  | .error m => .fault m

theorem devAccess_nil {σ : Type} (addr : BitVec 64) (n : Nat) (normal : EvTree σ)
    (dev : DevWin → EvTree σ) : devAccess [] addr n normal dev = normal := rfl

/-- The tree has no device access: every tree an adapter without device windows
builds. The facts about a thread's promises and `vwNew` (`Ctx.WOrd`) hold for
such trees; a device read's arrival is bounded by the read views only. -/
def NoDev {σ : Type} : EvTree σ → Prop
  | .done _ => True
  | .fault _ => True
  | .choose _ k => ∀ i, NoDev (k i)
  | .load _ _ _ ret => ∀ v, NoDev (ret v)
  | .store _ _ _ _ ret => ∀ b, NoDev (ret b)
  | .rmw _ _ _ _ ret => ∀ v, NoDev (ret v)
  | .fence _ ret => ∀ u, NoDev (ret u)
  | .devRead .. => False
  | .devWrite .. => False

theorem NoDev.map {σ τ : Type} (f : σ → τ) : ∀ {t : EvTree σ}, t.NoDev → (t.map f).NoDev
  | .done _, _ => trivial
  | .fault _, _ => trivial
  | .choose _ k, h => fun i => NoDev.map f (h i)
  | .load _ _ _ ret, h => fun v => NoDev.map f (h v)
  | .store _ _ _ _ ret, h => fun b => NoDev.map f (h b)
  | .rmw _ _ _ _ ret, h => fun v => NoDev.map f (h v)
  | .fence _ ret, h => fun u => NoDev.map f (h u)

theorem NoDev.access {σ : Type} {ds : Decls} {addr : BitVec 64} {n : Nat} {k : Loc → EvTree σ}
    (h : ∀ l, (k l).NoDev) : (EvTree.access ds addr n k).NoDev := by
  unfold EvTree.access; split
  · exact h _
  · trivial

/-- A property of trees that holds of every fault holds of an
alignment-checked access when it holds of the access whenever the check
passes. -/
theorem accessChecked_of {σ : Type} {P : EvTree σ → Prop} {ok : Bool} {rule : String} {ds : Decls}
    {addr : BitVec 64} {n : Nat} {k : Loc → EvTree σ} (hf : ∀ m, P (.fault m))
    (h : ok = true → P (access ds addr n k)) : P (accessChecked ok rule ds addr n k) := by
  unfold accessChecked
  split
  · exact h ‹_›
  · exact hf _

theorem NoDev.accessChecked {σ : Type} {ok : Bool} {rule : String} {ds : Decls} {addr : BitVec 64} {n : Nat}
    {k : Loc → EvTree σ} (h : ∀ l, (k l).NoDev) : (EvTree.accessChecked ok rule ds addr n k).NoDev := by
  unfold EvTree.accessChecked; split
  · exact NoDev.access h
  · trivial
end EvTree

/-! ## The ISA interface -/

/-- What this layer needs from an ISA. `State` is the whole per-thread
machine state (registers, flags, private memory, pc). Registers are indexed
densely by `regIndex` so that a thread's register views are an array. -/
structure ISA where
  State : Type
  RegId : Type
  /-- The number of distinct register identities. -/
  numRegs : Nat
  regIndex : RegId → Fin numRegs
  /-- Run the instruction at the pc, as an event tree. `none`: the thread has
  halted (reached its end address). -/
  exec : State → Option (EvTree State)
  /-- The syntactic register dependencies of the instruction at the pc. -/
  deps : State → InstrDeps RegId
  beqState : State → State → Bool
  hashState : State → UInt64
  /-- The instruction at the pc, for traces. -/
  showInstr : State → String := fun _ => "?"

/-- Every instruction tree of the ISA is free of device accesses (`EvTree.NoDev`):
true of every ISA without device windows. -/
class ISA.NoDev (I : ISA) : Prop where
  noDev : ∀ s t, I.exec s = some t → t.NoDev

/-- Discharge `tree.NoDev` from a hypothesis, or from `I.exec s = some tree` in
context and an `ISA.NoDev I` instance: the default argument of the
facts that hold for window-free trees only. -/
macro "nodev_auto" : tactic =>
  `(tactic| first | assumption | (exact ISA.NoDev.noDev _ _ (by assumption)))

/-! ## Architecture profiles -/

/-- The architecture-dependent choices. `Arch.armv8` is the paper's ARM
instance. `Arch.tso` is x86-TSO as an instance of the same rules: every
load is an RCpc acquire, every store a release, and a locked RMW is also a
full barrier; a non-temporal store (`movnti`) is the one store that is not a
release (`StoreKind.nt`, see `writeSuccs`). -/
structure Arch where
  /-- The kind a plain load has: `.plain` on ARM, `.acqPc` on TSO. -/
  plainLoad : LoadKind
  /-- The kind a plain store has: `.plain` on ARM, `.rel` on TSO. -/
  plainStore : StoreKind
  /-- The kind a non-temporal store (`StoreKind.nt`) has: `.plain` on ARM
  (no such stores; never emitted), `.nt` on TSO (x86's weakly ordered
  `movnti`). -/
  ntStore : StoreKind
  /-- A plain RMW's kind: `.plain` on ARM, `.acqRel` on TSO. -/
  plainRmw : RmwKind
  /-- An RMW also acts as `fence .sy` before and after: TSO's `lock`. -/
  rmwFence : Bool
  /-- `read-view`: only a plain load may take the forwarding view of an
  exclusive write (Pulte et al.'s `a = ARM ∧ rk ⊑ pln`). `false` on ARM:
  herd's `aarch64.cat` lets an acquire forward from it too (see `readView`). `true` on
  TSO, where every load is an acquire, so a locked RMW's write never
  forwards; that does not matter, as the RMW is also a full barrier. -/
  fwdXclOnlyPlain : Bool
  /-- The success register of a store exclusive gets view `⊥` (ARM) rather
  than the store's post-view (RISC-V). -/
  succViewBot : Bool
  deriving Repr, BEq, Hashable, Inhabited

namespace Arch

def armv8 : Arch :=
  { plainLoad := .plain, plainStore := .plain, ntStore := .plain, plainRmw := .plain, rmwFence := false,
    fwdXclOnlyPlain := false, succViewBot := true }

def tso : Arch :=
  { plainLoad := .acqPc, plainStore := .rel, ntStore := .nt, plainRmw := .acqRel, rmwFence := true,
    fwdXclOnlyPlain := true, succViewBot := true }

/-- The effective kind of a load under the profile. -/
def loadKind (a : Arch) : LoadKind → LoadKind
  | .plain => a.plainLoad | k => k

def storeKind (a : Arch) : StoreKind → StoreKind
  | .plain => a.plainStore | .nt => a.ntStore | k => k

def rmwKind (a : Arch) : RmwKind → RmwKind
  | .plain => a.plainRmw | k => k

end Arch

end Kraken.Promising
