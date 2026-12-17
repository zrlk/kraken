/-
The AArch64 instance of the Promising layer's `ISA` interface.

A thread state is Kraken's `MachineState` (registers, flags, private `dmem`,
pc) together with the thread's executable and its end address. One
instruction is `Executable.step`; its `Effects` tree is translated to an
`EvTree`, with the plain `nonmem_*` effects as plain accesses and the
`sync_*`/`rmw`/`fence` effects as what they say. The register dependencies
are `Directive.deps` of the directive at the pc.
-/
import Kraken.AArch64.Semantics
import Kraken.AArch64.LSE2
import Kraken.AArch64.Deps
import Kraken.Promising.Machine

namespace Kraken.Promising.AArch64

/-- A thread: the program, where it stops, and the machine state. -/
structure State where
  exe : _root_.Executable
  endPc : Int64
  st : MachineState
  /-- Source text of the instruction at an address, for traces. -/
  showPc : Int64 → String := fun pc => s!"pc={pc}"
  /-- The declared shared locations every access is resolved against
  (`Decls.resolve`); none by default, so an access is its own footprint. -/
  decls : Decls := {}

/-- The footprint of an access of `n` bytes at `addr`. -/
def loc (addr : BitVec 64) (n : Nat) : Loc := { addr, bytes := n }

/-! ### Single-copy atomicity of scalar and atomic accesses (rule H)

A scalar access, an atomic read-modify-write or one half of a pair that
becomes an event is one single-copy atomic access. Any other access is
reported unsupported (Kraken does not model a torn access). Assumptions:
shared memory is Normal Write-Back cacheable, and `SCTLR_ELx.A = 0`.
- Without FEAT_LSE2 (`isa`, `isaD`): naturally aligned. An unaligned plain
  access is single-copy atomic only per byte (Arm ARM M.d B2.2.1); an
  unaligned exclusive or atomic access raises an Alignment fault
  (B2.8.2.1.2), and so does an unaligned acquire/release access
  (B2.8.2.1.3). The device-window ISA `isaD` has no FEAT_LSE2 variant.
- With FEAT_LSE2 (`isaLSE2`, `Decls.lse2`): the hardware makes a plain
  (non-exclusive, not acquire/release) load or store with all bytes inside
  one 16-byte-aligned block single-copy atomic (B2.2.1.1). Kraken does not
  use this row yet (`lse2PlainRow = false`): until the transfer of the `isa`
  results to `isaLSE2` is proved at reachable configurations, a plain access
  under FEAT_LSE2 is naturally aligned too, so that `isaLSE2` and `isa` give
  the same step at every cell without a 64-bit `LDP`/`STP` or `CASP`.
- Deliberately stricter than FEAT_LSE2 until the hardware tests run (a
  *strict* access, `strict = true`, keeps natural alignment under FEAT_LSE2
  too): B2.8.2.1.2 permits an unaligned exclusive access or atomic
  read-modify-write (`CAS`, `SWP`, `LD<op>`) inside a 16-byte block, and
  B2.8.2.1.3 an unaligned acquire/release access (`LDAR`, `LDAPR`, `STLR`, any
  width) inside the block, whatever `SCTLR_ELx.nAA`; Kraken keeps all of them
  naturally aligned. A `CASP` (of `W` or `X` registers) or an exclusive pair
  performed as two halves is aligned to the pair's total size.
Each half of a pair, and a one-location 16-byte pair access, is checked by
the rule (at 16 bytes both rows are 16-byte alignment). The base paths
(`exec`, `execD`, `execCert`) pass the declarations with `lse2 := false`
(`State.declsBase`), so no client can enable the LSE2 row under the base
model. Device windows and the private memory keep their own rules. -/

/-- Does Kraken use FEAT_LSE2's 16-byte-block row for plain accesses? Not
yet: stricter than the hardware until proved (see the section comment). -/
def lse2PlainRow : Bool := false

/-- Rule H for AArch64: is an access of `n` bytes at `addr` one single-copy
atomic access, under FEAT_LSE2 (`lse2`) or not? `strict` marks an exclusive,
acquire/release or atomic access, naturally aligned in either case. While
`lse2PlainRow` is `false` every access is naturally aligned. -/
def atomicOK (lse2 : Bool) (n : Nat) (addr : BitVec 64) (strict : Bool) : Bool :=
  if lse2 && lse2PlainRow && !strict then addr.toNat % 16 + n ≤ 16 else EvTree.naturallyAligned n addr

/-- While `lse2PlainRow` is `false`, rule H is natural alignment. -/
theorem atomicOK_eq (lse2 : Bool) (n : Nat) (addr : BitVec 64) (strict : Bool) :
    atomicOK lse2 n addr strict = EvTree.naturallyAligned n addr := by
  simp [atomicOK, lse2PlainRow]

/-- Is a load of kind `k` (`xcl`: exclusive) strict under rule H? -/
def loadStrict (k : LoadKind) (xcl : Bool) : Bool := xcl || k != .plain

/-- Is a store of kind `k` (`xcl`: exclusive) strict under rule H? -/
def storeStrict (k : StoreKind) (xcl : Bool) : Bool := xcl || k != .plain

/-- Every naturally aligned access of 1, 2, 4, 8 or 16 bytes satisfies rule H. -/
theorem atomicOK_of_aligned {n : Nat} {addr : BitVec 64} (lse2 strict : Bool) (hn : n ∣ 16)
    (h : EvTree.naturallyAligned n addr = true) : atomicOK lse2 n addr strict = true := by
  unfold atomicOK
  split
  · simpa using EvTree.naturallyAligned_block hn (by decide) h
  · exact h

/-- An access checked against rule H (`atomicOK`, under `ds.lse2`; `strict` as
there). The fault names the rule `AArch64` with or without FEAT_LSE2. -/
def accessH {σ : Type} (ds : Decls) (strict : Bool) (addr : BitVec 64) (n : Nat) (k : Loc → EvTree σ) :
    EvTree σ :=
  EvTree.accessChecked (atomicOK ds.lse2 n addr strict) "AArch64" ds addr n k

theorem accessH_noDev {σ : Type} {ds : Decls} {strict : Bool} {addr : BitVec 64} {n : Nat}
    {k : Loc → EvTree σ} (h : ∀ l, (k l).NoDev) : (accessH ds strict addr n k).NoDev :=
  EvTree.NoDev.accessChecked h

/-- `accessH` unfolded, for `simp` (the shape predicates have `accessChecked` lemmas). -/
@[simp] theorem accessH_eq {σ : Type} (ds : Decls) (strict : Bool) (addr : BitVec 64) (n : Nat)
    (k : Loc → EvTree σ) :
    accessH ds strict addr n k = EvTree.accessChecked (atomicOK ds.lse2 n addr strict) "AArch64" ds addr n k :=
  rfl

/-- The fault of a `CASP` or an exclusive pair not aligned to its total size. -/
def pairAlignMsg (n : Nat) (addr : BitVec 64) : String :=
  EvTree.unalignedSharedMsg "AArch64 pair" n addr

/-- Does the opt-in `Decls.pairUndeclOne` make a 16-byte pair access at `addr`
one footprint `⟨addr, 16⟩`: the flag set, strict mode, `addr` 16-aligned, and
no declaration touching `[addr, addr + 16)` (a sized one overlapping it, or an
unsized one at an address inside it)? Then `Decls.resolve` gives that access
its own footprint. With the flag off this is `false`. -/
def pairUndeclOneAt (ds : Decls) (addr : BitVec 64) : Bool :=
  ds.pairUndeclOne && !ds.unsizedDefault && addr % 16 == 0 &&
    ds.locs.all fun l => !Decls.overlaps l.addr (max l.bytes 1) addr 16

/-- Is a pair access of two `w`-sized halves at `addr` one location, i.e.
is there a declaration at `addr` of `2 * w.bytes` bytes (`__int128` for an `X`
pair, a 64-bit integer for a `W` pair), or is it an `X` pair that the opt-in
`Decls.pairUndeclOne` makes one undeclared 16-byte footprint
(`pairUndeclOneAt`)? Then `toEv` performs the pair as one access of that
location, single-copy atomic (see `toEv`). -/
def pairIsOneLoc (ds : Decls) (addr : BitVec 64) (w : MemWidth) : Bool :=
  (ds.locs.any fun l => l.addr == addr && l.bytes == 2 * w.bytes) ||
    (pairUndeclOneAt ds addr && w.bytes == 8)

theorem pairUndeclOneAt_of_flag_false {ds : Decls} (h : ds.pairUndeclOne = false) (addr : BitVec 64) :
    pairUndeclOneAt ds addr = false := by
  simp [pairUndeclOneAt, h]

/-- With the flag off, `pairIsOneLoc` is a declaration at `addr` of the pair's width. -/
theorem pairIsOneLoc_of_flag_false {ds : Decls} (h : ds.pairUndeclOne = false) (addr : BitVec 64)
    (w : MemWidth) : pairIsOneLoc ds addr w = ds.locs.any fun l => l.addr == addr && l.bytes == 2 * w.bytes := by
  simp [pairIsOneLoc, pairUndeclOneAt_of_flag_false h]

/-- The `CASP` event tree: the two halves are two `rmw`s of kind `k`, one per
half, each of which writes its new value iff its own half matches. herd
(`AArch64Sem.ml`, `casp`) performs the reads `R1`, `R2` and then, on a match of
both halves, the writes `W1`, `W2`, with the writes depending on both reads and
no further order among the four (the halves are not single-copy atomic as a
pair, unlike `LDXP`/`STXP`: `casp` combines them with `>>|`, not `>>||`). The
Promising thread processes an instruction's events one after the other, which
orders the first half before the second (an acquire read or an acquire-release
write orders what follows it); to stay no stronger than herd, both orders are
explored (`rev`). The outcome is chosen up front (`succ`): the success branch
writes each half on its match and is dead (`choose 0`) when a half
mismatches; the failure branch only reads (like a failed `CAS`: an `rmw` with
no write) and is dead when both halves match. -/
def caspTree {σ : Type} (ds : Decls) (k : RmwKind) (addr : BitVec 64) {w : MemWidth}
    (cmp1 cmp2 new1 new2 : w.type) (ret : w.type → w.type → EvTree σ) : EvTree σ :=
  let half (a : BitVec 64) (op : w.type → Option w.type) (r : w.type → EvTree σ) : EvTree σ :=
    accessH ds true a w.bytes fun l =>
      .rmw k false l (fun old => (op (old.setWidth w.bits)).map (·.setWidth 128))
        fun old => r (old.setWidth w.bits)
  let cas (cmp new : w.type) (old : w.type) : Option w.type := if old == cmp then some new else none
  let guard (b : Bool) (t : EvTree σ) : EvTree σ := if b then t else .choose 0 nofun
  if !EvTree.naturallyAligned (2 * w.bytes) addr then .fault (pairAlignMsg (2 * w.bytes) addr) else
  .choose 2 fun succ => .choose 2 fun rev =>
    let op1 := if succ.val == 1 then cas cmp1 new1 else fun _ => none
    let op2 := if succ.val == 1 then cas cmp2 new2 else fun _ => none
    let fin (o1 o2 : w.type) : EvTree σ :=
      guard ((o1 == cmp1 && o2 == cmp2) == (succ.val == 1)) (ret o1 o2)
    if rev.val == 0 then
      half addr op1 fun o1 => half (addr + w.bytesv) op2 fun o2 => fin o1 o2
    else
      half (addr + w.bytesv) op2 fun o2 => half addr op1 fun o1 => fin o1 o2

/-- `Effects` to `EvTree`, resolving every access against `ds`. Memory values
travel zero-extended to 128 bits (`Val`); a load truncates to the access
width.

The pair effects (`LDXP`/`STXP`/`CASP`, both halves outside `dmem`): herd
performs `LDXP`/`STXP` as two accesses that form one single-copy-atomic group
(`>>||`, herd's `sca` classes). When the pair is one location
(`pairIsOneLoc`: for an `X` pair a declared 16-byte location, or (with
`Decls.pairUndeclOne`) an undeclared 16-aligned granule no declaration
touches) this is exactly one access of that location, the value's low half
being the first register's. Otherwise
(the halves are two locations, e.g. two elements of an array) the pair is two
accesses, the first carrying the exclusive; this misses herd's
single-copy atomicity of the two halves and the exclusivity of the second, so it
is weaker than herd (`Kraken/Litmus/KNOWN_GAPS.md`). `CASP` is `caspTree`. -/
def toEv (ds : Decls) : Effects → EvTree MachineState
  | .done a => .done a
  | .unimplemented msg => .fault msg
  | .syscall info _ => .fault (pendingSyscallMsg info.imm)
  | .unaligned_sp _ => .fault "unaligned sp"
  | .nonmem_load dmem addr w ret =>
    accessH ds false addr w.bytes fun l => .load .plain false l fun v => toEv ds (ret (v.setWidth w.bits) dmem)
  | @Effects.nonmem_store dmem addr w v ret =>
    accessH ds false addr w.bytes fun l => .store .plain false l (v.setWidth 128) fun _ => toEv ds (ret dmem)
  | .sync_load k xcl dmem addr w ret =>
    accessH ds (loadStrict k xcl) addr w.bytes fun l => .load k xcl l fun v => toEv ds (ret (v.setWidth w.bits) dmem)
  | @Effects.sync_store k xcl dmem addr w v ret =>
    accessH ds (storeStrict k xcl) addr w.bytes fun l => .store k xcl l (v.setWidth 128) fun ok => toEv ds (ret ok dmem)
  | .rmw k noRet dmem addr w op ret =>
    accessH ds true addr w.bytes fun l =>
      .rmw k noRet l (fun old => (op (old.setWidth w.bits)).map (·.setWidth 128))
        fun old => toEv ds (ret (old.setWidth w.bits) dmem)
  | .sync_load_pair k xcl dmem addr w ret =>
    if pairIsOneLoc ds addr w then
      accessH ds (loadStrict k xcl) addr (2 * w.bytes) fun l => .load k xcl l fun v =>
        toEv ds (ret (v.setWidth w.bits) ((v >>> w.bits).setWidth w.bits) dmem)
    else if xcl && !EvTree.naturallyAligned (2 * w.bytes) addr then
      .fault (pairAlignMsg (2 * w.bytes) addr)
    else
      accessH ds (loadStrict k xcl) addr w.bytes fun l1 => .load k xcl l1 fun v1 =>
        accessH ds (loadStrict k xcl) (addr + w.bytesv) w.bytes fun l2 => .load k false l2 fun v2 =>
          toEv ds (ret (v1.setWidth w.bits) (v2.setWidth w.bits) dmem)
  | @Effects.sync_store_pair k xcl dmem addr w v1 v2 ret =>
    if pairIsOneLoc ds addr w then
      accessH ds (storeStrict k xcl) addr (2 * w.bytes) fun l =>
        .store k xcl l ((v2.setWidth 128 <<< w.bits) ||| v1.setWidth 128) fun ok => toEv ds (ret ok dmem)
    else if xcl && !EvTree.naturallyAligned (2 * w.bytes) addr then
      .fault (pairAlignMsg (2 * w.bytes) addr)
    else
      accessH ds (storeStrict k xcl) addr w.bytes fun l1 => .store k xcl l1 (v1.setWidth 128) fun ok =>
        if ok then
          accessH ds (storeStrict k xcl) (addr + w.bytesv) w.bytes fun l2 => .store k false l2 (v2.setWidth 128) fun _ =>
            toEv ds (ret true dmem)
        else toEv ds (ret false dmem)
  | @Effects.rmw_pair k dmem addr _ cmp1 cmp2 new1 new2 ret =>
    caspTree ds k addr cmp1 cmp2 new1 new2 fun o1 o2 => toEv ds (ret o1 o2 dmem)
  | .fence k ok => .fence k fun _ => toEv ds (ok ())
  | @Effects.undefined _ inst ret =>
    match inst with
    | .bool => .choose 2 fun i => toEv ds (ret (i.val == 1))
    | .bitvec _ => .fault "undefined register value"
    | .statusFlags => .fault "undefined flags"
  | .require_read_access _ _ ok => toEv ds (ok ())
  | .require_write_access _ _ ok => toEv ds (ok ())
  | .require_exec_access _ ok => toEv ds (ok ())

/-! ### Window-free trees have no device read -/

theorem caspTree_noDev {σ : Type} (ds : Decls) (k : RmwKind) (addr : BitVec 64) {w : MemWidth}
    (cmp1 cmp2 new1 new2 : w.type) {ret : w.type → w.type → EvTree σ} (h : ∀ a b, (ret a b).NoDev) :
    (caspTree ds k addr cmp1 cmp2 new1 new2 ret).NoDev := by
  unfold caspTree
  split
  · trivial
  simp only [EvTree.NoDev]
  intro succ rev
  split <;>
    (repeat' (first | trivial | (simp only [EvTree.NoDev]) | (apply EvTree.NoDev.access) | (apply accessH_noDev) | (intro _) | (split) | (exact h _ _) | (exact fun i => i.elim0)))

/-- `toEv` builds no device read. -/
theorem toEv_noDev (ds : Decls) (e : Effects) : (toEv ds e).NoDev := by
  induction e with
  | undefined ret ih =>
    rename_i inst; cases inst <;> simp only [toEv, EvTree.NoDev] <;> (try intro _) <;> (try exact ih _) <;> trivial
  | _ =>
   (try simp only [toEv]) <;>
    (repeat' (first | trivial | (simp only [EvTree.NoDev]) | (apply EvTree.NoDev.access) | (apply accessH_noDev) | (apply caspTree_noDev) | (intro _) | (split) | (solve_by_elim)))

/-! While `lse2PlainRow` is `false`, the declarations' `lse2` flag does not
change `toEv`'s tree (rule H is natural alignment either way). -/

theorem accessH_lse2 {σ : Type} (ds : Decls) (b strict : Bool) (addr : BitVec 64) (n : Nat)
    (k : Loc → EvTree σ) : accessH { ds with lse2 := b } strict addr n k = accessH ds strict addr n k := by
  unfold accessH
  rw [atomicOK_eq, atomicOK_eq]
  rfl

theorem pairIsOneLoc_lse2 (ds : Decls) (b : Bool) (addr : BitVec 64) (w : MemWidth) :
    pairIsOneLoc { ds with lse2 := b } addr w = pairIsOneLoc ds addr w := rfl

theorem caspTree_lse2 {σ : Type} (ds : Decls) (b : Bool) (k : RmwKind) (addr : BitVec 64) {w : MemWidth}
    (cmp1 cmp2 new1 new2 : w.type) (ret : w.type → w.type → EvTree σ) :
    caspTree { ds with lse2 := b } k addr cmp1 cmp2 new1 new2 ret = caspTree ds k addr cmp1 cmp2 new1 new2 ret := by
  unfold caspTree
  simp only [accessH_lse2]

theorem toEv_lse2 (ds : Decls) (b : Bool) : toEv { ds with lse2 := b } = toEv ds := by
  funext e
  induction e with
  | undefined ret ih =>
    rename_i inst
    cases inst <;> simp only [toEv, ih]
  | _ => simp only [toEv, accessH_lse2, pairIsOneLoc_lse2, caspTree_lse2, *]

/-! ### Device windows

`toEvD dw` is `toEv` with the device windows `dw` (`DevWin`, `Basic.lean`).
Outside every window an access is `toEv`'s. Inside a window of type
Device-nGnRnE or Device-nGnRE (Arm ARM M.d B2.10.2), a single non-exclusive
load or store of one register arrives at the peripheral: a load is a
`devRead`, a store a `devWrite`, at the register's own location. Every other access
to a window faults: exclusives, pairs, `CASP`, atomics, an access straddling a
window boundary, an unaligned access (`addr` not a multiple of the access size),
and a window of the x86 `uc` type (only single-copy-atomic single accesses are
admitted, see B2.10.2.4, p. B2-328). For an unaligned access to Device memory the
Arm ARM M.d (B2.8.2, p. B2-312) gives an Alignment fault, or, if the location
supports unaligned accesses, an IMPLEMENTATION DEFINED choice of fault; Kraken
takes the fault. `toEvD [] = toEv` (`toEvD_nil`). -/

/-- A device load of `n` bytes at `addr` in window `w`. -/
def devLoad {σ : Type} (w : DevWin) (k : LoadKind) (addr : BitVec 64) (n : Nat) (ret : Val → EvTree σ) :
    EvTree σ :=
  if w.attr == .uc then .fault "x86 UC device window on AArch64"
  else if addr.toNat % n != 0 then .fault "unaligned access to a device window"
  else .devRead k w.periph { addr, bytes := n } (w.vals.list n) ret

/-- A device store of `v` (`n` bytes at `addr`) in window `w`. -/
def devStore {σ : Type} (w : DevWin) (k : StoreKind) (addr : BitVec 64) (n : Nat) (v : Val) (ret : EvTree σ) :
    EvTree σ :=
  if w.attr == .uc then .fault "x86 UC device window on AArch64"
  else if addr.toNat % n != 0 then .fault "unaligned access to a device window"
  else .devWrite k w.periph { addr, bytes := n } v fun _ => ret

/-- An access the device windows refuse. -/
def devRefuse {σ : Type} (what : String) (_ : DevWin) : EvTree σ :=
  .fault s!"{what} to a device window"

def toEvD (dw : List DevWin) (ds : Decls) : Effects → EvTree MachineState
  | .done a => .done a
  | .unimplemented msg => .fault msg
  | .syscall info _ => .fault (pendingSyscallMsg info.imm)
  | .unaligned_sp _ => .fault "unaligned sp"
  | .nonmem_load dmem addr w ret =>
    .devAccess dw addr w.bytes
      (accessH ds false addr w.bytes fun l => .load .plain false l fun v => toEvD dw ds (ret (v.setWidth w.bits) dmem))
      fun dv => devLoad dv .plain addr w.bytes fun v => toEvD dw ds (ret (v.setWidth w.bits) dmem)
  | @Effects.nonmem_store dmem addr w v ret =>
    .devAccess dw addr w.bytes
      (accessH ds false addr w.bytes fun l => .store .plain false l (v.setWidth 128) fun _ => toEvD dw ds (ret dmem))
      fun dv => devStore dv .plain addr w.bytes (v.setWidth 128) (toEvD dw ds (ret dmem))
  | .sync_load k xcl dmem addr w ret =>
    .devAccess dw addr w.bytes
      (accessH ds (loadStrict k xcl) addr w.bytes fun l => .load k xcl l fun v => toEvD dw ds (ret (v.setWidth w.bits) dmem))
      fun dv => if xcl then devRefuse "a load exclusive" dv
        else devLoad dv k addr w.bytes fun v => toEvD dw ds (ret (v.setWidth w.bits) dmem)
  | @Effects.sync_store k xcl dmem addr w v ret =>
    .devAccess dw addr w.bytes
      (accessH ds (storeStrict k xcl) addr w.bytes fun l => .store k xcl l (v.setWidth 128) fun ok => toEvD dw ds (ret ok dmem))
      fun dv => if xcl then devRefuse "a store exclusive" dv
        else devStore dv k addr w.bytes (v.setWidth 128) (toEvD dw ds (ret true dmem))
  | .rmw k noRet dmem addr w op ret =>
    .devAccess dw addr w.bytes
      (accessH ds true addr w.bytes fun l =>
        .rmw k noRet l (fun old => (op (old.setWidth w.bits)).map (·.setWidth 128))
          fun old => toEvD dw ds (ret (old.setWidth w.bits) dmem))
      (devRefuse "an atomic access")
  | .sync_load_pair k xcl dmem addr w ret =>
    .devAccess dw addr (2 * w.bytes)
      (if pairIsOneLoc ds addr w then
        accessH ds (loadStrict k xcl) addr (2 * w.bytes) fun l => .load k xcl l fun v =>
          toEvD dw ds (ret (v.setWidth w.bits) ((v >>> w.bits).setWidth w.bits) dmem)
      else if xcl && !EvTree.naturallyAligned (2 * w.bytes) addr then
        .fault (pairAlignMsg (2 * w.bytes) addr)
      else
        accessH ds (loadStrict k xcl) addr w.bytes fun l1 => .load k xcl l1 fun v1 =>
          accessH ds (loadStrict k xcl) (addr + w.bytesv) w.bytes fun l2 => .load k false l2 fun v2 =>
            toEvD dw ds (ret (v1.setWidth w.bits) (v2.setWidth w.bits) dmem))
      (devRefuse "a pair access")
  | @Effects.sync_store_pair k xcl dmem addr w v1 v2 ret =>
    .devAccess dw addr (2 * w.bytes)
      (if pairIsOneLoc ds addr w then
        accessH ds (storeStrict k xcl) addr (2 * w.bytes) fun l =>
          .store k xcl l ((v2.setWidth 128 <<< w.bits) ||| v1.setWidth 128) fun ok => toEvD dw ds (ret ok dmem)
      else if xcl && !EvTree.naturallyAligned (2 * w.bytes) addr then
        .fault (pairAlignMsg (2 * w.bytes) addr)
      else
        accessH ds (storeStrict k xcl) addr w.bytes fun l1 => .store k xcl l1 (v1.setWidth 128) fun ok =>
          if ok then
            accessH ds (storeStrict k xcl) (addr + w.bytesv) w.bytes fun l2 => .store k false l2 (v2.setWidth 128) fun _ =>
              toEvD dw ds (ret true dmem)
          else toEvD dw ds (ret false dmem))
      (devRefuse "a pair access")
  | @Effects.rmw_pair k dmem addr w cmp1 cmp2 new1 new2 ret =>
    .devAccess dw addr (2 * w.bytes)
      (caspTree ds k addr cmp1 cmp2 new1 new2 fun o1 o2 => toEvD dw ds (ret o1 o2 dmem))
      (devRefuse "a pair access")
  | .fence k ok => .fence k fun _ => toEvD dw ds (ok ())
  | @Effects.undefined _ inst ret =>
    match inst with
    | .bool => .choose 2 fun i => toEvD dw ds (ret (i.val == 1))
    | .bitvec _ => .fault "undefined register value"
    | .statusFlags => .fault "undefined flags"
  | .require_read_access _ _ ok => toEvD dw ds (ok ())
  | .require_write_access _ _ ok => toEvD dw ds (ok ())
  | .require_exec_access _ ok => toEvD dw ds (ok ())

/-- With no windows, `toEvD` is `toEv`. -/
theorem toEvD_nil (ds : Decls) : toEvD [] ds = toEv ds := by
  funext e
  induction e with
  | undefined ret ih =>
    rename_i inst
    cases inst <;> simp only [toEvD, toEv, ih]
  | _ => simp only [toEvD, toEv, EvTree.devAccess_nil, *]

/-- The directive at the pc, past any labels there. -/
def State.directive (s : State) : Option Directive :=
  ((s.exe.directivesFromAddress s.st.2).dropWhile (fun (d, _) => match d with | .label _ => true | _ => false))
    |>.head? |>.map (·.1)

/-- The declarations without FEAT_LSE2: `Decls.lse2` cleared, so that the
base model checks every access against the base row of rule H (`atomicOK`). -/
def State.declsBase (s : State) : Decls := { s.decls with lse2 := false }

def exec (s : State) : Option (EvTree State) :=
  if s.st.2 == s.endPc || s.directive.isNone then none
  else some <| (toEv s.declsBase (_root_.Executable.step s.exe s.st fun s' => .done s')).map fun st => { s with st }

/-- `toEv` for certification (`execCert`): a system call, which `toEv` makes a
fault, is a choice among `results info`, the value `x0` receives, each
continuing after the instruction. The results are a parameter: Kraken knows no
system call, the client supplies an over-approximation of what each call may
return. An empty list is a dead end (`choose 0`), not a fault. -/
def toEvCert (results : SyscallInfo → List (BitVec 64)) (ds : Decls) : Effects → EvTree MachineState
  | .done a => .done a
  | .unimplemented msg => .fault msg
  | .syscall info ret =>
    let rs := results info
    .choose rs.length fun i => toEvCert results ds (ret rs[i])
  | .unaligned_sp _ => .fault "unaligned sp"
  | .nonmem_load dmem addr w ret =>
    accessH ds false addr w.bytes fun l => .load .plain false l fun v => toEvCert results ds (ret (v.setWidth w.bits) dmem)
  | @Effects.nonmem_store dmem addr w v ret =>
    accessH ds false addr w.bytes fun l => .store .plain false l (v.setWidth 128) fun _ => toEvCert results ds (ret dmem)
  | .sync_load k xcl dmem addr w ret =>
    accessH ds (loadStrict k xcl) addr w.bytes fun l => .load k xcl l fun v => toEvCert results ds (ret (v.setWidth w.bits) dmem)
  | @Effects.sync_store k xcl dmem addr w v ret =>
    accessH ds (storeStrict k xcl) addr w.bytes fun l => .store k xcl l (v.setWidth 128) fun ok => toEvCert results ds (ret ok dmem)
  | .rmw k noRet dmem addr w op ret =>
    accessH ds true addr w.bytes fun l =>
      .rmw k noRet l (fun old => (op (old.setWidth w.bits)).map (·.setWidth 128))
        fun old => toEvCert results ds (ret (old.setWidth w.bits) dmem)
  | .sync_load_pair k xcl dmem addr w ret =>
    if pairIsOneLoc ds addr w then
      accessH ds (loadStrict k xcl) addr (2 * w.bytes) fun l => .load k xcl l fun v =>
        toEvCert results ds (ret (v.setWidth w.bits) ((v >>> w.bits).setWidth w.bits) dmem)
    else if xcl && !EvTree.naturallyAligned (2 * w.bytes) addr then
      .fault (pairAlignMsg (2 * w.bytes) addr)
    else
      accessH ds (loadStrict k xcl) addr w.bytes fun l1 => .load k xcl l1 fun v1 =>
        accessH ds (loadStrict k xcl) (addr + w.bytesv) w.bytes fun l2 => .load k false l2 fun v2 =>
          toEvCert results ds (ret (v1.setWidth w.bits) (v2.setWidth w.bits) dmem)
  | @Effects.sync_store_pair k xcl dmem addr w v1 v2 ret =>
    if pairIsOneLoc ds addr w then
      accessH ds (storeStrict k xcl) addr (2 * w.bytes) fun l =>
        .store k xcl l ((v2.setWidth 128 <<< w.bits) ||| v1.setWidth 128) fun ok => toEvCert results ds (ret ok dmem)
    else if xcl && !EvTree.naturallyAligned (2 * w.bytes) addr then
      .fault (pairAlignMsg (2 * w.bytes) addr)
    else
      accessH ds (storeStrict k xcl) addr w.bytes fun l1 => .store k xcl l1 (v1.setWidth 128) fun ok =>
        if ok then
          accessH ds (storeStrict k xcl) (addr + w.bytesv) w.bytes fun l2 => .store k false l2 (v2.setWidth 128) fun _ =>
            toEvCert results ds (ret true dmem)
        else toEvCert results ds (ret false dmem)
  | @Effects.rmw_pair k dmem addr _ cmp1 cmp2 new1 new2 ret =>
    caspTree ds k addr cmp1 cmp2 new1 new2 fun o1 o2 => toEvCert results ds (ret o1 o2 dmem)
  | .fence k ok => .fence k fun _ => toEvCert results ds (ok ())
  | @Effects.undefined _ inst ret =>
    match inst with
    | .bool => .choose 2 fun i => toEvCert results ds (ret (i.val == 1))
    | .bitvec _ => .fault "undefined register value"
    | .statusFlags => .fault "undefined flags"
  | .require_read_access _ _ ok => toEvCert results ds (ok ())
  | .require_write_access _ _ ok => toEvCert results ds (ok ())
  | .require_exec_access _ ok => toEvCert results ds (ok ())

theorem toEvCert_noDev (results : SyscallInfo → List (BitVec 64)) (ds : Decls) (e : Effects) :
    (toEvCert results ds e).NoDev := by
  induction e with
  | undefined ret ih =>
    rename_i inst; cases inst <;> simp only [toEvCert, EvTree.NoDev] <;> (try intro _) <;> (try exact ih _) <;> trivial
  | _ =>
   (try simp only [toEvCert]) <;>
    (repeat' (first | trivial | (simp only [EvTree.NoDev]) | (apply EvTree.NoDev.access) | (apply accessH_noDev) | (apply caspTree_noDev) | (intro _) | (split) | (solve_by_elim)))

theorem toEvCert_lse2 (results : SyscallInfo → List (BitVec 64)) (ds : Decls) (b : Bool) :
    toEvCert results { ds with lse2 := b } = toEvCert results ds := by
  funext e
  induction e with
  | undefined ret ih =>
    rename_i inst
    cases inst <;> simp only [toEvCert, ih]
  | _ => simp only [toEvCert, accessH_lse2, pairIsOneLoc_lse2, caspTree_lse2, *]

/-- `exec` for certification only, with `toEvCert results`: same halting, and
the same tree on every instruction other than a system call. -/
def execCert (results : SyscallInfo → List (BitVec 64)) (s : State) : Option (EvTree State) :=
  if s.st.2 == s.endPc || s.directive.isNone then none
  else some <| (toEvCert results s.declsBase (_root_.Executable.step s.exe s.st fun s' => .done s')).map fun st => { s with st }

/-- A thread state for a parsed program: laid out at `0x100000 * (tid + 1)`,
4 bytes per instruction, halting after the last one; `showPc` prints the
directive. -/
def mkState (tid : Nat) (prog : Program) (regs : Reg64s) (dmem : DataMem := ∅)
    (texts : List String := []) (decls : Decls := {}) : State :=
  let base : Int64 := Int64.ofNat (0x100000 * (tid + 1))
  let layout : _root_.Layout := { start := base, size i := (prog[i]?.map Directive.fakeSize).getD 0 }
  let exe : _root_.Executable := layout prog
  let endPc := base + Int64.ofNat (prog.map Directive.fakeSize).sum
  let instrs := prog.filter fun d => match d with | .label _ => false | _ => true
  { exe, endPc, st := ({ regs, dmem }, base), decls,
    showPc := fun pc =>
      let i := ((pc - base).toBitVec.toNat) / 4
      match texts[i]?, instrs[i]? with
      | some t, _ => t | none, some d => toString (repr d) | none, none => s!"pc={pc}" }

/-- The dependencies of the instruction at the pc. The `CSEL` family is a
pick: only the source the condition selects is a data dependency of the
result (`CSINC` etc. with a false condition depend on their second source).
The condition is evaluated on the current flags, which is what the
architecture's "intrinsic" dependency through the selected value amounts to.

The data registers of a store exclusive (`STXR` in all widths, `STXP`; with
or without release) are no dependency at all: herd reads them with
`read_reg_ord`, not `read_reg_data` (`AArch64Sem.ml`, `stxr` and `stxp`), so
its writes are not `data`-after the loads that produced those registers (an
`STLXR`/`STLXP` is still ordered after every earlier access by its release).
`Operation.deps` keeps them in `dataRegs`/`dataRegsPer`, where the coverage
test (`Kraken/AArch64/DepsTests.lean`) checks that they over-approximate the
registers read; only the dependencies the memory model sees drop them.
`corpus/aarch64-pairs/hand/LB+fdata-stx*`. -/
def deps (s : State) : InstrDeps RegId :=
  match s.directive with
  | some d =>
    let d0 := _root_.Directive.deps d
    match d with
    | .instr i =>
      match i.operation with
      | .CSEL _ a b c | .CSINC _ a b c | .CSINV _ a b c | .CSNEG _ a b c =>
        { d0 with dataRegs := if c.interp s.st.1.status then a.regs else b.regs }
      | .STXR .. | .STXP .. => { d0 with dataRegs := [], dataRegsPer := [] }
      | _ => d0
    | _ => d0
  | none => {}

def regIndex : RegId → Fin 33
  | .x n => ⟨n.val, by omega⟩
  | .sp => 31
  | .nzcv => 32

def isa : ISA where
  State := State
  RegId := RegId
  numRegs := 33
  regIndex := regIndex
  exec := exec
  deps := deps
  beqState a b := a.st == b.st
  hashState s := mixHash (hash s.st.1.regs) (mixHash (hash s.st.1.status) (hash s.st.2))
  showInstr s := s.showPc s.st.2

/-- `exec` with device windows `dw` (`toEvD`). -/
def execD (dw : List DevWin) (s : State) : Option (EvTree State) :=
  if s.st.2 == s.endPc || s.directive.isNone then none
  else some <| (toEvD dw s.declsBase (_root_.Executable.step s.exe s.st fun s' => .done s')).map fun st => { s with st }

/-- The ISA with device windows `dw`. -/
def isaD (dw : List DevWin) : ISA := { isa with exec := execD dw }

theorem isaD_nil : isaD [] = isa := by
  have : execD [] = exec := by funext s; simp only [execD, exec, toEvD_nil]
  simp only [isaD, this]; rfl

/-- `explore` under device windows `dw`: refused unless every window has a
finite read oracle (`DevWin.Exec`), so that `DevVals.any` is never enumerated. -/
def exploreD {α : Type} [BEq α] [Hashable α] (A : Arch) (dw : List DevWin) (c0 : Config (isaD dw))
    (proj : Config (isaD dw) → α) (o : ExploreOpts := {}) : Except String (ExploreResult α) :=
  if DevWin.Exec dw then .ok (explore A c0 proj o)
  else .error "device window with `DevVals.any`: give a finite read oracle (`DevVals.some`) to explore"

/-! ### Tests of the pair translation -/

/-- Every run of an event tree, as text, one line per event: loads and RMWs
read `vals` in order (then `0`), stores succeed, and every branch of a
`choose` is shown, prefixed `[i]`. A leaf `unimplemented msg` of the effect
tree shows as `fault: msg`, which the tests use to print what the
continuation received. -/
partial def showRuns {σ : Type} (vals : List Val) : EvTree σ → List String
  | .done _ => ["done"]
  | .fault m => [s!"fault: {m}"]
  | .choose 0 _ => ["dead"]
  | .choose n k => (List.finRange n).flatMap fun i => (showRuns vals (k i)).map (s!"[{i}] " ++ ·)
  | .load _ x l ret =>
    s!"load{if x then " xcl" else ""} 0x{l.addr.toHex}/{l.bytes} = 0x{(vals.headD 0).toHex}" ::
      showRuns vals.tail (ret (vals.headD 0))
  | .store _ x l v ret => s!"store{if x then " xcl" else ""} 0x{l.addr.toHex}/{l.bytes} := 0x{v.toHex}" ::
      showRuns vals (ret true)
  | .rmw _ _ l op ret =>
    let new := match op (vals.headD 0) with | some v => s!"0x{v.toHex}" | none => "no write"
    s!"rmw 0x{l.addr.toHex}/{l.bytes} old 0x{(vals.headD 0).toHex} → {new}" ::
      showRuns vals.tail (ret (vals.headD 0))
  | .fence _ ret => "fence" :: showRuns vals (ret ())
  | .devRead _ pr l _ ret =>
    s!"devRead 0x{pr.toHex} 0x{l.addr.toHex}/{l.bytes} = 0x{(vals.headD 0).toHex}" ::
      showRuns vals.tail (ret (vals.headD 0))
  | .devWrite _ pr l v ret =>
    s!"devWrite 0x{pr.toHex} 0x{l.addr.toHex}/{l.bytes} := 0x{v.toHex}" :: showRuns vals (ret ())

/-- `showRuns`, one line each. -/
def printRuns {σ : Type} (vals : List Val) (t : EvTree σ) : IO Unit :=
  for l in showRuns vals t do IO.println l

private def got2 {n : Nat} (a b : BitVec n) : Effects := .unimplemented s!"got 0x{a.toHex} 0x{b.toHex}"
private def okE (b : Bool) : Effects := .unimplemented s!"ok {b}"
private def i128 : Decls := { locs := [⟨0x1000, 16⟩] }

-- `LDXP` of two halves that are separate locations: two accesses, the
-- exclusive on the first.
/--
info: load xcl 0x0000000000001000/8 = 0x00000000000000000000000000000001
load 0x0000000000001008/8 = 0x00000000000000000000000000000002
fault: got 0x0000000000000001 0x0000000000000002
-/
#guard_msgs in
#eval printRuns [1, 2] (toEv {} (.sync_load_pair .plain true ∅ 0x1000 .W64 fun a b _ => got2 a b))

-- On a declared 16-byte location: one exclusive access, the first register
-- getting the low half.
/--
info: load xcl 0x0000000000001000/16 = 0x00000000000000020000000000000001
fault: got 0x0000000000000001 0x0000000000000002
-/
#guard_msgs in
#eval printRuns [0x2_0000000000000001] (toEv i128 (.sync_load_pair .acq true ∅ 0x1000 .W64 fun a b _ => got2 a b))

-- `STXP`: two accesses (the second plain, after the first succeeded), or one
-- 16-byte store of `v2 : v1`.
/--
info: store xcl 0x0000000000001000/8 := 0x00000000000000000000000000000001
store 0x0000000000001008/8 := 0x00000000000000000000000000000002
fault: ok true
-/
#guard_msgs in
#eval printRuns [] (toEv {} (.sync_store_pair .plain true ∅ 0x1000 (w := .W64) 1 2 fun ok _ => okE ok))
/--
info: store xcl 0x0000000000001000/16 := 0x00000000000000020000000000000001
fault: ok true
-/
#guard_msgs in
#eval printRuns [] (toEv i128 (.sync_store_pair .rel true ∅ 0x1000 (w := .W64) 1 2 fun ok _ => okE ok))

-- A `W` pair on a declared 8-byte location: one access.
/--
info: store xcl 0x0000000000001000/8 := 0x00000000000000000000000200000001
fault: ok true
-/
#guard_msgs in
#eval printRuns [] (toEv { locs := [⟨0x1000, 8⟩] } (.sync_store_pair .plain true ∅ 0x1000 (w := .W32) 1 2 fun ok _ => okE ok))

-- `CASP` with comparands `(1, 2)` and new values `(3, 4)`: branch `[1]` is
-- success, `[0]` failure, the second index the order of the halves. The reads
-- return `1` then `2` whatever the address, so in order `[0]` the success
-- branch is live and the failure branch dead, and in order `[1]` (the high
-- half first, reading `1`) the reverse: the failure branch returns the values
-- read, by register, and writes nothing.
/--
info: [0] [0] rmw 0x0000000000001000/8 old 0x00000000000000000000000000000001 → no write
[0] [0] rmw 0x0000000000001008/8 old 0x00000000000000000000000000000002 → no write
[0] [0] dead
[0] [1] rmw 0x0000000000001008/8 old 0x00000000000000000000000000000001 → no write
[0] [1] rmw 0x0000000000001000/8 old 0x00000000000000000000000000000002 → no write
[0] [1] fault: got 0x0000000000000002 0x0000000000000001
[1] [0] rmw 0x0000000000001000/8 old 0x00000000000000000000000000000001 → 0x00000000000000000000000000000003
[1] [0] rmw 0x0000000000001008/8 old 0x00000000000000000000000000000002 → 0x00000000000000000000000000000004
[1] [0] fault: got 0x0000000000000001 0x0000000000000002
[1] [1] rmw 0x0000000000001008/8 old 0x00000000000000000000000000000001 → no write
[1] [1] rmw 0x0000000000001000/8 old 0x00000000000000000000000000000002 → no write
[1] [1] dead
-/
#guard_msgs in
#eval printRuns [1, 2] (toEv {} (.rmw_pair .acqRel ∅ 0x1000 (w := .W64) 1 2 3 4 fun a b _ => got2 a b))

/-! ## FEAT_LSE2 (opt-in)

With FEAT_LSE2 (Armv8.4), an `LDP`/`STP` of two `X` registers whose access is
aligned to 16 bytes (to Normal memory) is single-copy atomic. herd7 has no such
option (its `LDP`/`STP` are always two accesses), so `isaLSE2` is a Kraken-only
model of FEAT_LSE2 hardware, stronger than herd's AArch64 model; it is off by
default (`isa` is the default ISA everywhere, and no regression corpus uses
it) and selected by `krakenlitmus_aarch64 -lse2`. `isaLSE2` performs such an
`LDP`/`STP` as `MachineData.loadPairK`/`storePairK` (`.plain`, not exclusive),
which `toEv` makes one 16-byte access exactly when the address is a declared
16-byte location, or (with `Decls.pairUndeclOne`) an undeclared 16-aligned
granule no declaration touches (`pairIsOneLoc`), and the two plain accesses of
`LDP`/`STP` otherwise. A `CASP` of `X` registers is translated by `toEvCASP`:
one 16-byte `rmw` on a 16-aligned declared 16-byte location or such a granule
(`caspIsOneLoc`; Arm ARM B2.2.1 makes `CASP`
single-copy atomic at the size of the pair; gating it on `isaLSE2` is a
modelling choice that keeps `isa` herd-faithful), `caspTree` otherwise.
Every other instruction, and an unaligned `LDP`/`STP`, is the same step as
`exec`, under the declarations with `lse2 := true` (`State.declsLSE2`).
The link theorems `SeqLinkAArch64` and `EnvWPAArch64` are about `isa`;
`isaLSE2` is linked to the FEAT_LSE2 environment logic
(`Kraken/AArch64/EnvLSE2.lean`) by `env_link_halt_lse2`
(`Kraken/Promising/EnvLSE2AArch64.lean`), for threads whose `decls` are the
shared layout's locations (`declsOf L`). -/

/-- The cell at the pc, past any labels there: the directive and its size. -/
def State.cell (s : State) : Option (Directive × Nat) :=
  ((s.exe.directivesFromAddress s.st.2).dropWhile (fun (d, _) => match d with | .label _ => true | _ => false))
    |>.head?

/-- The `Effects` of the instruction at the pc under FEAT_LSE2, if it is a
16-byte-aligned `LDP`/`STP` of two `X` registers; `none` otherwise. The
reading is `Directive.interpLSE2?` (`Kraken/AArch64/LSE2.lean`, shared with the
environment logic), run over the cell's range and continuing at the address
behind it. -/
def lse2Effects (s : State) : Option Effects :=
  letI := _root_.Executable.labels s.exe
  let (st, pc) := s.st
  match s.cell with
  | some (d, z) => d.interpLSE2? st (.mk pc (pc + .ofNat z)) fun s' => .done (s', pc + .ofNat z)
  | none => none

/-- Is the declaration that `Decls.resolve` finds at `addr` a 16-byte location,
or does the opt-in `Decls.pairUndeclOne` make `addr` one undeclared 16-byte
footprint (`pairUndeclOneAt`)? For declarations with one location per address
this is `pairIsOneLoc ds addr .W64`. -/
def caspIsOneLoc (ds : Decls) (addr : BitVec 64) : Bool :=
  (ds.locs.find? (·.addr == addr)).any (·.bytes == 16) || pairUndeclOneAt ds addr

/-- With the flag off, `caspIsOneLoc` is a 16-byte declaration found at `addr`. -/
theorem caspIsOneLoc_of_flag_false {ds : Decls} (h : ds.pairUndeclOne = false) (addr : BitVec 64) :
    caspIsOneLoc ds addr = (ds.locs.find? (·.addr == addr)).any (·.bytes == 16) := by
  simp [caspIsOneLoc, pairUndeclOneAt_of_flag_false h]

/-- `toEv` under FEAT_LSE2 for the effects of a `CASP` of two `X` registers:
an `X` pair `rmw_pair` (after the fetch and access checks) whose address is 16-aligned
and a declared 16-byte location, or (with `Decls.pairUndeclOne`) an undeclared
16-aligned granule no declaration touches (`caspIsOneLoc`), is **one** 16-byte `rmw` of
kind `k`, single-copy atomic (Arm ARM B2.2.1): it reads 128 bits, the low half
being the first register's, and on a match of both halves writes `new2 : new1`;
on a mismatch it writes nothing (as a failed `CAS`). Everything else is
`toEv`. -/
def toEvCASP (ds : Decls) : Effects → EvTree MachineState
  | .require_read_access _ _ ok => toEvCASP ds (ok ())
  | .require_write_access _ _ ok => toEvCASP ds (ok ())
  | .require_exec_access _ ok => toEvCASP ds (ok ())
  | @Effects.rmw_pair k dmem addr .W64 cmp1 cmp2 new1 new2 ret =>
    if addr % 16 == 0 && caspIsOneLoc ds addr then
      .access ds addr 16 fun l =>
        .rmw k false l
          (fun old => if old.setWidth 64 == cmp1 && (old >>> 64).setWidth 64 == cmp2 then
            some ((new2.setWidth 128 <<< 64) ||| new1.setWidth 128) else none)
          fun old => toEv ds (ret (old.setWidth 64) ((old >>> 64).setWidth 64) dmem)
    else toEv ds (.rmw_pair k dmem addr cmp1 cmp2 new1 new2 ret)
  | e => toEv ds e

/-- Is the directive a `CASP` of two `X` registers? -/
def _root_.Directive.isCaspX : Directive → Bool
  | .instr ⟨.W64, .CASP ..⟩ => true
  | _ => false

/-- A `CASP` of `X` registers has no `interpLSE2?` reading. -/
theorem _root_.Directive.interpLSE2?_none_of_isCaspX [Labels] {d : Directive} (hx : d.isCaspX = true)
    (s : MachineData) (p : Std.Rco Int64) (next : MachineData → Effects) : d.interpLSE2? s p next = none := by
  unfold Directive.isCaspX at hx
  split at hx
  · rfl
  · cases hx

/-- Is the directive at the pc a `CASP` of two `X` registers? -/
def State.isCaspX (s : State) : Bool :=
  match s.directive with
  | some d => d.isCaspX
  | none => false

/-- The declarations under FEAT_LSE2: `Decls.lse2` set, so that every access
is checked against the LSE2 row of rule H (`atomicOK`). -/
def State.declsLSE2 (s : State) : Decls := { s.decls with lse2 := true }

/-- While `lse2PlainRow` is `false`, `toEv` under FEAT_LSE2 is `toEv` without. -/
theorem toEv_declsLSE2 (s : State) : toEv s.declsLSE2 = toEv s.declsBase :=
  (toEv_lse2 s.decls true).trans (toEv_lse2 s.decls false).symm

/-- `toEv` at the base declarations is `toEv` at the state's. -/
theorem State.toEv_declsBase (s : State) : toEv s.declsBase = toEv s.decls := toEv_lse2 s.decls false

/-- `toEv` at the FEAT_LSE2 declarations is `toEv` at the state's. -/
theorem State.toEv_declsLSE2 (s : State) : toEv s.declsLSE2 = toEv s.decls := toEv_lse2 s.decls true

def execLSE2 (s : State) : Option (EvTree State) :=
  if s.st.2 == s.endPc || s.directive.isNone then none
  else match lse2Effects s with
    | some e => some <| (toEv s.declsLSE2 e).map fun st => { s with st }
    | none =>
      if s.isCaspX then
        some <| (toEvCASP s.declsLSE2 (_root_.Executable.step s.exe s.st fun s' => .done s')).map fun st => { s with st }
      else some <| (toEv s.declsLSE2 (_root_.Executable.step s.exe s.st fun s' => .done s')).map fun st => { s with st }

/-- `deps`, except that an `STP` that `isaLSE2` performs as one 16-byte store
depends on both data registers in that store (no per-store split). -/
def depsLSE2 (s : State) : InstrDeps RegId :=
  let d := deps s
  letI := _root_.Executable.labels s.exe
  let (st, pc) := s.st
  match s.directive with
  | some (.instr ⟨.W64, .STP _ _ dst⟩) =>
    let addr := (dst.eval st (.mk pc (pc + 4))).1
    if addr % 16 == 0 && pairIsOneLoc s.decls addr .W64 then { d with dataRegsPer := [] } else d
  | _ => d

/-- The AArch64 ISA with FEAT_LSE2's single-copy-atomic 16-byte `LDP`/`STP`. -/
def isaLSE2 : ISA := { isa with exec := execLSE2, deps := depsLSE2 }

theorem toEvCASP_noDev (ds : Decls) (e : Effects) : (toEvCASP ds e).NoDev := by
  induction e with
  | rmw_pair k dmem addr cmp1 cmp2 new1 new2 ret ih =>
    rename_i w
    cases w <;> simp only [toEvCASP] <;> (try exact toEv_noDev ds _)
    split
    · exact EvTree.NoDev.access fun _ _ => toEv_noDev ds _
    · exact toEv_noDev ds _
  | _ => (try simp only [toEvCASP]) <;> first | exact toEv_noDev ds _ | solve_by_elim

theorem toEvCASP_lse2 (ds : Decls) (b : Bool) : toEvCASP { ds with lse2 := b } = toEvCASP ds := by
  funext e
  induction e with
  | rmw_pair k dmem addr cmp1 cmp2 new1 new2 ret ih =>
    rename_i w
    cases w <;> simp only [toEvCASP, toEv_lse2] <;> rfl
  | _ => simp only [toEvCASP, toEv_lse2, *]

/-- `toEvCASP` at the FEAT_LSE2 declarations is `toEvCASP` at the state's. -/
theorem State.toEvCASP_declsLSE2 (s : State) : toEvCASP s.declsLSE2 = toEvCASP s.decls :=
  toEvCASP_lse2 s.decls true

instance isa_noDev : ISA.NoDev isa where
  noDev s t h := by
    simp only [isa, exec] at h
    split at h
    · cases h
    · cases h; exact EvTree.NoDev.map _ (toEv_noDev _ _)

instance isaLSE2_noDev : ISA.NoDev isaLSE2 where
  noDev s t h := by
    simp only [isaLSE2, execLSE2] at h
    split at h
    · cases h
    · split at h
      · cases h; exact EvTree.NoDev.map _ (toEv_noDev _ _)
      · split at h
        · cases h; exact EvTree.NoDev.map _ (toEvCASP_noDev _ _)
        · cases h; exact EvTree.NoDev.map _ (toEv_noDev _ _)

/-- `execLSE2` for certification only: `execCert results` on every instruction
`isaLSE2` does not perform itself (a system call among them). -/
def execLSE2Cert (results : SyscallInfo → List (BitVec 64)) (s : State) : Option (EvTree State) :=
  if s.st.2 == s.endPc || s.directive.isNone then none
  else match lse2Effects s with
    | some e => some <| (toEv s.declsLSE2 e).map fun st => { s with st }
    | none =>
      if s.isCaspX then
        some <| (toEvCASP s.declsLSE2 (_root_.Executable.step s.exe s.st fun s' => .done s')).map fun st => { s with st }
      else some <| (toEvCert results s.declsLSE2 (_root_.Executable.step s.exe s.st fun s' => .done s')).map fun st => { s with st }

/-! The non-exclusive pair effects `lse2Effects` emits: one 16-byte access at
a declared 16-byte location, two 8-byte accesses otherwise. -/

/--
info: load 0x0000000000001000/16 = 0x00000000000000020000000000000001
fault: got 0x0000000000000001 0x0000000000000002
-/
#guard_msgs in
#eval printRuns [0x2_0000000000000001] (toEv i128 (.sync_load_pair .plain false ∅ 0x1000 .W64 fun a b _ => got2 a b))

/--
info: store 0x0000000000001000/16 := 0x00000000000000020000000000000001
fault: ok true
-/
#guard_msgs in
#eval printRuns [] (toEv i128 (.sync_store_pair .plain false ∅ 0x1000 (w := .W64) 1 2 fun ok _ => okE ok))

/--
info: store 0x0000000000001000/8 := 0x00000000000000000000000000000001
store 0x0000000000001008/8 := 0x00000000000000000000000000000002
fault: ok true
-/
#guard_msgs in
#eval printRuns [] (toEv {} (.sync_store_pair .plain false ∅ 0x1000 (w := .W64) 1 2 fun ok _ => okE ok))

/-! Rule H under FEAT_LSE2 (`lse2 := true`) at `0x1004`, inside a 16-byte block
but not naturally aligned for 8 bytes: a plain `LDR` (while `lse2PlainRow` is
`false`), an `LDAR` (acquire) and a `SWP` (atomic) are refused. -/

private def lse2D : Decls := { lse2 := true }
private def got1 {n : Nat} (a : BitVec n) : Effects := .unimplemented s!"got 0x{a.toHex}"

/--
info: fault: unaligned shared access: 8 bytes at 0x0000000000001004 (AArch64)
-/
#guard_msgs in
#eval printRuns [7] (toEv lse2D (.nonmem_load ∅ 0x1004 .W64 fun a _ => got1 a))

/--
info: fault: unaligned shared access: 8 bytes at 0x0000000000001004 (AArch64)
-/
#guard_msgs in
#eval printRuns [7] (toEv lse2D (.sync_load .acq false ∅ 0x1004 .W64 fun a _ => got1 a))

/--
info: fault: unaligned shared access: 8 bytes at 0x0000000000001004 (AArch64)
-/
#guard_msgs in
#eval printRuns [7] (toEv lse2D (.rmw .acqRel false ∅ 0x1004 .W64 (fun _ => some 9) fun a _ => got1 a))

/-! `CASP` of `X` registers under FEAT_LSE2 (`toEvCASP`), comparands `(1, 2)`,
new values `(3, 4)`: on a declared 16-byte location one 16-byte `rmw` that
writes `4 : 3` iff both halves match (success), and writes nothing otherwise
(both halves or only one mismatching); the registers get both old halves. -/

/--
info: rmw 0x0000000000001000/16 old 0x00000000000000020000000000000001 → 0x00000000000000040000000000000003
fault: got 0x0000000000000001 0x0000000000000002
-/
#guard_msgs in
#eval printRuns [0x2_0000000000000001] (toEvCASP i128 (.rmw_pair .acqRel ∅ 0x1000 (w := .W64) 1 2 3 4 fun a b _ => got2 a b))

/--
info: rmw 0x0000000000001000/16 old 0x00000000000000060000000000000005 → no write
fault: got 0x0000000000000005 0x0000000000000006
-/
#guard_msgs in
#eval printRuns [0x6_0000000000000005] (toEvCASP i128 (.rmw_pair .acqRel ∅ 0x1000 (w := .W64) 1 2 3 4 fun a b _ => got2 a b))

/--
info: rmw 0x0000000000001000/16 old 0x00000000000000060000000000000001 → no write
fault: got 0x0000000000000001 0x0000000000000006
-/
#guard_msgs in
#eval printRuns [0x6_0000000000000001] (toEvCASP i128 (.rmw_pair .plain ∅ 0x1000 (w := .W64) 1 2 3 4 fun a b _ => got2 a b))

-- Through `execLSE2`: `caspal x2, x3, x4, x5, [x1]` at `0x1000` with `(x2, x3)
-- = (1, 2)` and `(x4, x5) = (3, 4)`: one 16-byte `rmw` on the declared 16-byte
-- location, and `caspTree`'s two 8-byte halves on a 16-byte location the
-- address does not start (the low half overlaps it: a mixed-size fault).
private def caspSt (ds : Decls) : State :=
  mkState 0 [.instr ⟨.W64, .CASP .acqRel .X2 .X3 .X4 .X5 .X1⟩]
    (((((({} : Reg64s).setXReg .X1 0x1000).setXReg .X2 1).setXReg .X3 2).setXReg .X4 3).setXReg .X5 4) (decls := ds)
/--
info: rmw 0x0000000000001000/16 old 0x00000000000000020000000000000001 → 0x00000000000000040000000000000003
done
-/
#guard_msgs in
#eval (execLSE2 (caspSt i128)).forM (printRuns [0x2_0000000000000001])
/--
info: [0] [0] fault: mixed-size access: 8 bytes at 0x0000000000001000 overlaps the location of 16 bytes at 0x0000000000000ff8
[0] [1] rmw 0x0000000000001008/8 old 0x00000000000000020000000000000001 → no write
[0] [1] fault: mixed-size access: 8 bytes at 0x0000000000001000 overlaps the location of 16 bytes at 0x0000000000000ff8
[1] [0] fault: mixed-size access: 8 bytes at 0x0000000000001000 overlaps the location of 16 bytes at 0x0000000000000ff8
[1] [1] rmw 0x0000000000001008/8 old 0x00000000000000020000000000000001 → no write
[1] [1] fault: mixed-size access: 8 bytes at 0x0000000000001000 overlaps the location of 16 bytes at 0x0000000000000ff8
-/
#guard_msgs in
#eval (execLSE2 (caspSt { locs := [⟨0xff8, 16⟩] })).forM (printRuns [0x2_0000000000000001])

-- Without a 16-byte declaration, or with `W` registers, it is `caspTree`.
/--
info: true
-/
#guard_msgs in
#eval showRuns [1, 2] (toEvCASP {} (.rmw_pair .acqRel ∅ 0x1000 (w := .W64) 1 2 3 4 fun a b _ => got2 a b)) ==
  showRuns [1, 2] (toEv {} (.rmw_pair .acqRel ∅ 0x1000 (w := .W64) 1 2 3 4 fun a b _ => got2 a b))
/--
info: true
-/
#guard_msgs in
#eval showRuns [1, 2] (toEvCASP { locs := [⟨0x1000, 8⟩] } (.rmw_pair .acq ∅ 0x1000 (w := .W32) 1 2 3 4 fun a b _ => got2 a b)) ==
  showRuns [1, 2] (toEv { locs := [⟨0x1000, 8⟩] } (.rmw_pair .acq ∅ 0x1000 (w := .W32) 1 2 3 4 fun a b _ => got2 a b))

end Kraken.Promising.AArch64
