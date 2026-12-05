module

public import KrakenSDM.Encodable
public import Kraken.X64.OmniSemantics

/-!
# What `KrakenSDM` proves

This file is the whole statement. Everything a theorem `SoundWrtSDM i` claims is defined here, in
terms of Kraken's semantics (`Instr.interp`, `Effects.All`), the generated model of Intel's spec
(`Spec.step`, the forms), and the encoder (`encode`). It is meant to be read by a person; proofs
live elsewhere.

`SoundWrtSDM i` says: whatever Kraken proves about one execution of `i`, holds of every behaviour
Intel's spec allows for `i`, started from a related state. The spec may not fault where Kraken
proved something, and every value Kraken determines the spec determines the same way. Kraken may
be more nondeterministic than the spec, never less.

Read it with `TRUST.md` (what is hand-written rather than translated) and `GAPS.md` (assumptions
that stand in for things Kraken does not model yet).
-/

@[expose] public section

namespace KrakenSDM

open Spec

/-- A Kraken register's slot in the spec's register file. -/
def _root_.Reg64.fin (r : Reg64) : Fin 32 := ⟨r.num, by cases r <;> decide⟩

/-- A Kraken vector register's slot in the spec's register file. -/
def _root_.RegMm.fin (r : RegMm) : Fin 32 :=
  ⟨r.num, by cases r <;> decide⟩

/-- Kraken's status flags as bits of `RFLAGS` (SDM Volume 1, section 3.4.3). -/
def flagsOf (r : BitVec 64) : StatusFlags :=
  ⟨r.getLsbD 0, r.getLsbD 2, r.getLsbD 4, r.getLsbD 6, r.getLsbD 7, r.getLsbD 11⟩

/-- An address below 2^47: canonical under both 4- and 5-level paging, and in the user half. -/
def Low (a : BitVec 64) : Prop := a.toNat < 2 ^ 47

/-! ## The environment a Kraken program runs in

`Inv` is what holds of the processor throughout: 64-bit user mode with paging, the way an
operating system runs a process. Each clause is an environment assumption. None of them is about
the program, and no user-mode instruction in scope changes them. -/

/-- A 64-bit code segment: a code or data descriptor (S), executable, `L` set, `D` clear. -/
def Cs64 (c : Segment) : Prop :=
  ∃ d : BitVec 64, c.descriptor = ⟨64, d⟩ ∧ d.getLsbD 44 ∧ d.getLsbD 43 ∧ d.getLsbD 53 ∧ ¬d.getLsbD 54

structure Inv (σ : St) : Prop where
  /-- Long mode is enabled and active (`IA32_EFER.LME`, `IA32_EFER.LMA`). -/
  longMode : σ.efer.getLsbD 8 ∧ σ.efer.getLsbD 10
  /-- Paging and protection are on (`CR0.PG`, `CR0.PE`, `CR4.PAE`). -/
  paging : σ.cr0.getLsbD 31 ∧ σ.cr0.getLsbD 0 ∧ σ.cr4.getLsbD 5
  /-- `CS` is a 64-bit code segment. -/
  cs64 : Cs64 σ.cs
  /-- User mode. -/
  user : σ.cpl = 3
  /-- `DS` and `SS` are ordinary 64-bit data segments, not `FS` or `GS` (GAP-2), and `SS` is the
  stack segment (the spec's stack accesses assert it). -/
  dataSegs : σ.ds.is_64bit_mode_data_segment = false ∧ σ.ss.is_64bit_mode_data_segment = false ∧
    σ.ss.is_stack
  /-- Alignment checking is off: Kraken does not model #AC (GAP-7). -/
  noAlignmentCheck : ¬σ.rflags.getLsbD 18
  /-- SSE is enabled by the operating system and the FPU state is current (GAP-4). -/
  sse : σ.cr4.getLsbD 9 ∧ ¬σ.cr0.getLsbD 2 ∧ ¬σ.cr0.getLsbD 3
  /-- No data breakpoint is enabled: the environment does not model them (`TRUST.md`, memory). -/
  noBreakpoints : σ.dr7 &&& 0xFF = 0

/-! ## Related states

`Rel st σ` says the spec state `σ` looks like Kraken's state `st`. Kraken's registers, flags and
memory are a part of the processor; the rest of the spec state is unconstrained (subject to
`Inv`). -/

structure Rel (st : MachineState) (σ : St) : Prop where
  gpr : ∀ r : Reg64, σ.gpr r.fin = st.data.regs.get64 r
  zmm : ∀ r : RegMm, σ.zmm r.fin = st.data.zmms.get512 r
  flags : flagsOf σ.rflags = st.data.status
  df : σ.rflags.getLsbD 10 = st.data.df
  pc : σ.rip = st.pc.toBitVec
  /-- Kraken's data memory is the memory the process can access without a fault. -/
  mem : σ.mem = st.data.dmem
  /-- Data memory lies below 2^47, so the spec's canonicality checks pass on it. -/
  memLow : ∀ a, a ∈ st.data.dmem → Low a

/-! ## Instructions and encodings

Intel's spec is defined on bytes, Kraken on syntax. `encode i choice val` gives the bytes of one
encoding of `i` and the spec form that decodes them; `choice` ranges over the encodings the encoder knows. `val` gives the value of each
constant in `i`. The theorems take it to be Kraken's own evaluation (`ConstExpr.value`) under
Kraken's labels at the instruction's address, so the bytes hold exactly the numbers Kraken's
semantics computes with: a label anywhere a constant may appear is covered, and a `jcc` target is
the constant "label minus end of instruction" (`relTo`), as for `rip`-relative operands.

The theorem covers exactly the encodings `encode` produces, and that function is trusted
(`TRUST.md`). Instructions Kraken admits but no assembler accepts (two memory operands, an index
register `rsp`, `ah` next to `r8`) have no encoding, so the theorem holds for them vacuously.
`Instr.inScope` and `Instr.isEncodable` (`Encodable.lean`) say in Kraken's terms which
instructions are covered and which an assembler accepts, and `Proofs/Encodable.lean` proves that
the encoder produces an encoding exactly when both hold (`encodings_ne_nil_iff`). Which of them have
theorems is `Instr.proved` (`Coverage.lean`), with one theorem for all of them, `proved_matches`. -/

/-- The bytes of `e` are the instruction at `p`, and lie below 2^47. -/
structure Placed (e : Enc) (p : Std.Rco Int64) (σ : St) : Prop where
  len : p.upper.toBitVec = p.lower.toBitVec + BitVec.ofNat 64 e.bytes.length
  bytes : ∀ k (h : k < e.bytes.length),
    σ.code.get? (p.lower.toBitVec + BitVec.ofNat 64 k) = some e.bytes[k]
  low : p.lower.toBitVec.toNat + e.bytes.length ≤ 2 ^ 47

/-- The value of a constant under Kraken's labels, for an instruction at `p`: what Kraken's
`ConstExpr.interp` passes on (`Proofs/Value.lean` proves they agree), or `none` for an unresolved
label, where Kraken proves nothing. -/
def _root_.ConstExpr.value [Labels] (p : Std.Rco Int64) : ConstExpr → Option Int64
  | .label l => label? l
  | .int64 i => some i
  | .before_current_instruction => some p.lower
  | .after_current_instruction => some p.upper
  | .add a b => do return (← a.value p) + (← b.value p)
  | .sub a b => do return (← a.value p) - (← b.value p)

/-- What Kraken does not check, stated as a hypothesis. -/
def Requires [Labels] (i : Instr) : Prop :=
  match i with
  /- GAP-1: a branch to a non-canonical address faults in the spec, not in Kraken. -/
  | .regular _ _ (.jcc _ l) => ∀ a, label? l = some a → Low a.toBitVec
  | _ => True

/-- One step of Kraken: `i` at `p`, falling through to `p.upper` or jumping. -/
def Kraken.run (i : Instr) (s : MachineData) (p : Std.Rco Int64) : Effects :=
  i.interp s p (fun s' => .done ⟨s', p.upper⟩) (fun a s' => .done ⟨s', a⟩)

/-- Decoding the instruction at `RIP` as form `f`. The spec publishes the prefix half of decoding
(`Decode_Prefixes`, translated), not the opcode tables that choose a form, so the form is the
encoder's. The opcode byte and ModRM byte are read from the code and checked against `f`'s encoding
string (`FormName.encoding`, generated; for a `+r` opcode, all but the low three bits), and `mod` against whether the form takes a memory operand:
a mismatch is a model failure, so the theorems also prove that the encoder's bytes are an encoding
of its form. The operand size is `f`'s fixed one, if the
spec fixes it, else the prefixes', except that 32 is 64 for a form the SDM marks d64 or f64
(`FormEncoding.default64`). The stack address size is 64, as in any 64-bit mode. -/
def decodeForm (f : FormName) : M Decode := do
  let enc := f.encoding
  let (context, map, opcode_ip) ← Decode_Prefixes (← RIP)
  unless map == enc.map do Isa.fail "the opcode map is not the form's"
  match enc.mandatoryPrefix with
  | some 0x66 => unless context.osz_prefix_present do Isa.fail "no mandatory 66 prefix"
  | some p => unless context.rep_prefix == p do Isa.fail "no mandatory F2/F3 prefix"
  | none => pure ()
  let opcode ← Mem_Fetch opcode_ip 8
  unless (if enc.plusR then opcode.v.toNat / 8 == enc.opcode / 8 else opcode.v.toNat == enc.opcode) do
    Isa.fail "the opcode is not the form's"
  let ip := opcode_ip + (1 : Int)
  let operand_size := enc.operandSize.getD
    (if enc.default64 && context.operand_size == 32 then 64 else context.operand_size)
  let address_size := context.address_size
  match enc.modrm with
  | none =>
    return { ip, context, mod := Isa.bv 2 0, reg := Isa.bv 3 0, rm := Isa.bv 3 0, opcode, operand_size,
             address_size, stack_address_size := 64 }
  | some digit =>
    let modrm ← Mem_Fetch ip 8
    let mod := Sliceable.slice modrm 6 2
    let reg := Sliceable.slice modrm 3 3
    unless (mod.v.toNat != 3) = enc.memory do Isa.fail "the ModRM mod field is not the form's operand kind"
    if let some n := digit then
      unless reg.v.toNat == n do Isa.fail "the ModRM reg field is not the form's /digit"
    return { ip := ip + (1 : Int), context, mod, reg,
             rm := Sliceable.slice modrm 0 3, opcode, operand_size, address_size,
             stack_address_size := 64 }

/-- One step of the spec: decode the instruction at `RIP` as `e`'s form and run the form, with the
resets and `RIP` update of the spec's `Step`. -/
def Sdm.run (e : Enc) (σ : St) : Outcome (Unit × St) :=
  (step (do e.form.run (← decodeForm e.form))).run σ

/-! ## The theorem -/

/-- The common starting point of soundness and completeness: Kraken runs `i` from data `s` at `p`,
the spec runs encoding `e` from `σ`, and `σ` is a processor in the environment (`Inv`) that looks
like Kraken's state (`Rel`, which also puts `RIP` at `p.lower`), with `e`'s bytes at `p`. -/
structure Setting (e : Enc) (s : MachineData) (p : Std.Rco Int64) (σ : St) : Prop where
  inv : Inv σ
  rel : Rel ⟨s, p.lower⟩ σ
  placed : Placed e p σ

/-- Soundness of Kraken's `i` with respect to one encoding `e`: if Kraken proves `post` of every
outcome of `i`, then every outcome the spec allows is fault-free, keeps `Inv`, leaves the code
alone (so that the next instruction is still `Placed`), and is related to a state satisfying
`post`. -/
def SoundFor [Labels] (i : Instr) (e : Enc) (p : Std.Rco Int64) : Prop :=
  ∀ s σ post, Setting e s p σ → Requires i → (Kraken.run i s p).All post →
    (Sdm.run e σ).All fun (_, σ') => Inv σ' ∧ σ'.code = σ.code ∧ ∃ st', Rel st' σ' ∧ post st'

/-- Whatever Kraken proves about `i` holds of every behaviour Intel's spec allows, for any labels,
any address, and every encoding of `i` there. -/
def SoundWrtSDM (i : Instr) : Prop :=
  ∀ (_ : Labels) (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.value p) = some e →
    SoundFor i e p

/-- Completeness of Kraken's `i` with respect to one encoding `e`, the converse of `SoundFor`:
if `post` holds of every Kraken state related to an outcome of the spec (and the spec does not
fault), then Kraken proves `post`. So Kraken does not get stuck where the spec runs, and has no
behaviour the spec lacks: it leaves nothing undefined that the spec defines.

Caveats:

- `Requires` is not assumed. Where it fails the spec faults, the hypothesis about the spec's
  outcomes is false, and the statement holds vacuously.
- Agreement on memory faults is partly by construction. `Rel` makes the spec's present memory
  equal to Kraken's `dmem`, so "the spec faults outside `dmem`" follows from how the model is set
  up, not from Intel's paging rules. A finer memory model (plan, D9) does not change this, since
  page tables stay outside Kraken's state.
- Completeness cannot hold for every instruction. Kraken deliberately promises less than the SDM
  in places (for example `rep` at a 32-bit address size with a zero count, where processors
  differ), and has `unimplemented` paths. Such instructions get `SoundWrtSDM` only, and each is
  listed in `imprecise` with its reason. -/
def CompleteFor [Labels] (i : Instr) (e : Enc) (p : Std.Rco Int64) : Prop :=
  ∀ s σ post, Setting e s p σ →
    (Sdm.run e σ).All (fun (_, σ') => ∀ st', Rel st' σ' → post st') → (Kraken.run i s p).All post

/-- Kraken's `i` is as precise as Intel's spec, for every encoding of `i` and any labels (see the
caveats on `CompleteFor`). With `SoundWrtSDM i`, it says Kraken's semantics of `i` and the spec's
are the same up to `Rel`. -/
def CompleteWrtSDM (i : Instr) : Prop :=
  ∀ (_ : Labels) (p : Std.Rco Int64) (choice : Nat) (e : Enc), encode i choice (·.value p) = some e →
    CompleteFor i e p

/-! ## Known imprecision

The ratchet of `RATCHET.md`. Kraken is sound for every covered instruction and complete for every
covered instruction except those listed here. Removing an entry makes `MatchesSDM` stronger, and
the build then fails until that instruction's completeness proof exists. -/

/-- Instructions for which Kraken is knowingly less precise than the spec model, so that
`CompleteWrtSDM` is not claimed. Each entry needs a comment naming what Kraken leaves undefined or
unimplemented that the spec defines, and the Kraken change that would remove it.

Divergence between real processors and the SDM is never a reason for an entry: that is handled by
an errata override in the spec model, recorded in `TRUST.md` with hardware evidence.

Computable, so that the differential test can treat unlisted imprecision as a failure. -/
def imprecise (_ : Instr) : Bool := false

def Imprecise (i : Instr) : Prop := imprecise i = true

/-- The per-instruction headline: Kraken's semantics of `i` agree with Intel's spec, up to `Rel`
and the listed imprecision. -/
def MatchesSDM (i : Instr) : Prop := SoundWrtSDM i ∧ (¬ Imprecise i → CompleteWrtSDM i)

/-- `i`'s theorems are not vacuous. A constant's value can depend on where the instruction ends
(`after_current_instruction`, so every branch and `rip`-relative operand), which depends on the
encoding's length, so an encoding produced under `·.value p` need not have `p`'s length, and then
`Placed` cannot hold. `Placeable i` says there is a length `n` such that, wherever `i` starts and
whatever Kraken's labels, if `i` is encodable with its constants valued for an instruction of `n`
bytes there, it has an encoding of exactly `n` bytes. With `witness_ok`, that encoding gives a
state meeting every hypothesis of `SoundFor` and `CompleteFor`. -/
def Placeable (i : Instr) : Prop :=
  ∃ n : Nat, ∀ (_ : Labels) (lower : Int64),
    (i.inScope && i.isEncodable (·.value ⟨lower, lower + Int64.ofNat n⟩)) = true →
      ∃ choice e, encode i choice (·.value ⟨lower, lower + Int64.ofNat n⟩) = some e ∧ e.bytes.length = n

end KrakenSDM
