module

public import KrakenSDM.Proofs.Memory

/-!
# Decoding an encoder's bytes

`decodeForm` (in `Statement.lean`) runs the spec's prefix decoder on the instruction's bytes and
checks the opcode and ModRM bytes against the form's encoding string. For every encoding the encoder
produces, it returns `Enc.decode`, computed from the encoder's fields, and changes nothing
(`decodeForm_run`); so `Sdm.run` is `Sdm.runAt`, the form run on those fields, which is what the
per-form proofs use.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- Whether `e` has a REX prefix. -/
def Enc.rex (e : Enc) : Bool := (e.fields.rex?.getD none).isSome

/-- The instruction context the spec's prefix decoder produces for `e`'s bytes (`decodeForm_run`). -/
def Enc.context (e : Enc) (ds : Segment) : Instruction_Context :=
  let b (n : Nat) (v : Nat) : Bits := Isa.bv n v
  let f := e.fields
  let rex := (f.rex?.getD none).isSome
  { segment := ds, seg_prefix_present := false, lock_prefix_present := false,
    osz_prefix_present := f.osz, asz_prefix_present := false, rex_prefix_present := rex,
    vex_prefix_present := false, evex_prefix_present := false, rep_prefix := 0,
    rex2_prefix_present := false, no_track_prefix := false, mode := .IA32e_Mode, is_mode64 := true,
    rex_w := b 1 f.rexW.toNat, rex_r3 := b 1 f.rexR, rex_r4 := b 1 0, rex_x3 := b 1 f.rexX,
    rex_x4 := b 1 0, rex_b3 := b 1 f.rexB, rex_b4 := b 1 0, vvvv := b 4 0, evex_v4 := b 1 0,
    vex_LL := b 2 0, vex_pp := b 2 0, evex_z := b 1 0, evex_LLRC := b 2 0, evex_b := b 1 0,
    evex_aaa := b 3 0, evex_u := b 1 0, evex_dfv := b 4 0, evex_nd := b 1 0, evex_nf := b 1 0,
    evex_scc := b 4 0, operand_size := if f.rexW then 64 else if f.osz then 16 else 32,
    address_size := 64 }

/-- What `decodeForm` returns for `e`'s bytes at `pc` (`decodeForm_run`). -/
def Enc.decode (e : Enc) (pc : BitVec 64) (ds : Segment) : Decode :=
  let (mod, reg, rm) := e.fields.modrm.getD (0, 0, 0)
  { ip := ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩, context := e.context ds, mod := Isa.bv 2 mod,
    reg := Isa.bv 3 reg, rm := Isa.bv 3 rm, opcode := Isa.bv 8 (e.fields.opcode.getLast?.getD 0).toNat,
    operand_size := e.operandSize, address_size := 64, stack_address_size := 64 }

/-- The spec's step with the decoder's outputs given by `e`'s fields. -/
def Sdm.runAt (e : Enc) (pc : BitVec 64) (σ : St) : Outcome (Unit × St) :=
  (step (e.form.run (e.decode pc σ.ds))).run σ

end KrakenSDM.Spec
