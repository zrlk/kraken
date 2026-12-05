module

public import KrakenSDM.Proofs.Add

/-!
# `mul`

What Intel's MUL computes, and soundness and completeness of Kraken's `mul` with a 64-bit
register source. The first instruction proved with nondeterminism on both sides: the spec leaves
SF, ZF, AF and PF `UNSPECIFIED`, and Kraken leaves them `undefined`. Soundness picks Kraken's
outcome for each spec choice; completeness picks the spec's choice for each Kraken outcome.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- Intel's 64-bit MUL by `b`: `RDX:RAX` gets the 128-bit product of `RAX` and `b`, CF and OF are
set when the high half is nonzero, and SF, ZF, AF and PF are whatever the spec's `UNSPECIFIED`
chose. -/
def mulPost (b : BitVec 64) (σ : St) (sf zf af pf : Bool) : St :=
  let a := σ.gpr 0
  let hi : BitVec 64 := BitVec.ofInt 64 (((a.toNat * b.toNat : Nat) : Int) >>> 64)
  { σ with
    gpr := update (update σ.gpr 0 (a * b)) 2 hi
    rflags := setStatus σ.rflags (hi != 0) pf af zf sf (hi != 0) }

theorem ofInt_mul (a b : BitVec 64) : BitVec.ofInt 64 ((a.toNat : Int) * b.toNat) = a * b := by
  rw [← Int.natCast_mul, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq; simp

theorem Instr_MUL_run64 (b : BitVec 64) (σ : St) :
    (Instr_MUL 64 ⟨64, b⟩).run σ =
      .choose 1 fun sf => .choose 1 fun zf => .choose 1 fun af => .choose 1 fun pf =>
        .ok ((), mulPost b σ (sf.getLsbD 0) (zf.getLsbD 0) (af.getLsbD 0) (pf.getLsbD 0)) := by
  simp [-Isa.setSlice_mk, Instr_MUL, RAX, RDX, RAX_write, RDX_write, gprRead, gprWrite, Merge_GPR,
    RFLAGS_Type.set_OF, RFLAGS_Type.set_SF, RFLAGS_Type.set_ZF, RFLAGS_Type.set_AF, RFLAGS_Type.set_PF,
    RFLAGS_Type.set_CF, Isa.unspec]
  simp only [show ((11 : Int)) = ((11 : Nat) : Int) from rfl, show ((7 : Int)) = ((7 : Nat) : Int) from rfl,
    show ((6 : Int)) = ((6 : Nat) : Int) from rfl, show ((4 : Int)) = ((4 : Nat) : Int) from rfl,
    show ((2 : Int)) = ((2 : Nat) : Int) from rfl, setSlice_full, Bits.as_mk, Outcome.bind]
  simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, setSlice_bit_ite, setSlice_bit, run_RFLAGS_write, Outcome.bind]
  simp only [mulPost, setStatus, ← Int.natCast_mul, bne]
  rfl

/-- The state after Intel's 64-bit MUL by `b`, with the step ending at `nip`. -/
def mulStep (b : BitVec 64) (σ : St) (nip : BitVec 64) (sf zf af pf : Bool) : St :=
  { mulPost b σ sf zf af pf with rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- The spec's `mul r64` (`REX.W F7 /4`), register form. -/
theorem MUL_GPRv_run (s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (hf : e.fields = ({ rexW := true, rexB := s.num / 8, opcode := [0xF7],
                        modrm := some (3, 4, s.num % 8) } : Fields))
    (ho : e.operandSize = 64) (hi : e.ipOffset = 3) :
    (step (Form.MUL_GPRv (e.decode pc σ.ds))).run σ =
      .choose 1 fun sf => .choose 1 fun zf => .choose 1 fun af => .choose 1 fun pf =>
        .ok ((), mulStep (σ.gpr s.fin) σ (pc + 3#64) (sf.getLsbD 0) (zf.getLsbD 0) (af.getLsbD 0) (pf.getLsbD 0)) := by
  have hlma := h.longMode.2; have hcs := h.cs64
  simp only [step, Form.MUL_GPRv, Enc.decode, Enc.context, hf, ho, hi, Option.getD_some, idx_bits]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  simp only [Read_GPR_run, hlma, hcs, run_bind, Outcome.bind, cond_LockPrefix_run,
    run_Next_IP_write, Bool.false_eq_true, ite_false, slice_full64, Instr_MUL_run64, Outcome.bind_choose,
    run_Branch_Taken]
  rfl

/-- Kraken's state after `mul` by `b`, given the values it picks for the undefined flags. -/
def mulK (b : BitVec 64) (s : MachineData) (pc : Int64) (sf zf af pf : Bool) : MachineState :=
  let a := s.regs.get (Reg.low .rax .W64)
  let v := a * b
  let vn := a.unsigned * b.unsigned
  let s := (s.setReg (.low .rax .W64) v).setReg (.low .rdx .W64) (.ofInt _ (vn >>> 64))
  ⟨{ s with status := { cf := v.unsigned != vn, pf, af, zf, sf, of := v.unsigned != vn } }, pc⟩

theorem interp_mul_r64 [Labels] (s : Reg64) (st : MachineData) (p : Std.Rco Int64) (post : MachineState → Prop) :
    (Kraken.run (.regular .W64 .W64 (.mul (.reg (.low s .W64)))) st p).All post ↔
    ∀ sf zf af pf, post (mulK (st.regs.get (.low s .W64)) st p.upper sf zf af pf) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, RegOrMem.interp, Effects.All]
  rfl


/-- The high half of a 128-bit product is nonzero exactly when the low half is not the product. -/
theorem mul_hi_ne (a b : BitVec 64) :
    (BitVec.ofInt 64 (((a.toNat * b.toNat : Nat) : Int) >>> 64) != 0) =
      (((a * b).toNat : Int) != ((a.toNat * b.toNat : Nat) : Int)) := by
  have ha := a.isLt; have hb := b.isLt
  have hlt : a.toNat * b.toNat / 2 ^ 64 < 2 ^ 64 := by
    rw [Nat.div_lt_iff_lt_mul (by decide)]
    exact Nat.mul_lt_mul'' ha hb
  have hs : ((a.toNat * b.toNat : Nat) : Int) >>> 64 = ((a.toNat * b.toNat / 2 ^ 64 : Nat) : Int) := by
    rw [Int.shiftRight_eq_div_pow]; simp
  rw [hs, BitVec.ofInt_natCast, BitVec.toNat_mul]
  have key : (BitVec.ofNat 64 (a.toNat * b.toNat / 2 ^ 64) = 0) ↔ a.toNat * b.toNat / 2 ^ 64 = 0 := by
    rw [← BitVec.toNat_inj]; simp [Nat.mod_eq_of_lt hlt]
  have key2 : (((a.toNat * b.toNat % 2 ^ 64 : Nat) : Int) = ((a.toNat * b.toNat : Nat) : Int)) ↔
      a.toNat * b.toNat / 2 ^ 64 = 0 := by
    rw [Int.ofNat_inj, Nat.div_eq_zero_iff_lt (by decide)]
    constructor
    · intro h; rw [← h]; exact Nat.mod_lt _ (by decide)
    · exact Nat.mod_eq_of_lt
  simp only [bne]; congr 1
  rw [Bool.eq_iff_iff, beq_iff_eq, beq_iff_eq, key, key2]

/-- Intel's 64-bit MUL and Kraken's give related states, for the same choice of undefined flags. -/
theorem mul64_rel (b : BitVec 64) (s : MachineData) (σ : St) (pc : Int64) (sf zf af pf : Bool)
    (pc' : Int64) (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) :
    Inv (mulStep b σ pc.toBitVec sf zf af pf) ∧
      Rel (mulK b s pc sf zf af pf) (mulStep b σ pc.toBitVec sf zf af pf) := by
  constructor
  · obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := hinv
    exact ⟨h1, h2, h3, h4, h5, by simp only [mulStep, mulPost]; rw [setStatus_ac]; exact h6, h7, h8⟩
  · obtain ⟨hg, hz, hfl, hdf, _, hm, hlow⟩ := hrel
    have ha : σ.gpr 0 = s.regs.get64 .rax := hg .rax
    refine ⟨?_, hz, ?_, ?_, rfl, hm, hlow⟩
    · intro r
      have h0 : (0 : Fin 32) = Reg64.rax.fin := rfl
      have h2 : (2 : Fin 32) = Reg64.rdx.fin := rfl
      simp only [mulK, mulStep, mulPost, h0, h2, update_fin, MachineData.setReg, Reg64s.set_low64,
        Reg64s.get_low64, Reg64s.get64_set64, hg, BitVec.unsigned]
      split
      · simp_all [Width.bits]
      · split <;> simp_all
    · simp only [mulK, mulStep, mulPost, flagsOf_setStatus, MachineData.setReg, Reg64s.get_low64, ← ha,
        BitVec.unsigned, mul_hi_ne]
      rfl
    · simp only [mulStep, mulPost]; rw [setStatus_df]; exact hdf

/-- What `encode` gives for `mul r64`: `REX.W F7 /4`. -/
theorem encode_mul_r64 (s : Reg64) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular .W64 .W64 (.mul (.reg (.low s .W64)))) choice val = some e) :
    e.operandSize = 64 ∧ e.ipOffset = 3 ∧ e.bytes.length = 3 ∧ e.form = .MUL_GPRv ∧
    e.fields = ({ rexW := true, rexB := s.num / 8, opcode := [0xF7], modrm := some (3, 4, s.num % 8) } : Fields) := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  simp only [rows, mulRows, List.mem_cons, List.not_mem_nil, or_false] at hr
  subst hr
  simp only [isMem, Width.beq_eq] at hm
  simp [Row.encode, row, formRow, FormName.opcodeBytes, FormName.digits, FormEncoding.sizeFor,
    FormName.encoding, escOf, Place.ofRm, Place.apply, regNum,
    Fields.finish, Fields.rex?, List.foldlM] at hm
  subst hm; simp (config := {decide := true})

/-- Kraken's 64-bit `mul r64` is sound with respect to Intel's spec. -/
theorem mul_r64_sound (s : Reg64) : SoundWrtSDM (.regular .W64 .W64 (.mul (.reg (.low s .W64)))) := by
  intro _ p choice e he s₀ σ post ⟨hinv, hrel, hplaced⟩ _ hk
  obtain ⟨ho, hi, hlen, hform, hf⟩ := encode_mul_r64 s choice _ e he
  have hu : p.lower.toBitVec + 3#64 = p.upper.toBitVec := by rw [hplaced.len, hlen]
  rw [interp_mul_r64, Reg64s.get_low64, ← hrel.gpr] at hk
  rw [Sdm.run_eq _ _ _ e he p σ hinv hplaced hrel.pc]
  simp only [Sdm.runAt, hform, FormName.run, MUL_GPRv_run s σ hinv _ e hf ho hi, Outcome.All, hu]
  intro sf zf af pf
  have hr := mul64_rel (σ.gpr s.fin) s₀ σ p.upper (sf.getLsbD 0) (zf.getLsbD 0) (af.getLsbD 0) (pf.getLsbD 0) _ hinv hrel
  exact ⟨hr.1, rfl, _, hr.2, hk _ _ _ _⟩

/-- Kraken's 64-bit `mul r64` is as precise as Intel's spec: each choice of the undefined flags
Kraken allows, the spec allows too. -/
theorem mul_r64_complete (s : Reg64) : CompleteWrtSDM (.regular .W64 .W64 (.mul (.reg (.low s .W64)))) := by
  intro _ p choice e he s₀ σ post ⟨hinv, hrel, hplaced⟩ hs
  obtain ⟨ho, hi, hlen, hform, hf⟩ := encode_mul_r64 s choice _ e he
  have hu : p.lower.toBitVec + 3#64 = p.upper.toBitVec := by rw [hplaced.len, hlen]
  rw [interp_mul_r64, Reg64s.get_low64, ← hrel.gpr]
  rw [Sdm.run_eq _ _ _ e he p σ hinv hplaced hrel.pc] at hs
  simp only [Sdm.runAt, hform, FormName.run, MUL_GPRv_run s σ hinv _ e hf ho hi, Outcome.All, hu] at hs
  intro sf zf af pf
  have := hs (BitVec.ofBool sf) (BitVec.ofBool zf) (BitVec.ofBool af) (BitVec.ofBool pf)
  simp only [BitVec.getLsbD_ofBool, decide_true, Bool.true_and] at this
  exact this _ (mul64_rel (σ.gpr s.fin) s₀ σ p.upper sf zf af pf _ hinv hrel).2

-- Headline

theorem mul_r64_matches (s : Reg64) : MatchesSDM (.regular .W64 .W64 (.mul (.reg (.low s .W64)))) :=
  ⟨mul_r64_sound s, fun _ => mul_r64_complete s⟩

end KrakenSDM.Spec
