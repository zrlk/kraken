module

public import KrakenSDM.Proofs.Operands

/-!
# Addressing (layer L2)

The spec's `Effective_Address` for a 64-bit memory operand `[base + displacement]` with no SIB byte
and no segment override, one lemma per `mod` value. `AddrExpr.lean` builds on these for every
memory operand in scope (SIB and `rip`-relative included).
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem bv_eq_iff (n x y : Nat) (hx : x < 2 ^ n) (hy : y < 2 ^ n) : (Isa.bv n x = Isa.bv n y) ↔ x = y := by
  simp only [Isa.bv, Bits.mk_inj]
  constructor
  · intro h; have := congrArg BitVec.toNat h; simp [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at this; exact this
  · intro h; rw [h]

theorem bv_append_all : ∀ a, a < 2 → ∀ c, c < 8 → Isa.bv 1 a ++ Isa.bv 3 c = Isa.bv 4 (8 * a + c) := by
  decide

theorem bv_append (a c : Nat) (ha : a < 2) (hc : c < 8) : Isa.bv 1 a ++ Isa.bv 3 c = Isa.bv 4 (8 * a + c) :=
  bv_append_all a ha c hc

theorem Effective_Address_base_run (σ : St) (h : Inv σ) (ctx : Instruction_Context) (b : Reg64)
    (hb4 : ctx.rex_b4 = Isa.bv 1 0) (hb3 : ctx.rex_b3 = Isa.bv 1 (b.num / 8))
    (hrm : b.num % 8 ≠ 4) (h5 : b.num % 8 ≠ 5) (ip : BitVec 64) :
    (Effective_Address 64 ctx (Isa.bv 2 0) (Isa.bv 3 (b.num % 8)) 1 ⟨64, ip⟩).run σ = .ok ((⟨64, σ.gpr b.fin⟩, Get_Effective_Segment ctx (if b.num = 5 then σ.ss else σ.ds), ⟨64, ip⟩, false, false), σ) := by
  have hlt : b.num % 8 < 8 := Nat.mod_lt _ (by decide)
  have hdiv : b.num / 8 < 2 := by cases b <;> decide
  have h16 : IsaEq.eq (64 : Int) 16 = false := by decide
  have hb5 : (8 * (b.num / 8) + b.num % 8 = 5) ↔ b.num = 5 := by omega
  have hidx : (idx b = Isa.bv 5 4) ↔ False := by
    rw [idx_eq]; cases b <;> simp_all (config := {decide := true}) [Isa.bv, Reg64.num]
  simp only [Effective_Address, h16, Bool.false_eq_true, ite_false, hb4, hb3, idx_bits, IsaEq.eq_bits,
    bv_append _ _ hdiv hlt]
  simp (disch := omega) only [bv_eq_iff, hrm, h5, hb5, hidx, decide_false, decide_true, Logic.and_bool,
    Bool.and_true, Bool.false_eq_true, ite_false, ite_true, Isa.assert]
  have hz : Isa.Sign_Extend ⟨64, σ.gpr b.fin⟩ 64 + Isa.Zero 64 = ⟨64, σ.gpr b.fin⟩ := by
    simp [Isa.Sign_Extend, Isa.Zero]
  by_cases h5' : b.num = 5 <;>
    simp [h5', SS, DS, Read_GPR_run _ h.longMode.2 h.cs64, hz]

theorem Effective_Address_disp8_run (σ : St) (h : Inv σ) (ctx : Instruction_Context) (b : Reg64)
    (hb4 : ctx.rex_b4 = Isa.bv 1 0) (hb3 : ctx.rex_b3 = Isa.bv 1 (b.num / 8))
    (hrm : b.num % 8 ≠ 4) (ip : BitVec 64) (x : BitVec 8)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run σ = .ok (⟨8, x⟩, σ)) :
    (Effective_Address 64 ctx (Isa.bv 2 1) (Isa.bv 3 (b.num % 8)) 1 ⟨64, ip⟩).run σ =
      .ok ((⟨64, σ.gpr b.fin + x.signExtend 64⟩, Get_Effective_Segment ctx (if b.num = 5 then σ.ss else σ.ds),
        ⟨64, ip + 1#64⟩, false, false), σ) := by
  have hlt : b.num % 8 < 8 := Nat.mod_lt _ (by decide)
  have hdiv : b.num / 8 < 2 := by cases b <;> decide
  have h16 : IsaEq.eq (64 : Int) 16 = false := by decide
  have hb5 : (8 * (b.num / 8) + b.num % 8 = 5) ↔ b.num = 5 := by omega
  have hidx : (idx b = Isa.bv 5 4) ↔ False := by
    rw [idx_eq]; cases b <;> simp_all (config := {decide := true}) [Isa.bv, Reg64.num]
  simp only [Effective_Address, h16, Bool.false_eq_true, ite_false, hb4, hb3, idx_bits, IsaEq.eq_bits,
    bv_append _ _ hdiv hlt]
  simp (disch := omega) only [bv_eq_iff, hrm, hb5, hidx, decide_false, decide_true, Logic.and_bool,
    Bool.false_eq_true, ite_false, ite_true, Isa.assert]
  have h10 : decide (1 = 0) = false := rfl
  have h13 : (!decide (1 = 3)) = true := rfl
  have hv : Isa.Sign_Extend ⟨64, σ.gpr b.fin⟩ 64 + (Isa.Sign_Extend ⟨8, x⟩ 64 * (1 : Int)) =
      ⟨64, σ.gpr b.fin + x.signExtend 64⟩ := by
    show (⟨64, (σ.gpr b.fin).signExtend 64 + (x.signExtend 64 * BitVec.ofInt 64 1).setWidth 64⟩ : Bits) = _
    simp
  have hip : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl
  simp only [h10, h13, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
  by_cases h5' : b.num = 5 <;>
    simp [h5', hfetch, SS, DS, Read_GPR_run _ h.longMode.2 h.cs64, hv, hip]

theorem Effective_Address_disp32_run (σ : St) (h : Inv σ) (ctx : Instruction_Context) (b : Reg64)
    (hb4 : ctx.rex_b4 = Isa.bv 1 0) (hb3 : ctx.rex_b3 = Isa.bv 1 (b.num / 8))
    (hrm : b.num % 8 ≠ 4) (ip : BitVec 64) (x : BitVec 32)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 32).run σ = .ok (⟨32, x⟩, σ)) :
    (Effective_Address 64 ctx (Isa.bv 2 2) (Isa.bv 3 (b.num % 8)) 1 ⟨64, ip⟩).run σ =
      .ok ((⟨64, σ.gpr b.fin + x.signExtend 64⟩, Get_Effective_Segment ctx (if b.num = 5 then σ.ss else σ.ds),
        ⟨64, ip + 4#64⟩, false, false), σ) := by
  have hlt : b.num % 8 < 8 := Nat.mod_lt _ (by decide)
  have hdiv : b.num / 8 < 2 := by cases b <;> decide
  have h16 : IsaEq.eq (64 : Int) 16 = false := by decide
  have hb5 : (8 * (b.num / 8) + b.num % 8 = 5) ↔ b.num = 5 := by omega
  have hidx : (idx b = Isa.bv 5 4) ↔ False := by
    rw [idx_eq]; cases b <;> simp_all (config := {decide := true}) [Isa.bv, Reg64.num]
  simp only [Effective_Address, h16, Bool.false_eq_true, ite_false, hb4, hb3, idx_bits, IsaEq.eq_bits,
    bv_append _ _ hdiv hlt]
  simp (disch := omega) only [bv_eq_iff, hrm, hb5, hidx, decide_false, Logic.and_bool,
    Bool.false_eq_true, ite_false, Isa.assert]
  have h20 : decide (2 = 0) = false := rfl
  have h21 : decide (2 = 1) = false := rfl
  have h23 : (!decide (2 = 3)) = true := rfl
  have hv : Isa.Sign_Extend ⟨64, σ.gpr b.fin⟩ 64 + Isa.Sign_Extend ⟨32, x⟩ 64 =
      ⟨64, σ.gpr b.fin + x.signExtend 64⟩ := by
    show (⟨64, (σ.gpr b.fin).signExtend 64 + (x.signExtend 64).setWidth 64⟩ : Bits) = _
    simp
  have hip : (⟨64, ip⟩ : Bits) + (4 : Int) = ⟨64, ip + 4#64⟩ := rfl
  simp only [h20, h21, h23, Bool.and_false, Bool.false_eq_true, ite_false, ite_true]
  by_cases h5' : b.num = 5 <;>
    simp [h5', hfetch, SS, DS, Read_GPR_run _ h.longMode.2 h.cs64, hv, hip]

end KrakenSDM.Spec
