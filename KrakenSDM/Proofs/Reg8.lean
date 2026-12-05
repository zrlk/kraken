module

public import KrakenSDM.Proofs.AddImm

/-!
# 8-bit registers

The spec's `Read_GPR8` and `Write_GPR8` against Kraken's `Reg64s.get` and `Reg64s.set`, for every
8-bit register Kraken names: `al`..`bl`, `spl`..`dil` (with a REX prefix), `r8b`..`r15b`, and
`ah`..`bh` (without one). The register is given by `regNum`, the number and REX requirements the
encoder uses, so these lemmas are what the 8-bit forms' proofs need from the encoder.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- An 8-bit Kraken register is named by `regNum`'s number and REX flag in the spec's 8-bit
register read: `Read_GPR8` returns Kraken's value. -/
theorem Read_GPR8_run (σ : St) (hlma : σ.efer.getLsbD 10) (hcs : Cs64 σ.cs) (r : Reg .W8) (rex : Bool)
    (hrex : (regNum r).2.1 → rex = true) (hno : (regNum r).2.2 → rex = false) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) :
    (Read_GPR8 ((Isa.bv 1 0 ++ Isa.bv 1 ((regNum r).1 / 8)) ++ Isa.bv 3 ((regNum r).1 % 8)) rex).run σ =
      .ok (⟨8, regs.get r⟩, σ) := by
  have h64 := In64 σ hlma hcs
  cases r
  case low q =>
    cases q <;> cases rex <;>
    simp (config := {decide := true}) [regNum, Reg64.num] at hrex hno ⊢ <;>
    simp (config := {decide := true}) [Read_GPR8, h64, AL, CL, DL, BL, SPL, BPL, SIL, DIL, R8, R9, R10, R11,
      R12, R13, R14, R15, gprPartRead, gprRead, Reg64s.get, Reg.base, Reg.offset, Isa.bv] <;>
    simp [← hg, Reg64.fin, Reg64.num, BitVec.take, BitVec.drop, extractLsb'_zero] <;>
    (ext i hi; simp [BitVec.getElem_setWidth, BitVec.getLsbD_extractLsb']; omega) <;> done
  all_goals
    cases rex <;>
    simp (config := {decide := true}) [regNum] at hrex hno ⊢ <;>
    simp (config := {decide := true}) [Read_GPR8, h64, AH, CH, DH, BH, gprPartRead, gprRead, Reg64s.get, Reg.base,
      Reg.offset, Isa.bv] <;>
    simp [← hg, Reg64.fin, Reg64.num, BitVec.take, BitVec.drop, extractLsb'_zero] <;>
    (ext i hi; simp [BitVec.getElem_setWidth, BitVec.getLsbD_extractLsb']; omega)

theorem gprPartWrite_run (σ : St) (i : Fin 32) (lo : Nat) (v : BitVec 8) :
    (gprPartWrite i lo 8 ⟨8, v⟩).run σ =
      .ok ((), { σ with gpr := update σ.gpr i (Isa.setSlice ⟨64, σ.gpr i⟩ lo 8 ⟨8, v⟩).v }) := by
  simp [gprPartWrite, gprWrite, gprRead, Bits.as, StateT.run, bind, StateT.bind, liftM, monadLift, MonadLift.monadLift,
    StateT.lift, get, getThe, MonadStateOf.get, StateT.get, pure, StateT.pure, modify, modifyGet, MonadStateOf.modifyGet,
    StateT.modifyGet, Isa.setSlice_w]

theorem setSlice_low8 (x : BitVec 64) (v : BitVec 8) :
    (Isa.setSlice ⟨64, x⟩ ((0 : Nat) : Int) 8 ⟨8, v⟩).v = x.replaceLow v := by
  simp only [Isa.setSlice_mk]
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft,
    BitVec.getElem_setWidth, BitVec.replaceLow, BitVec.drop, BitVec.append_eq, BitVec.getLsbD_append]
  have hm : ∀ j, (255#8).getLsbD j = decide (j < 8) := by
    intro j; by_cases hj : j < 8
    · simp only [hj, decide_true]; revert j; decide
    · simp [hj, BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ j)]
  by_cases h : i < 8
  · have hx : (255#8)[i] = true := by rw [← BitVec.getLsbD_eq_getElem]; simp [hm, h]
    simp [h, hx, BitVec.getLsbD_eq_getElem]
  · simp [h, hm, BitVec.getLsbD_of_ge v i (by omega)]
    rw [show 8 + (i - 8) = i by omega]; simp [BitVec.getLsbD_eq_getElem hi]; omega

theorem setSlice_high8 (x : BitVec 64) (v : BitVec 8) :
    (Isa.setSlice ⟨64, x⟩ ((8 : Nat) : Int) 8 ⟨8, v⟩).v =
      x.replaceLow (BitVec.append v ((x.drop 0).take 8)) := by
  simp only [Isa.setSlice_mk]
  have hm : ∀ j, (255#8).getLsbD j = decide (j < 8) := by
    intro j; by_cases hj : j < 8
    · simp only [hj, decide_true]; revert j; decide
    · simp [hj, BitVec.getLsbD_of_ge _ _ (by omega : 8 ≤ j)]
  ext i hi
  simp only [BitVec.getElem_or, BitVec.getElem_and, BitVec.getElem_not, BitVec.getElem_shiftLeft,
    BitVec.getElem_setWidth, BitVec.replaceLow, BitVec.drop, BitVec.take, BitVec.append_eq, BitVec.getLsbD_append]
  by_cases h8 : i < 8
  · simp [h8, hm, BitVec.getLsbD_extractLsb', BitVec.getLsbD_eq_getElem hi]; omega
  · by_cases h16 : i < 16
    · simp [h8, h16, hm]; omega
    · simp [h8, h16, hm, BitVec.getLsbD_of_ge v (i - 8) (by omega)]
      rw [show 16 + (i - 16) = i by omega]; simp [BitVec.getLsbD_eq_getElem hi]
      rw [decide_eq_false (by omega : ¬ i - 8 < 8), decide_eq_true (by omega : i - 16 < 48)]; simp

theorem gprWrite_setSlice (σ : St) (i : Fin 32) (v : BitVec 8) :
    (gprWrite i (Isa.setSlice ⟨64, σ.gpr i⟩ (0 : Int) (8 : Int) ⟨8, v⟩)).run σ =
      .ok ((), { σ with gpr := update σ.gpr i ((σ.gpr i).replaceLow v) }) := by
  have h := setSlice_low8 (σ.gpr i) v
  simp only [Isa.setSlice_mk] at h ⊢
  simp only [gprWrite, run_bind, Bits.as, dite_true, run_lift_ok, Outcome.bind, run_modify]
  exact congrArg _ (congrArg _ (by congr 1; exact funext fun j => by simp only [update]; split <;> first | rfl | exact h))

theorem fin_lits : Reg64.rax.fin = 0 ∧ Reg64.rcx.fin = 1 ∧ Reg64.rdx.fin = 2 ∧ Reg64.rbx.fin = 3 ∧
    Reg64.rsp.fin = 4 ∧ Reg64.rbp.fin = 5 ∧ Reg64.rsi.fin = 6 ∧ Reg64.rdi.fin = 7 ∧ Reg64.r8.fin = 8 ∧
    Reg64.r9.fin = 9 ∧ Reg64.r10.fin = 10 ∧ Reg64.r11.fin = 11 ∧ Reg64.r12.fin = 12 ∧ Reg64.r13.fin = 13 ∧
    Reg64.r14.fin = 14 ∧ Reg64.r15.fin = 15 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem replaceLow8 (x : BitVec 64) (v : BitVec 8) :
    x &&& 18446744073709551360#64 ||| BitVec.setWidth 64 v = x.replaceLow v := by
  rw [← setSlice_low8]; simp only [Isa.setSlice_mk]; congr 1; simp

-- Each simp set serves some of the twenty register cases; the linter checks them one at a time.
set_option linter.unusedSimpArgs false in
set_option maxRecDepth 20000 in
theorem Write_GPR8_run (σ : St) (hlma : σ.efer.getLsbD 10) (hcs : Cs64 σ.cs) (r : Reg .W8) (rex : Bool)
    (hrex : (regNum r).2.1 → rex = true) (hno : (regNum r).2.2 → rex = false) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (v : BitVec 8) :
    (Write_GPR8 ((Isa.bv 1 0 ++ Isa.bv 1 ((regNum r).1 / 8)) ++ Isa.bv 3 ((regNum r).1 % 8)) rex ⟨8, v⟩).run σ =
      .ok ((), { σ with gpr := update σ.gpr r.base.fin ((regs.set r v).get64 r.base) }) := by
  have h64 := In64 σ hlma hcs
  cases r
  case low q =>
    cases q <;> cases rex <;>
    simp (config := {decide := true}) only [regNum, Reg64.num] at hrex hno ⊢ <;>
    simp only [Write_GPR8, h64, run_bind, Outcome.bind, ite_true, IsaEq.eq_bits, IsaEq.eq_decide, Isa.bv,
      Bits.mk_inj] <;>
    simp (config := {decide := true}) only [ite_true, ite_false, Bool.and_true, Bool.and_false, Bool.false_eq_true,
      decide_true, decide_false, true_and, heq_eq_eq] <;>
    simp only [AL_write, CL_write, DL_write, BL_write, SPL_write, BPL_write, SIL_write, DIL_write, gprPartWrite_run,
      R8_write, R9_write, R10_write, R11_write, R12_write, R13_write, R14_write, R15_write, R8, R9, R10, R11, R12,
      R13, R14, R15, gprRead, run_bind, run_get, run_pure, Outcome.bind, gprWrite_setSlice] <;>
    simp only [show ((0 : Int)) = ((0 : Nat) : Int) from rfl, setSlice_low8, Reg.base, Reg64s.set,
      Reg64s.get64_set64, ite_true, ← hg] <;>
    (simp [StateT.run, modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, liftM,
      monadLift, MonadLift.monadLift, StateT.lift, Outcome.bind, setSlice_low8, replaceLow8, fin_lits]; done)
  all_goals
    cases rex <;> simp (config := {decide := true}) only [regNum] at hrex hno ⊢ <;>
    first
      | (exact absurd (hno rfl) (by decide))
      | skip
    all_goals
      simp only [Write_GPR8, h64, run_bind, Outcome.bind, ite_true, IsaEq.eq_bits, IsaEq.eq_decide, Isa.bv] <;>
      simp (config := {decide := true}) only [ite_true, ite_false, Bool.false_eq_true, decide_true, decide_false,
        Bool.and_self, Bool.and_true, Bool.and_false] <;>
      simp only [AH_write, CH_write, DH_write, BH_write, gprPartWrite_run, Reg.base, Reg64s.set, Reg64s.get64_set64,
        ite_true, setSlice_high8] <;>
      simp only [Reg64s.get, Reg.base, Reg.offset, ← hg, fin_lits]

end KrakenSDM.Spec
