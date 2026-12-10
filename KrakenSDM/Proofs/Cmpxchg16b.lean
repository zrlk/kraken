module

public import KrakenSDM.Proofs.Xadd
public import KrakenSDM.Proofs.Xmm
public import KrakenSDM.Proofs.Adx
import all Kraken.Mem

/-!
# `cmpxchg16b` without `lock`

Soundness and completeness of Kraken's `cmpxchg16b m` (`REX.W 0F C7 /1`) for every memory operand
in scope, at either address size.

Both sides read the 16 bytes at the operand, which must be 16-byte aligned: the spec's read is
`Explicitly_Aligned` (#GP otherwise), Kraken's `loadAvx` passes `checkAlign` (`gp_unaligned`); both
also fault on an unmapped operand (`matches_of_faultA`, as for `movdqa`). They compare the value
with `rdx:rax`, set ZF to the outcome and no other flag, and write back `rcx:rbx` if equal and the
old value otherwise (always a write, at the address already checked), loading the old value into
`rdx:rax` when unequal. The spec writes `rdx` then `rax`, Kraken `rax` then `rdx`: different
registers.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem bits_app64 (a b : BitVec 64) : (⟨64, a⟩ : Bits) ++ ⟨64, b⟩ = ⟨128, a ++ b⟩ := rfl

theorem bits128_eq (x y : BitVec 128) : ((⟨128, x⟩ : Bits) = ⟨128, y⟩) = (x = y) := by
  apply propext; constructor
  · intro h; cases h; rfl
  · intro h; rw [h]

theorem Instr_CMPXCHG16B_run (src : BitVec 128) (σ : St) :
    (Instr_CMPXCHG16B ⟨128, src⟩).run σ =
      if src = σ.gpr Reg64.rdx.fin ++ σ.gpr Reg64.rax.fin then
        .ok (⟨128, σ.gpr Reg64.rcx.fin ++ σ.gpr Reg64.rbx.fin⟩, { σ with rflags := setFlag 6 true σ.rflags })
      else
        .ok (⟨128, src⟩, { σ with
          gpr := update (update σ.gpr Reg64.rdx.fin (src.extractLsb' 64 64)) Reg64.rax.fin (src.extractLsb' 0 64)
          rflags := setFlag 6 false σ.rflags }) := by
  have h6 : ((6 : Int)) = ((6 : Nat) : Int) := rfl
  have f0 : Reg64.rax.fin = 0 := rfl
  have f1 : Reg64.rcx.fin = 1 := rfl
  have f2 : Reg64.rdx.fin = 2 := rfl
  have f3 : Reg64.rbx.fin = 3 := rfl
  rw [f0, f1, f2, f3]
  by_cases h : src = σ.gpr 2 ++ σ.gpr 0
  · subst h
    simp [-Isa.setSlice_mk, Instr_CMPXCHG16B, RAX, RDX, RCX, RBX, gprRead, RFLAGS_Type.set_ZF, bits_app64]
    simp only [h6, Outcome.bind, setSlice_bit, run_RFLAGS_write, Isa.bv]
    rfl
  · have h' : ¬ (σ.gpr 2 ++ σ.gpr 0 = src) := fun e => h e.symm
    simp only [h, ite_false]
    simp [-Isa.setSlice_mk, Instr_CMPXCHG16B, RAX, RDX, RCX, RBX, RAX_write, RDX_write, gprRead, gprWrite,
      RFLAGS_Type.set_ZF, bits_app64, h']
    simp only [h6, Outcome.bind, setSlice_bit, run_RFLAGS_write, Isa.bv]
    have e1 : BitVec.setWidth 64 (src >>> 64) = src.extractLsb' 64 64 := by
      ext i hi; simp [BitVec.getElem_extractLsb']
    have e0 : BitVec.setWidth 64 src = src.extractLsb' 0 64 := by ext i hi; simp
    rw [e1, e0]
    rfl

/-! ## Kraken's side -/

/-- Kraken's state after `cmpxchg16b` at `A`, where memory held `old`. -/
def cx16K (A : BitVec 64) (old : BitVec 128) (s : MachineData) (pc : Int64) : MachineState :=
  if old == s.regs.get64 .rdx ++ s.regs.get64 .rax then
    ⟨{ s with
        dmem := Mem.storeInt s.dmem A 16 (s.regs.get64 .rcx ++ s.regs.get64 .rbx).toInt
        status := { s.status with zf := true } }, pc⟩
  else
    ⟨{ s with
        dmem := Mem.storeInt s.dmem A 16 old.toInt
        regs := (s.regs.set64 .rax (old.extractLsb' 0 64)).set64 .rdx (old.extractLsb' 64 64)
        status := { s.status with zf := false } }, pc⟩

theorem interp_cmpxchg16b [Labels] (aw w : Width) (m : AddrExpr) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.cmpxchg16b m)) st p).All post ↔
      (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0 ∧
      ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 = some i ∧
        post (cx16K (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt 128 i) st p.upper) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.loadAvx, MachineData.storeAvx, isAligned]
  by_cases hal : (memAddrA aw st.regs.get64 p.upper.toBitVec m dp).toNat % 16 = 0
  · simp only [hal, show AvxWidth.W128.bytes = 16 from rfl, beq_self_eq_true, Bool.not_true, Bool.and_false,
      Bool.false_eq_true, ite_false, true_and]
    rw [Kraken.Effects.All_require_read_access]
    cases hl : Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) 16 with
    | none => simp [Kraken.Effects.All]
    | some i =>
      simp only [Option.some.injEq, exists_eq_left']
      rw [Kraken.Effects.All_require_write_access]
      simp only [cx16K]
      split <;> rename_i hc <;> simp only [hc] <;> rfl
  · simp_all [Kraken.Effects.All]

/-! ## The spec's side -/

/-- The spec's `cmpxchg16b` once memory is read, from `Next_IP` on. -/
def cx16Tail (seg : Segment) (addr nip : BitVec 64) (src : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  let result ← Instr_CMPXCHG16B src
  Logical_Mem_Write seg ⟨64, addr⟩ result .Explicitly_Aligned
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's state after `cmpxchg16b` at `A`, where memory held `old`. -/
def cx16S (A : BitVec 64) (old : BitVec 128) (σ : St) (nip : BitVec 64) : St :=
  if old = σ.gpr Reg64.rdx.fin ++ σ.gpr Reg64.rax.fin then
    { σ with
      mem := σ.mem.storeBytes A (wbytes 16 (σ.gpr Reg64.rcx.fin ++ σ.gpr Reg64.rbx.fin))
      rflags := setFlag 6 true σ.rflags
      rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }
  else
    { σ with
      gpr := update (update σ.gpr Reg64.rdx.fin (old.extractLsb' 64 64)) Reg64.rax.fin (old.extractLsb' 0 64)
      mem := σ.mem.storeBytes A (wbytes 16 old)
      rflags := setFlag 6 false σ.rflags
      rip := nip, nextIp := nip, branchTaken := false, defaultErrorCode := 0 }

/-- A 16-byte write the form requires aligned, at an aligned address where Kraken's load succeeds,
from any state with Kraken's memory. -/
theorem Logical_Mem_Write_det16' (σ : St) (h : Inv σ) (dmem : Mem 64) (hm : σ.mem = dmem)
    (hlow : ∀ a, a ∈ dmem → Low a) (seg : Segment) (hseg : NullData seg) (a : BitVec 64)
    (hal : a.toNat % 16 = 0) (j : Int) (hload : Mem.loadInt dmem a 16 = some j) (v : BitVec 128) :
    ((Logical_Mem_Write seg ⟨64, a⟩ ⟨128, v⟩ .Explicitly_Aligned).run σ).Det
      ((), { σ with mem := σ.mem.storeBytes a (wbytes 16 v) }) := by
  obtain ⟨hl0, hln⟩ := low_of_load _ hlow a 16 (by decide) j hload
  rw [← hm] at hload
  rw [show (⟨128, v⟩ : Bits) = ⟨8 * 16, v⟩ from rfl, Logical_Mem_Write_aligned σ h seg hseg a 16 (by decide) hal v]
  exact Logical_Mem_Write_det σ h seg hseg a 16 (by decide) j hload hl0 hln v

/-- A 16-byte read-modify-write read the form requires aligned, at an aligned address where
Kraken's load succeeds. -/
theorem Logical_Mem_Read_det16rmw (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (hal : a.toNat % 16 = 0) (i : Int)
    (hload : Mem.loadInt st.data.dmem a 16 = some i) :
    ((Logical_Mem_Read seg ⟨64, a⟩ 128 .Memory_Read_Modify_Write .Explicitly_Aligned).run σ).Det
      (⟨128, BitVec.ofInt 128 i⟩, σ) := by
  obtain ⟨hl0, hln⟩ := low_of_load _ hr.memLow a 16 (by decide) i hload
  rw [← hr.mem] at hload
  rw [show (128 : Int) = ((16 : Nat) : Int) * 8 from rfl, Logical_Mem_Read_aligned σ h seg hseg a 16 (by decide) _ hal]
  exact Logical_Mem_Read_det_sz σ h seg hseg a 16 (by decide) (by decide) .Memory_Read_Modify_Write (by decide) i
    hload hl0 hln

/-- A 16-byte read-modify-write read the form requires aligned faults unless the address is aligned
and Kraken's load succeeds. -/
theorem Logical_Mem_Read_fault16rmw (st : MachineState) (σ : St) (h : Inv σ) (hr : Rel st σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) (P : Bits × St → Prop)
    (hQ : ¬ (a.toNat % 16 = 0 ∧ ∃ i, Mem.loadInt st.data.dmem a 16 = some i)) :
    ¬ ((Logical_Mem_Read seg ⟨64, a⟩ 128 .Memory_Read_Modify_Write .Explicitly_Aligned).run σ).All P := by
  rw [show (128 : Int) = ((16 : Nat) : Int) * 8 from rfl]
  by_cases hal : a.toNat % 16 = 0
  · rw [Logical_Mem_Read_aligned σ h seg hseg a 16 (by decide) _ hal]
    cases hl : Mem.loadInt st.data.dmem a 16 with
    | some i => exact absurd ⟨hal, i, hl⟩ hQ
    | none => exact Logical_Mem_Read_fault σ h seg hseg a 16 (by decide) _ (hr.mem ▸ hl) P
  · exact Logical_Mem_Read_misaligned σ h seg hseg a 16 (by decide) _ hal P

theorem setFlag6_ac (b : Bool) (r : BitVec 64) : (setFlag 6 b r).getLsbD 18 = r.getLsbD 18 := by
  rw [setFlag_getLsbD _ _ _ _ (by decide)]; rfl

theorem setFlag6_df (b : Bool) (r : BitVec 64) : (setFlag 6 b r).getLsbD 10 = r.getLsbD 10 := by
  rw [setFlag_getLsbD _ _ _ _ (by decide)]; rfl

theorem flagsOf_setFlag6 (b : Bool) (r : BitVec 64) : flagsOf (setFlag 6 b r) = { flagsOf r with zf := b } := by
  simp only [flagsOf, setFlag_getLsbD _ _ _ _ (by decide : 6 < 64)]; rfl

theorem cx16Tail_run (σ : St) (h : Inv σ) (dmem : Mem 64) (hm : σ.mem = dmem) (hlow : ∀ a, a ∈ dmem → Low a)
    (seg : Segment) (hseg : NullData seg) (A nip : BitVec 64) (hal : A.toNat % 16 = 0) (i : Int)
    (hload : Mem.loadInt dmem A 16 = some i) :
    ((cx16Tail seg A nip ⟨128, BitVec.ofInt 128 i⟩).run (resetStep σ)).Det ((), cx16S A (BitVec.ofInt 128 i) σ nip) := by
  have hσ := Inv_resetStep σ h
  simp only [cx16Tail, run_bind, run_Next_IP_write, Outcome.bind]
  rw [Instr_CMPXCHG16B_run]
  have hτg : ({ resetStep σ with nextIp := nip } : St).gpr = σ.gpr := rfl
  rw [hτg]
  by_cases hc : BitVec.ofInt 128 i = σ.gpr Reg64.rdx.fin ++ σ.gpr Reg64.rax.fin
  · simp only [eq_true hc, ite_true]
    simp only [Outcome.bind]
    refine (Logical_Mem_Write_det16' _ ?_ dmem ?_ hlow seg hseg A hal i hload _).bind_det ?_
    · exact hσ.congr rfl (setFlag6_ac _ _)
    · exact hm
    simp only [run_Branch_Taken, cx16S, eq_true hc, ite_true, resetStep, Bool.false_eq_true, ite_false, run_bind,
      run_Next_IP, run_RIP_write, Outcome.bind]
    exact Outcome.det_of_eq rfl
  · simp only [hc, ite_false]
    simp only [Outcome.bind]
    refine (Logical_Mem_Write_det16' _ ?_ dmem ?_ hlow seg hseg A hal i hload _).bind_det ?_
    · exact hσ.congr rfl (setFlag6_ac _ _)
    · exact hm
    simp only [run_Branch_Taken, cx16S, hc, ite_false, resetStep, Bool.false_eq_true, run_bind,
      run_Next_IP, run_RIP_write, Outcome.bind]
    exact Outcome.det_of_eq rfl

theorem cx16_rel (A : BitVec 64) (old : BitVec 128) (s : MachineData) (σ : St) (pc pc' : Int64)
    (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (j : Int) (hload : Mem.loadInt s.dmem A 16 = some j) :
    Inv (cx16S A old σ pc.toBitVec) ∧ (cx16S A old σ pc.toBitVec).fixed = σ.fixed ∧
      Rel (cx16K A old s pc) (cx16S A old σ pc.toBitVec) := by
  have hg : ∀ q : Reg64, σ.gpr q.fin = s.regs.get64 q := hrel.gpr
  have hlow : ∀ v : BitVec 128, ∀ a, a ∈ Mem.storeInt s.dmem A 16 v.toInt → Low a := fun v =>
    low_storeBytes s.dmem hrel.memLow A 16 j hload _ (Int.toBytes_length _ _)
  have hmem : ∀ v : BitVec 128, σ.mem.storeBytes A (wbytes 16 v) = Mem.storeInt s.dmem A 16 v.toInt := fun v => by
    simp only [Mem.storeInt, hrel.mem]; exact congrArg _ (wbytes_eq 16 v)
  have hacc : σ.gpr Reg64.rdx.fin ++ σ.gpr Reg64.rax.fin = s.regs.get64 .rdx ++ s.regs.get64 .rax := by
    rw [hg, hg]
  have hbx : σ.gpr Reg64.rcx.fin ++ σ.gpr Reg64.rbx.fin = s.regs.get64 .rcx ++ s.regs.get64 .rbx := by
    rw [hg, hg]
  unfold cx16S cx16K
  rw [hacc, hbx]
  by_cases hc : old = s.regs.get64 .rdx ++ s.regs.get64 .rax
  · simp only [eq_true hc, ite_true, beq_iff_eq.mpr hc]
    refine ⟨hinv.congr rfl (setFlag6_ac _ _), rfl,
      { hrel with pc := rfl, mem := hmem _, memLow := hlow _, flags := ?_, df := ?_ }⟩
    · rw [flagsOf_setFlag6, hrel.flags]
    · rw [setFlag6_df]; exact hrel.df
  · have hc' : (old == s.regs.get64 .rdx ++ s.regs.get64 .rax) = false := by
      cases e : (old == s.regs.get64 .rdx ++ s.regs.get64 .rax)
      · rfl
      · exact absurd (beq_iff_eq.mp e) hc
    simp only [hc, ite_false, hc', Bool.false_eq_true]
    refine ⟨hinv.congr rfl (setFlag6_ac _ _), rfl,
      { hrel with
        pc := rfl
        mem := hmem _
        memLow := hlow _
        flags := (by rw [flagsOf_setFlag6, hrel.flags])
        df := (by rw [setFlag6_df]; exact hrel.df)
        gpr := fun q => (by
          simp only [update_fin, Reg64s.get64_set64, hg]
          by_cases h1 : q = Reg64.rax <;> by_cases h2 : q = Reg64.rdx <;> simp_all) }⟩

/-! ## The encoding and the form -/

theorem rows_cmpxchg16b32 (w : Width) (m : AddrExpr) (val : Val) :
    rows (.regular .W32 w (.cmpxchg16b m)) val = rows32 (some m) (cmpxchg16bRows m) := rfl

theorem cx16_rows_aw {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (val : Val)
    (r : Row) (hr : r ∈ rows (.regular aw w (.cmpxchg16b m)) val) :
    r ∈ (cmpxchg16bRows m).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [rows_cmpxchg16b32] at hr; unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · rw [rows_cmpxchg16b] at hr
    exact List.mem_map.mpr ⟨r, hr, Row.withAsz_false_of_ok (cmpxchg16b_rows_ok m r hr)⟩

theorem encode_cx16 {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (choice : Nat) (val : Val) (e : Enc)
    (he : encode (.regular aw w (.cmpxchg16b m)) choice val = some e) :
    e.form = .CMPXCHG16B_MEMdq ∧ e.fields.rexW = true ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, 1, rm) ∧ e.fields.rexB = b ∧ e.fields.rexX = x ∧
      ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧ e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := cx16_rows_aw haw w m val r hr
  generalize (aw == .W32) = a at hr ⊢
  simp only [cmpxchg16bRows, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  obtain ⟨hform, -, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) (.digit 1) trivial m []
      (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding, Place.ofRm], rfl⟩)
      e hm
  refine ⟨by rw [hform]; rfl, by simp [hfl]; rfl, by simp [hfl], wide, md, rm, b, x, tail, hmf,
    by simp [hfl, Place.regBits], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

/-- The spec's `cmpxchg16b m`, up to the memory read. -/
theorem CX16_step (σ : St) (pc : BitVec 64) (e : Enc) (md rm : Nat)
    (hmodrm : e.fields.modrm = some (md, 1, rm)) (hW : e.fields.rexW = true) {aw : Width} (haw : AddrW aw)
    (hasz : e.fields.asz = (aw == .W32)) (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip
      addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.CMPXCHG16B_MEMdq (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ 128 .Memory_Read_Modify_Write .Explicitly_Aligned).run (resetStep σ)).bind
          fun r => (cx16Tail seg addr nip r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  obtain ⟨hc0, -⟩ := adx_condA e pc σ.ds
  simp only [step, Form.CMPXCHG16B_MEMdq, hd_as, hd_mod, hd_rm, hd_ip]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH, hc0, hW, Bool.not_true, Bool.false_eq_true, ite_false, Outcome.bind_assoc,
    cx16Tail, run_bind]

/-- Kraken's `cmpxchg16b m` without `lock` matches Intel's spec, for every memory operand in scope,
at either address size: both fault (#GP) when the address is not 16-byte aligned, and when it is
unmapped. -/
theorem cmpxchg16b_matches {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.cmpxchg16b m)) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ⟨?_⟩
  obtain ⟨hform, hW, hasz, wide, md, rm, b, x, tail, hm, hrm, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_cx16 haw w m choice _ e he
  obtain ⟨dp, hdp, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := CX16_step σ p.lower.toBitVec e md rm hrm hW haw hasz _ _ hEA
  generalize hA : memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp = A at hstep
  have hrun : Sdm.runAtA e p.lower.toBitVec σ =
      ((Logical_Mem_Read seg ⟨64, A⟩ 128 .Memory_Read_Modify_Write .Explicitly_Aligned).run (resetStep σ)).bind
        fun r => (cx16Tail seg A p.upper.toBitVec r.1).run r.2 := by
    simp only [Sdm.runAtA, hform]; exact hstep
  have hK := interp_cmpxchg16b aw w m s₀ p dp hdp
  rw [hA] at hK
  have hfault : ∀ P, ¬ (A.toNat % 16 = 0 ∧ ∃ i, Mem.loadInt s₀.dmem A 16 = some i) →
      ¬ (Sdm.runAtA e p.lower.toBitVec σ).All P := fun P hQ => by
    rw [hrun, Outcome.All_bind]
    exact Logical_Mem_Read_fault16rmw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg hseg A _ hQ
  cases hl : Mem.loadInt s₀.dmem A 16 with
  | none =>
    refine ⟨False, false, fun _ => σ, fun _ => ⟨s₀, p.upper⟩, fun post => ?_, fun _ P => hfault P ?_, fun h => h.elim⟩
    · rw [hK]; simp [hl]
    · simp [hl]
  | some i =>
    have hr := cx16_rel A (BitVec.ofInt 128 i) s₀ σ p.upper _ hinv hrel i hl
    refine ⟨A.toNat % 16 = 0, false, fun _ => cx16S A (BitVec.ofInt 128 i) σ p.upper.toBitVec,
      fun _ => cx16K A (BitVec.ofInt 128 i) s₀ p.upper, fun post => ?_, fun hQ P => hfault P ?_,
      fun hal => ⟨fun P => ?_, fun _ => hr⟩⟩
    · rw [hK]; simp [hl, Pick.all]
    · simp [hQ]
    · have hdet := (Logical_Mem_Read_det16rmw ⟨s₀, p.lower⟩ _ (Inv_resetStep σ hinv) (Rel_resetStep _ σ hrel) seg
        hseg A hal i hl).bind_det (f := fun r => (cx16Tail seg A p.upper.toBitVec r.1).run r.2)
        (b := ((), cx16S A (BitVec.ofInt 128 i) σ p.upper.toBitVec))
        (cx16Tail_run σ hinv s₀.dmem hrel.mem hrel.memLow seg hseg A _ hal i hl)
      rw [hrun]
      exact hdet.all P

/-- Every `cmpxchg16b` at a 64-bit address size: its one row, at every Kraken width. -/
theorem cmpxchg16b_proved (w : Width) (m : AddrExpr) :
    MatchesSDM (.regular .W64 w (.cmpxchg16b m)) ∧ Placeable (.regular .W64 w (.cmpxchg16b m)) :=
  ⟨cmpxchg16b_matches (.inr rfl) w m, placeable_of_one_row _ _ fun _ => rfl⟩

/-- Every `cmpxchg16b` at a 32-bit address size: with a memory operand in scope there, the row at
64 bits with a `67`; otherwise no rows. -/
theorem cmpxchg16b32_proved (w : Width) (m : AddrExpr) :
    MatchesSDM (.regular .W32 w (.cmpxchg16b m)) ∧ Placeable (.regular .W32 w (.cmpxchg16b m)) := by
  cases h : memInScope32 (some m)
  · exact matches_of_no_rows _ fun val => by rw [rows_cmpxchg16b32]; unfold rows32; rw [h]; rfl
  exact ⟨cmpxchg16b_matches (.inl rfl) w m, placeable_of_rows32_one _ (some m) _ (fun val => rfl) h⟩

end KrakenSDM.Spec
