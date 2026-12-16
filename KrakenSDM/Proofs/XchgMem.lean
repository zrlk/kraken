module

public import KrakenSDM.Proofs.Xadd
public import KrakenSDM.Proofs.Xmm
import all Kraken.Mem

/-!
# `xchg` with a memory operand

Soundness and completeness of Kraken's `xchg m, r` (`86 /r` at 8 bits, `87 /r` at 16, 32 and 64
bits) for every memory operand in scope, at either address size, on a processor where the lock
checks pass (the `locks` feature, GAP-17).

The exchange locks implicitly: the spec's form reads with `acquire_lock` and writes with
`release_lock`. The locked read runs Intel's checks (`Check_UC_Lock`, `Check_Split_Lock`,
`Check_Bus_Lock_Trap`), which pass when `MSR_MEMORY_CTRL` bits 28 and 29 and `IA32_DEBUGCTL` bit 2
are clear and the cache-line size is positive (`LocksOff`, from `Inv.noLockChecks` and
`Inv.cacheLine`); the lock markers continue (`lockFeatures`). So a locked read is an ordinary one
(`Logical_Mem_Read_unlocked`) and a locked write is too (`Logical_Mem_Write_unlocked`), and the rest
of the proof follows `xadd m, r` (`Proofs/Xadd.lean`). Nothing is claimed about atomicity: neither
side models other processors.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-! ## The lock checks -/

theorem bit_ne_one (x : BitVec 64) (i : Int) (hi : 0 ≤ i) (h : x.getLsbD i.toNat = false) :
    IsaEq.eq (Sliceable.slice (⟨64, x⟩ : Bits) i 1) (Isa.bv 1 0x1) = false := by
  obtain ⟨k, rfl⟩ := Int.eq_ofNat_of_zero_le hi
  rw [Int.toNat_natCast] at h
  rw [slice_bit, h]
  decide

/-- The state the lock checks read lets them pass: UC-lock disable, split-lock detection and
bus-lock detection off, and a positive cache-line size. -/
def LocksOff (σ : St) : Prop :=
  σ.memoryControl.getLsbD 28 = false ∧ σ.memoryControl.getLsbD 29 = false ∧ σ.debugctl.getLsbD 2 = false ∧
    1 ≤ σ.cacheLineSize

/-- `Inv` with the `locks` feature gives `LocksOff`. -/
theorem locksOff_of {F : Features} {σ : St} (h : Inv σ F) (hl : F.locks) : LocksOff σ :=
  have h1 := h.noLockChecks hl
  ⟨Bool.eq_false_iff.mpr h1.1, Bool.eq_false_iff.mpr h1.2.1, Bool.eq_false_iff.mpr h1.2.2, (h.cacheLine hl).1⟩

theorem Check_UC_Lock_run (σ : St) (hl : LocksOff σ) (mt : Memory_Type) :
    (Check_UC_Lock mt).run σ = .ok ((), σ) := by
  unfold Check_UC_Lock
  split
  · simp only [run_bind, MEMORY_CONTROL, run_get, run_pure, Outcome.bind, MEMORY_CONTROL_Type.UC_LOCK_DISABLE,
      bit_ne_one _ 28 (by decide) hl.1, Bool.false_eq_true, ite_false]
  · rfl

theorem Is_Cache_Split_Access_run (σ : St) (hc : 1 ≤ σ.cacheLineSize) (a : Bits) (n : Nat) (hn : 0 < n) :
    ∃ b, (Is_Cache_Split_Access a ((n : Int) * 8)).run σ = .ok (b, σ) := by
  have h3 : Isa.div ((n : Int) * 8) 8 = .ok n := by simp [Isa.div]; omega
  have hd : ∀ x : Int, 0 ≤ x → Isa.div x σ.cacheLineSize = .ok (x / σ.cacheLineSize) := by
    intro x hx; simp [Isa.div]; omega
  simp only [Is_Cache_Split_Access, run_bind, run_lift_ok, h3, Outcome.bind, Config.Cache_Line_Size, run_get,
    run_pure]
  rw [hd _ (by simp [Isa.Unsigned])]
  simp only [run_lift_ok, Outcome.bind]
  rw [hd _ (by simp [Isa.Unsigned]; omega)]
  simp only [run_lift_ok, Outcome.bind]
  exact ⟨_, rfl⟩

theorem Check_Split_Lock_run (σ : St) (hl : LocksOff σ) (a : Bits) (n : Nat) (hn : 0 < n) :
    (Check_Split_Lock a ((n : Int) * 8)).run σ = .ok ((), σ) := by
  obtain ⟨b, hb⟩ := Is_Cache_Split_Access_run σ hl.2.2.2 a n hn
  unfold Check_Split_Lock
  simp only [run_bind, hb, Outcome.bind]
  cases b
  · rfl
  · simp only [ite_true, run_bind, MEMORY_CONTROL, run_get, run_pure, Outcome.bind,
      MEMORY_CONTROL_Type.SPLIT_LOCK_DISABLE, bit_ne_one _ 29 (by decide) hl.2.1, Bool.false_eq_true, ite_false]

theorem Check_Bus_Lock_Trap_run (σ : St) (hl : LocksOff σ) (a : Bits) (size : Int) (mt : Memory_Type) :
    (Check_Bus_Lock_Trap a size mt).run σ = .ok ((), σ) := by
  unfold Check_Bus_Lock_Trap
  simp only [run_bind, CPUID_BUS_LOCK_DETECT, run_get, run_pure, Outcome.bind]
  cases σ.cpuidBusLockDetect
  · rfl
  · simp only [show Logic.not true = false from rfl, Bool.false_eq_true, ite_false, run_bind, run_get, run_pure,
      Outcome.bind, IA32_DEBUGCTL, IA32_DEBUGCTL_Type.BUS_LOCK_DETECT, CPL, bit_ne_one _ 2 (by decide) hl.2.2.1,
      show ∀ b : Bool, Logic.and false b = false from fun _ => rfl]

theorem lock_marker (name : String) (h : name ∈ lockFeatures) (b : Bool) :
    Unimplemented_Feature name true b = pure () := by
  simp [Unimplemented_Feature, h]

theorem lock_marker_bind {α} (name : String) (h : name ∈ lockFeatures) (b : Bool) (f : Unit → M α) :
    (Unimplemented_Feature name true b >>= f) = f () := by
  rw [lock_marker name h b]; rfl

/-- A write with `release_lock` is an ordinary write: the marker continues. -/
theorem Logical_Mem_Write_unlocked (seg : Segment) (off v : Bits) :
    Logical_Mem_Write seg off v (release_lock := true) = Logical_Mem_Write seg off v := by
  unfold Logical_Mem_Write
  simp only [ite_true, Bool.false_eq_true, ite_false,
    lock_marker_bind "Logical_Mem_Write(release_lock=>True)" (by decide)]

/-- A read-modify-write read with `acquire_lock` of `n` bytes from a `NullData` segment is an
ordinary one, where the lock checks pass (`LocksOff`). -/
theorem Logical_Mem_Read_unlocked (σ : St) (h : Inv σ) (hl : LocksOff σ) (seg : Segment) (hseg : NullData seg)
    (a : BitVec 64) (n : Nat) (hn : 0 < n) :
    (Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8) .Memory_Read_Modify_Write (acquire_lock := true)).run σ =
      (Logical_Mem_Read seg ⟨64, a⟩ ((n : Int) * 8) .Memory_Read_Modify_Write).run σ := by
  have hdiv : ∀ τ : St, ((liftM (Isa.div ((n : Int) * 8) 8) : M Int).run τ) = .ok ((n : Int), τ) := by
    intro τ
    simp only [Isa.div, show (0 ≤ (n : Int) * 8 ∧ (0 : Int) < 8) from ⟨by omega, by decide⟩,
      show (n : Int) * 8 / 8 = n by omega]; rfl
  unfold Logical_Mem_Read
  simp only [run_bind]
  refine Outcome.bind_congr_ok (ok_assert σ _ _) fun r hr => ?_
  rw [hr]
  refine Outcome.bind_congr_ok (ok_assert σ _ _) fun r hr => ?_
  rw [hr, Check_Read_Permission_run σ h, Outcome.bind_ok, Outcome.bind_ok]
  simp only [IsaEq.eq_decide, decide_true, ite_true, run_bind, Check_Write_Permission_run σ h, Outcome.bind_ok]
  refine Outcome.bind_congr_ok (Outcome.All.ok (Create_Logical_Address_all σ seg ⟨64, a⟩ n hn))
    fun p ⟨hp, hs, ho, hnb, _⟩ => ?_
  rw [hp]
  refine Outcome.bind_congr_ok (Translate_Logical_To_Linear_ok σ h p.1 seg hseg a n ⟨hs, ho, hnb⟩)
    fun q ⟨hq, hla, hnb'⟩ => ?_
  simp only [hq, hdiv, Outcome.bind_ok, breakpoint_read_run σ h]
  cases hload : Mem.loadInt σ.mem a n with
  | none => simp only [Translate_Linear_To_Physical_fault σ q.1 _ a n hla hnb' hload, Outcome.bind]
  | some i =>
    simp only [Translate_Linear_To_Physical_run σ q.1 _ a n hla hnb' i hload, Outcome.bind_ok, ite_true,
      Bool.false_eq_true, ite_false, run_bind, Isa.assert, run_lift_ok, Check_UC_Lock_run σ hl,
      Check_Split_Lock_run σ hl _ n hn, Check_Bus_Lock_Trap_run σ hl, Is_Aligned_run σ a n hn,
      lock_marker_bind "LockedMemRead" (by decide),
      lock_marker_bind "Logical_Mem_Read(acquire_lock=>True)" (by decide), Outcome.pure_eq, ite_self]

/-- `Logical_Mem_Read_unlocked` at the size of a Kraken width. -/
theorem Logical_Mem_Read_unlocked_w (w : Width) (σ : St) (h : Inv σ) (hl : LocksOff σ) (seg : Segment)
    (hseg : NullData seg) (a : BitVec 64) :
    (Logical_Mem_Read seg ⟨64, a⟩ (w.bits : Int) .Memory_Read_Modify_Write (acquire_lock := true)).run σ =
      (Logical_Mem_Read seg ⟨64, a⟩ (w.bits : Int) .Memory_Read_Modify_Write).run σ := by
  cases w
  · exact Logical_Mem_Read_unlocked σ h hl seg hseg a 1 (by decide)
  · exact Logical_Mem_Read_unlocked σ h hl seg hseg a 2 (by decide)
  · exact Logical_Mem_Read_unlocked σ h hl seg hseg a 4 (by decide)
  · exact Logical_Mem_Read_unlocked σ h hl seg hseg a 8 (by decide)

/-! ## Kraken's side -/

/-- Kraken's state after `xchg` with the memory at `A`, which held `a`, and register `r`. -/
def xchgMK {w} (A : BitVec 64) (a : BitVec w.bits) (r : Reg w) (s : MachineData) (pc : Int64) : MachineState :=
  ⟨{ s with dmem := Mem.storeInt s.dmem A w.bytes (s.regs.get r).toInt }.setReg r a, pc⟩

theorem interp_xchg_mr [Labels] (aw w : Width) (m : AddrExpr) (r : Reg w) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.xchg (.mem m) r)) st p).All post ↔
    ∃ i, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some i ∧
      post (xchgMK (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt w.bits i) r st p.upper) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, MachineData.rmw, Kraken.Effects.rmw, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr]
  rw [Kraken.Effects.All_require_read_access, Kraken.Effects.All_require_write_access]
  cases h : Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes with
  | none => simp [Kraken.Effects.All]
  | some i =>
    simp only [Option.some.injEq, exists_eq_left', Kraken.Effects.All]
    rfl

/-! ## The spec's side -/

/-- The spec's `xchg m, r` once memory is read, from `Next_IP` on: memory gets the register's value
`src2`, then `WRs` writes the old value `src1` to the register. -/
def xchgMTail (WRs : Bits → M Unit) (seg : Segment) (addr nip : BitVec 64) (src2 src1 : Bits) : M Unit := do
  Next_IP_write ⟨64, nip⟩
  Logical_Mem_Write seg ⟨64, addr⟩ src2
  WRs src1
  unless (← Branch_Taken) do RIP_write (← Next_IP)

/-- The spec's state after `xchg` with the memory at `addr`, which held `a`, and register `s`
holding `b`. -/
def xchgMS {w} (s : Reg w) (addr : BitVec 64) (a b : BitVec w.bits) (σ : St) (nip : BitVec 64) : St :=
  xPost σ (setG s σ.gpr a) (σ.mem.storeBytes addr (wbytes w.bytes b)) σ.rflags nip

theorem xchgMTail_run (w : Width) {s : Reg w} {WRs : Bits → M Unit} (hs : WritesReg WRs s) (σ : St) (h : Inv σ)
    (dmem : Mem 64) (hm : σ.mem = dmem) (hlow : ∀ a, a ∈ dmem → Low a) (seg : Segment) (hseg : NullData seg)
    (addr nip : BitVec 64) (b : BitVec w.bits) (i : Int) (hload : Mem.loadInt dmem addr w.bytes = some i) :
    ((xchgMTail WRs seg addr nip ⟨w.bits, b⟩ ⟨w.bits, BitVec.ofInt w.bits i⟩).run (resetStep σ)).Det
      ((), xchgMS s addr (BitVec.ofInt w.bits i) b σ nip) := by
  have hσ := Inv_resetStep σ h
  have hlma := h.longMode.2; have hcs := h.cs64
  simp only [xchgMTail, run_bind, run_Next_IP_write, Outcome.bind]
  generalize hτ : ({ resetStep σ with nextIp := nip } : St) = τ
  have hτi : Inv τ := by subst hτ; exact hσ.congr rfl rfl
  have hτm : τ.mem = dmem := by subst hτ; exact hm
  refine (Logical_Mem_Write_det_w w τ hτi dmem hτm hlow seg hseg addr i hload _).bind_det ?_
  subst hτ
  rw [hs]
  · simp only [Outcome.bind, run_Branch_Taken, resetStep, Bool.false_eq_true, ite_false, run_bind, run_Next_IP,
      run_RIP_write]
    exact Outcome.det_of_eq rfl
  all_goals first | exact hlma | exact hcs

theorem XCHG_MR_step (w : Width) (s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, s.num % 8, rm)) (hrexR : e.fields.rexR = s.num / 8)
    (ho : e.operandSize = w.bits) (addr nip : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset)
      nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.XCHG_MEMv_GPRv_1 (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ (w.bits : Int) .Memory_Read_Modify_Write (acquire_lock := true)).run
          (resetStep σ)).bind fun r =>
          (xchgMTail (Write_GPR (idx s)) seg addr nip ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  obtain ⟨hd_as, hd_os, hd_mod, hd_rm, hd_ip⟩ := mi_decodeA e pc σ.ds md _ rm hmodrm w ho haw hasz
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++
      (e.decodeA pc σ.ds).reg = idx s := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  simp only [step, Form.XCHG_MEMv_GPRv_1, hd_as, hd_os, hd_mod, hd_rm, hd_ip, hd_reg, Instr_XCHG, Id.run_pure,
    Logical_Mem_Write_unlocked]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH]
  rw [Read_GPR_run (resetStep σ) hlma hcs]
  simp only [Outcome.bind, slice_low, Outcome.bind_assoc, xchgMTail, run_bind]
  rfl

theorem XCHG_MR8_step (s : Reg .W8) (σ : St) (h : Inv σ) (regs : Reg64s)
    (hg : ∀ q : Reg64, σ.gpr q.fin = regs.get64 q) (pc : BitVec 64) (e : Enc)
    (md rm : Nat) (hmodrm : e.fields.modrm = some (md, (regNum s).1 % 8, rm)) (hrexR : e.fields.rexR = (regNum s).1 / 8)
    (hs1 : (regNum s).2.1 → e.rex = true) (hs2 : (regNum s).2.2 → e.rex = false) (addr nip : BitVec 64)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    {u : Bool} (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset)
      nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step (Form.XCHG_MEMb_GPR8_1 (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Read seg ⟨64, addr⟩ ((Width.W8.bits : Nat) : Int) .Memory_Read_Modify_Write
          (acquire_lock := true)).run (resetStep σ)).bind fun r =>
          (xchgMTail (Write_GPR8 (bits8 s) e.rex) seg addr nip ⟨8, regs.get s⟩ r.1).run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by
    simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg =
      bits8 s := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some]
  have hg' : ∀ q : Reg64, (resetStep σ).gpr q.fin = regs.get64 q := hg
  simp only [step, Form.XCHG_MEMb_GPR8_1, hd_as, hd_mod, hd_rm, hd_ip, hd_reg, rexflagA, Instr_XCHG, Id.run_pure,
    Logical_Mem_Write_unlocked]
  simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE]
  simp only [Outcome.bind, hH]
  rw [readsReg8 s e.rex hs1 hs2 (resetStep σ) regs hlma hcs hg']
  simp only [Outcome.bind, Outcome.bind_assoc, xchgMTail, run_bind]
  rfl

/-! ## Encodings -/

theorem rows_xchg32 (w : Width) (dst : Dst w) (src : Reg w) (val : Val) :
    rows (.regular .W32 w (.xchg dst src)) val = rows32 dst.mem? (xchgRows w dst src) := rfl

/-- The rows of `xchg m, r` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem xchg_m_rows {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (s : Reg w) (val : Val)
    (r : Row) (hr : r ∈ rows (.regular aw w (.xchg (.mem m) s)) val) :
    r ∈ (xchgRows w (.mem m) s).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [rows_xchg32] at hr; unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · rw [rows_xchg] at hr
    exact List.mem_map.mpr ⟨r, hr, Row.withAsz_false_of_ok (xchg_rows_ok w _ s r hr)⟩

theorem encode_xchg_mr {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (s : Reg64) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc) (he : encode (.regular aw w (.xchg (.mem m) (.low s w))) choice val = some e) :
    e.form = .XCHG_MEMv_GPRv_1 ∧ e.operandSize = w.bits ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, s.num % 8, rm) ∧ e.fields.rexR = s.num / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := xchg_m_rows haw w m _ val r hr
  have hx : xchgRows w (.mem m) (.low s w) =
      [row w .XCHG_MEMv_GPRv_1 [.ofReg (.low s w), .ofRm (.mem m : Dst w)]] := by
    cases w <;> first | exact absurd hw id | rfl
  generalize (aw == .W32) = a at hr ⊢
  simp only [hx, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  obtain ⟨hform, ho, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg (Reg.low s w)) m []
      (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding,
        Place.ofRm], rfl⟩) e hm
  simp only [Place.regBits_ofReg, regNum_low_fst] at hfl
  refine ⟨by rw [hform]; rfl, ?_, by simp [hfl], wide, md, rm, b, x, tail, hmf,
    by simp [hfl], by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩
  rw [ho]; cases w <;> first | exact absurd hw id |
    simp (config := {decide := true}) [Row.withAsz, row, formRow, form_encoding, FormEncoding.sizeFor]

theorem encode_xchg_mr8 {aw : Width} (haw : AddrW aw) (s : Reg .W8) (m : AddrExpr)
    (choice : Nat) (val : Val) (e : Enc) (he : encode (.regular aw .W8 (.xchg (.mem m) s)) choice val = some e) :
    e.form = .XCHG_MEMb_GPR8_1 ∧ ((regNum s).2.1 → e.rex = true) ∧
      ((regNum s).2.2 → e.rex = false) ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, (regNum s).1 % 8, rm) ∧ e.fields.rexR = (regNum s).1 / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := xchg_m_rows haw .W8 m _ val r hr
  have hx : xchgRows .W8 (.mem m) s = [row .W8 .XCHG_MEMb_GPR8_1 [.ofReg s, .ofRm (.mem m : Dst .W8)]] := rfl
  generalize (aw == .W32) = a at hr ⊢
  simp only [hx, List.map_cons, List.map_nil, List.mem_singleton] at hr
  subst hr
  obtain ⟨hf, -, ⟨y, hy⟩, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
    encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg s) m [] (pre_len_le _ _)
      (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding, Place.ofRm], rfl⟩) e hm
  obtain ⟨h1, h2⟩ := Enc.rex_of_fields e y hy
  simp only [hfl, Place.regBits_ofReg] at h1 h2
  refine ⟨by rw [hf]; rfl, h1, h2, by simp [hfl], wide, md, rm, b, x, tail, hmf, by simp [hfl], by simp [hfl],
    by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

/-! ## The proofs -/

theorem xchgM_rel {w} (r : Reg w) (A : BitVec 64) (a : BitVec w.bits) (s : MachineData) (σ : St) (pc pc' : Int64)
    (hinv : Inv σ) (hrel : Rel ⟨s, pc'⟩ σ) (i : Int) (hload : Mem.loadInt s.dmem A w.bytes = some i) :
    Inv (xchgMS r A a (s.regs.get r) σ pc.toBitVec) ∧ (xchgMS r A a (s.regs.get r) σ pc.toBitVec).fixed = σ.fixed ∧
      Rel (xchgMK A a r s pc) (xchgMS r A a (s.regs.get r) σ pc.toBitVec) :=
  have hm := store_rel w A (s.regs.get r) s σ hrel i hload
  xPost_rel σ _ _ _ _ _ s pc' hinv hrel (setG_rel r _ _ hrel.gpr _) rfl hrel.flags rfl rfl rfl rfl hm.1 hm.2

/-- The `locks` feature of `xchg` with memory gives `LocksOff`. -/
theorem xchg_locks {aw w : Width} (m : AddrExpr) (r : Reg w) :
    ∀ F : Features, (Instr.regular aw w (.xchg (.mem m) r)).features ≤ F → ∀ σ, Inv σ F → LocksOff σ :=
  fun _ hF _ h => locksOff_of h (hF.2.2.2.2.2.2 rfl)

/-- Kraken's `xchg m, r` at 16, 32 or 64 bits matches Intel's spec, for every memory operand in
scope, at either address size, where the lock checks pass. -/
theorem xchg_mr_matches {aw : Width} (haw : AddrW aw) (w : Width) (hw : Wide w) (s : Reg64) (m : AddrExpr) :
    MatchesSDM (.regular aw w (.xchg (.mem m) (.low s w))) := by
  refine matches_of_memWithA _ LocksOff (xchg_locks m _)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hL => MemStepG.ofPicks ?_
  obtain ⟨hform, ho, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_xchg_mr haw w hw s m choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := XCHG_MR_step w s σ hinv _ e md rm hrm hR ho _ _ haw hasz hEA
  have hx : (σ.gpr s.fin).setWidth w.bits = s₀.regs.get (.low s w) := by rw [Reg64s.get_low, hrel.gpr]
  rw [hx, Logical_Mem_Read_unlocked_w w _ (Inv_resetStep σ hinv) hL seg hseg] at hstep
  exact ⟨resetStep σ, w, seg, _, .Memory_Read_Modify_Write, _, false,
    fun v _ => xchgMS (.low s w) (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt w.bits v)
      (s₀.regs.get (.low s w)) σ p.upper.toBitVec,
    fun v _ => xchgMK (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt w.bits v) (.low s w) s₀ p.upper,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtA, hform, FormName.run_XCHG_MEMv_GPRv_1]; exact hstep,
    fun post => interp_xchg_mr aw w m _ s₀ p dp hd post,
    fun v hload => ⟨picks_of_det (xchgMTail_run w (writesReg_w w hw s) σ hinv s₀.dmem hrel.mem hrel.memLow seg hseg
      _ _ _ v hload), fun _ => xchgM_rel _ _ _ s₀ σ p.upper _ hinv hrel v hload⟩⟩

/-- Kraken's 8-bit `xchg m, r8` matches Intel's spec, for every 8-bit register and memory operand
in scope, at either address size, where the lock checks pass. -/
theorem xchg_mr8_matches {aw : Width} (haw : AddrW aw) (s : Reg .W8) (m : AddrExpr) :
    MatchesSDM (.regular aw .W8 (.xchg (.mem m) s)) := by
  refine matches_of_memWithA _ LocksOff (xchg_locks m _)
    fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ hL => MemStepG.ofPicks ?_
  obtain ⟨hform, hs1, hs2, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_xchg_mr8 haw s m choice _ e he
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := XCHG_MR8_step s σ hinv s₀.regs hrel.gpr _ e md rm hrm hR hs1 hs2 _ _ haw hasz hEA
  rw [Logical_Mem_Read_unlocked_w .W8 _ (Inv_resetStep σ hinv) hL seg hseg] at hstep
  exact ⟨resetStep σ, .W8, seg, _, .Memory_Read_Modify_Write, _, false,
    fun v _ => xchgMS s (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt 8 v) (s₀.regs.get s) σ
      p.upper.toBitVec,
    fun v _ => xchgMK (memAddrA aw s₀.regs.get64 p.upper.toBitVec m dp) (BitVec.ofInt 8 v) s s₀ p.upper,
    Inv_resetStep σ hinv, Rel_resetStep _ σ hrel, hseg, by decide,
    by simp only [Sdm.runAtA, hform, FormName.run_XCHG_MEMb_GPR8_1]; exact hstep,
    fun post => interp_xchg_mr aw .W8 m _ s₀ p dp hd post,
    fun v hload => ⟨picks_of_det (xchgMTail_run .W8 (writesReg8 s e.rex hs1 hs2) σ hinv s₀.dmem hrel.mem
      hrel.memLow seg hseg _ _ _ v hload), fun _ => xchgM_rel _ _ _ s₀ σ p.upper _ hinv hrel v hload⟩⟩

/-! ## Every encodable `xchg` -/

theorem xchg_mem_matches {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (src : Reg w) :
    MatchesSDM (.regular aw w (.xchg (.mem m) src)) := by
  by_cases h8 : w = .W8
  · subst h8; exact xchg_mr8_matches haw src m
  have hw : Wide w := by cases w <;> first | trivial | exact absurd rfl h8
  cases src with
  | low s _ => exact xchg_mr_matches haw w hw s m
  | _ => exact absurd hw id

/-- Every `xchg` at a 64-bit address size has `MatchesSDM` and `Placeable`. -/
theorem xchg_proved (w : Width) (dst : Dst w) (src : Reg w) :
    MatchesSDM (.regular .W64 w (.xchg dst src)) ∧ Placeable (.regular .W64 w (.xchg dst src)) := by
  rcases dst with d | m
  · exact ⟨xchg_matches _ d src, xchg_placeable _ d src⟩
  · exact ⟨xchg_mem_matches (.inr rfl) w m src,
      placeable_of_one_row _ _ fun val => (rows_xchg w (.mem m) src val).trans rfl⟩

/-- Every `xchg` at a 32-bit address size has `MatchesSDM` and `Placeable`: a memory operand in
scope there has the row at 64 bits with a `67`, and every other shape none. -/
theorem xchg32_proved (w : Width) (dst : Dst w) (src : Reg w) :
    MatchesSDM (.regular .W32 w (.xchg dst src)) ∧ Placeable (.regular .W32 w (.xchg dst src)) := by
  cases h : memInScope32 dst.mem?
  · exact matches_of_no_rows _ fun val => by rw [rows_xchg32]; unfold rows32; rw [h]; rfl
  rcases dst with d | m
  · cases h
  exact ⟨xchg_mem_matches (.inl rfl) w m src,
    placeable_of_rows32_one _ (some m) _ (fun val => (rows_xchg32 w _ src val).trans rfl) h⟩

end KrakenSDM.Spec
