module

public import KrakenSDM.Proofs.Mov
public import KrakenSDM.Proofs.Adx
import all Kraken.Mem

/-!
# `movnti`

Soundness and completeness of Kraken's `movnti m, r` (`0F C3 /r`, `REX.W 0F C3 /r`) at 32 and 64
bits, for every memory operand in scope, at either address size: a store of the register, as
`mov m, r`.

The spec's form passes `non_temporal_hint => True` to `Logical_Mem_Write`, which then marks the
translation's memory type write-combining (unless it is uncacheable or write-protected); the
environment's `Physical_Mem_Write` does not read the memory type, so the write is the plain one
(`Logical_Mem_Write_nt`). The form's checks (`LOCK`, `66`, `F2`/`F3`, `REX.W` against the form)
pass on the encoder's bytes.
-/

@[expose] public section

namespace KrakenSDM.Spec

/-- The non-temporal hint changes only the translation's memory type, which `Physical_Mem_Write`
does not read: the write is the plain one. -/
theorem Logical_Mem_Write_nt (seg : Segment) (off v : Bits) (σ : St) :
    (Logical_Mem_Write seg off v (non_temporal_hint := true)).run σ = (Logical_Mem_Write seg off v).run σ := by
  unfold Logical_Mem_Write
  simp only [run_bind, Bool.false_eq_true, ite_false, ite_true]
  have hp : ∀ (q : Address_Translation) (t : Memory_Type), Physical_Mem_Write (q.set_translation1
      (q.translation1.set_memory_type t)) (↑v.w) v = Physical_Mem_Write q (↑v.w) v := fun _ _ => rfl
  simp only [hp, ite_self]

/-- `movnti`'s form at width `w` (32 or 64 bits). -/
def movntiForm (w : Width) : FormName := if w == .W64 then .MOVNTI_MEMq_GPR64 else .MOVNTI_MEMd_GPR32_1

/-- The spec's `movnti m, r` at 32 or 64 bits, up to the store: the plain store of `mov`. -/
theorem MOVNTI_step (w : Width) (hw : w = .W32 ∨ w = .W64) (s : Reg64) (σ : St) (h : Inv σ) (pc : BitVec 64)
    (e : Enc) (md rm : Nat) (hmodrm : e.fields.modrm = some (md, s.num % 8, rm)) (hrexR : e.fields.rexR = s.num / 8)
    (hW : e.fields.rexW = (w == .W64)) (hosz : e.fields.osz = false) (hrep0 : e.fields.rep = none)
    {aw : Width} (haw : AddrW aw) (hasz : e.fields.asz = (aw == .W32))
    (addr nip : BitVec 64) {u : Bool}
    (hEA : EAIsNA (resetStep σ) 1 aw (e.decodeA pc σ.ds).context md rm (pc + BitVec.ofNat 64 e.ipOffset) nip nip addr u) :
    ∃ seg : Segment, NullData seg ∧
      (step ((movntiForm w).run (e.decodeA pc σ.ds))).run σ =
        ((Logical_Mem_Write seg ⟨64, addr⟩ ⟨w.bits, (σ.gpr s.fin).setWidth w.bits⟩).run (popStart σ nip)).bind
          fun r => setMemTail.run r.2 := by
  obtain ⟨ea, seg, rr, hE, hseg, hH⟩ := hEA
  refine ⟨seg, hseg, ?_⟩
  have hlma := h.longMode.2; have hcs := h.cs64
  have hd_as : (e.decodeA pc σ.ds).address_size = aw.bits := e.addressSize_eq haw hasz
  have hd_mod : (e.decodeA pc σ.ds).mod = Isa.bv 2 md := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_rm : (e.decodeA pc σ.ds).rm = Isa.bv 3 rm := by simp only [Enc.decodeA, Enc.decode, hmodrm, Option.getD_some]
  have hd_ip : (e.decodeA pc σ.ds).ip = ⟨64, pc + BitVec.ofNat 64 e.ipOffset⟩ := rfl
  have hd_reg : (e.decodeA pc σ.ds).context.rex_r4 ++ (e.decodeA pc σ.ds).context.rex_r3 ++ (e.decodeA pc σ.ds).reg = idx s := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, hmodrm, hrexR, Option.getD_some, idx_bits]
  have hd_lock : (e.decodeA pc σ.ds).context.lock_prefix_present = false := rfl
  have hrep : (e.decodeA pc σ.ds).context.rep_prefix = 0 := by
    simp only [Enc.decodeA, Enc.contextA, Enc.decode, Enc.context, Fields.repByte, hrep0]
  have ho : (e.decodeA pc σ.ds).context.osz_prefix_present = false := hosz
  obtain ⟨hc0, hc1⟩ := adx_condA e pc σ.ds
  rcases hw with rfl | rfl <;>
    simp only [movntiForm, show (Width.W32 == Width.W64) = false from rfl, show (Width.W64 == Width.W64) = true from rfl,
      Bool.false_eq_true, ite_false, ite_true, FormName.run_MOVNTI_MEMd_GPR32_1, FormName.run_MOVNTI_MEMq_GPR64] <;>
    simp only [step, Form.MOVNTI_MEMd_GPR32_1, Form.MOVNTI_MEMq_GPR64, hd_as, hd_mod, hd_rm, hd_ip, hd_reg,
      Instr_MOV_eq] <;>
    simp only [run_bind, run_Branch_Taken_write, run_modify, Outcome.bind] <;>
    rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hE] <;>
    simp only [Outcome.bind] <;>
    rw [Read_GPR_run (resetStep σ) hlma hcs] <;>
    simp (config := {decide := true}) only [Outcome.bind, hH, show ((32 : Int)) = ((32 : Nat) : Int) from rfl,
      show ((64 : Int)) = ((64 : Nat) : Int) from rfl, slice_low, hrep, ho, IsaEq.eq_decide, decide_true,
      Logic.not_bool, Logic.and_bool, Bool.not_false, Bool.and_true, Bool.not_true, Bool.false_eq_true, ite_false,
      run_pure, cond_LockPrefix_run, hd_lock, hc0, hc1, hW, cond_OSZ_Prefix, cond_REP_Not0, bne_self_eq_false,
      run_bind, run_Next_IP_write, Logical_Mem_Write_nt] <;>
    rfl

/-- Kraken's `movnti m, r`: the store must succeed. -/
theorem interp_movnti [Labels] {aw w : Width} (m : AddrExpr) (r : Reg w) (st : MachineData) (p : Std.Rco Int64)
    (dp : Int64) (hd : m.disp.interp! p = dp) (post : MachineState → Prop) :
    (Kraken.run (.regular aw w (.movnti m r)) st p).All post ↔
      (∃ j, Mem.loadInt st.dmem (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) w.bytes = some j) ∧
      Pick.all false (fun _ => post (movMemK w (memAddrA aw st.regs.get64 p.upper.toBitVec m dp) (st.regs.get r) st
        p.upper)) := by
  simp only [Kraken.run, Instr.interp, Operation.interp, Kraken.Effects.All]
  simp only [interp_addrA hd, zeroExtend_memAddr, MachineData.store, Kraken.Effects.All_require_write_access]
  split
  · rename_i j hj; simp only [Kraken.Effects.All, Pick.all, hj]; exact ⟨fun h => ⟨⟨j, rfl⟩, h⟩, fun h => h.2⟩
  · rename_i hj; simp [Kraken.Effects.All, hj]

theorem rows_movnti32 (w : Width) (m : AddrExpr) (src : Reg w) (val : Val) :
    rows (.regular .W32 w (.movnti m src)) val = rows32 (some m) (movntiRows w m src) := rfl

/-- The rows of `movnti m, r` at address size `aw`: those at 64 bits, with a `67` at 32. -/
theorem movnti_rows_aw {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (s : Reg w) (val : Val)
    (r : Row) (hr : r ∈ rows (.regular aw w (.movnti m s)) val) :
    r ∈ (movntiRows w m s).map (·.withAsz (aw == .W32)) := by
  rcases haw with rfl | rfl
  · rw [rows_movnti32] at hr; unfold rows32 at hr
    split at hr
    · exact hr
    · cases hr
  · rw [rows_movnti] at hr
    exact List.mem_map.mpr ⟨r, hr, Row.withAsz_false_of_ok (movnti_rows_ok w m s r hr)⟩

theorem encode_movnti {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (s : Reg w)
    (choice : Nat) (val : Val) (e : Enc) (he : encode (.regular aw w (.movnti m s)) choice val = some e) :
    (w = .W32 ∨ w = .W64) ∧ e.form = movntiForm w ∧ e.fields.rexW = (w == .W64) ∧ e.fields.osz = false ∧
    e.fields.rep = none ∧ e.fields.asz = (aw == .W32) ∧
    ∃ wide md rm b x tail, memFields val wide m = some (md, rm, b, x, tail) ∧
      e.fields.modrm = some (md, (regNum s).1 % 8, rm) ∧ e.fields.rexR = (regNum s).1 / 8 ∧ e.fields.rexB = b ∧
      e.fields.rexX = x ∧ ∃ pre : List UInt8, pre.length = e.ipOffset ∧ e.bytes = pre ++ tail ++ [] ∧
      e.bytes.length ≤ 15 := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  have hr := movnti_rows_aw haw w m s val r hr
  generalize (aw == .W32) = a at hr ⊢
  cases w <;> simp only [movntiRows, List.map_nil, List.not_mem_nil, List.map_cons, List.mem_singleton] at hr
  all_goals
    subst hr
    obtain ⟨hform, -, -, md, rm, b, x, tail, hmf, hfl, pre, hpre, hb, h15⟩ :=
      encode_mem_rowA val wide _ _ _ _ a rfl (FormName.opcodeBytes_length _) _ (Place.ofReg_inReg s) m []
        (pre_len_le _ _) (Or.inl ⟨by simp [Row.withAsz, row, formRow, FormName.digits, form_encoding, Place.ofRm], rfl⟩)
        e hm
    simp only [Place.regBits_ofReg] at hfl
    refine ⟨by decide, by rw [hform]; rfl, by simp [hfl]; rfl, by simp [hfl]; rfl, by simp [hfl], by simp [hfl],
      wide, md, rm, b, x, tail, hmf, by simp [hfl], by simp [hfl], by simp [hfl], by simp [hfl], pre, hpre, hb, h15⟩

/-- Kraken's `movnti m, r` matches Intel's spec at 32 and 64 bits, for every memory operand in
scope, at either address size: nothing is read first, and the store faults on both sides or on
neither. -/
theorem movnti_matches {aw : Width} (haw : AddrW aw) (w : Width) (m : AddrExpr) (s : Reg64) :
    MatchesSDM (.regular aw w (.movnti m (.low s w))) := by
  refine matches_of_faultA _ fun p choice e he s₀ σ ⟨hinv, hrel, hplaced⟩ => ?_
  obtain ⟨hw, hform, hW, hosz, hrep, hasz, wide, md, rm, b, x, tail, hm, hrm, hR, hB, hX, pre, hpre, hbytes, h15⟩ :=
    encode_movnti haw w m _ choice _ e he
  simp only [regNum_low_fst] at hrm hR
  obtain ⟨dp, hd, hEA⟩ := ea_mem_atNA σ hinv e p hplaced hrel _ wide 1 m md rm b x tail
    (by rw [memFieldsN_one]; exact hm) hB hX aw haw pre [] hbytes h15
  have hup : p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length) = p.upper.toBitVec := by
    rw [hplaced.len, hbytes]; simp
  rw [hup, hpre] at hEA
  obtain ⟨seg, hseg, hstep⟩ := MOVNTI_step w hw s σ hinv p.lower.toBitVec e md rm hrm hR hW hosz hrep haw hasz _ _ hEA
  have hx : (σ.gpr s.fin).setWidth w.bits = s₀.regs.get (.low s w) := by rw [Reg64s.get_low, hrel.gpr]
  refine movStore_step _ e s₀ p σ hinv hrel w seg hseg _ (s₀.regs.get (.low s w)) ?_ (interp_movnti m _ s₀ p dp hd)
  simp only [Sdm.runAtA, hform]
  rw [hstep, hx]

/-- Every `movnti` at a 64-bit address size has `MatchesSDM` and `Placeable`: at 32 and 64 bits it
has its one row, and otherwise none. -/
theorem movnti_proved (w : Width) (m : AddrExpr) (src : Reg w) :
    MatchesSDM (.regular .W64 w (.movnti m src)) ∧ Placeable (.regular .W64 w (.movnti m src)) := by
  cases w
  · exact matches_of_no_rows _ fun val => rfl
  · exact matches_of_no_rows _ fun val => rfl
  all_goals
    cases src with
    | low s _ => exact ⟨movnti_matches (.inr rfl) _ m s, placeable_of_one_row _ _ fun val => rfl⟩

/-- Every `movnti` at a 32-bit address size: with a memory operand in scope there, at 32 or 64
bits, the row at 64 bits with a `67`; otherwise no rows. -/
theorem movnti32_proved (w : Width) (m : AddrExpr) (src : Reg w) :
    MatchesSDM (.regular .W32 w (.movnti m src)) ∧ Placeable (.regular .W32 w (.movnti m src)) := by
  cases h : memInScope32 (some m)
  · exact matches_of_no_rows _ fun val => by rw [rows_movnti32]; unfold rows32; rw [h]; rfl
  cases w
  · exact matches_of_no_rows _ fun val => by rw [rows_movnti32]; unfold rows32; rw [h]; rfl
  · exact matches_of_no_rows _ fun val => by rw [rows_movnti32]; unfold rows32; rw [h]; rfl
  all_goals
    cases src with
    | low s _ => exact ⟨movnti_matches (.inl rfl) _ m s, placeable_of_rows32_one _ (some m) _ (fun val => rfl) h⟩

end KrakenSDM.Spec
