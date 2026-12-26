module

public import KrakenASL.Proofs.Ldaprb
import all Kraken.Mem

/-! # `LDAPR` (no offset): load-acquire RCpc register, 32 and 64 bits

Like `LDAPRB` (`Proofs/Ldaprb.lean`), its decode needs FEAT_LRCPC, and it makes an acquire access
descriptor (`AcqAcc`); unlike it, its access has 4 or 8 bytes, so the acquire matters: with
FEAT_LSE2 and `SCTLR_ELx.nAA` clear, the spec's alignment check faults on an access that crosses an
aligned 16 bytes. Inside one it passes (`checkAlign_acq_in16`), with or without FEAT_LSE2, and the
rest of `Mem` is that of an ordinary load (`mem_read_of`). Kraken's `LDAPR` faults unless the
address is a multiple of the access size (`UnscaledAddrExpr.checkAlignment`), which lies inside an
aligned 16 bytes: so where Kraken completes the spec does, and where the address is aligned
(`AlignOK`) the spec completes only where Kraken does. Where it is not, inside an aligned 16 bytes,
the spec completes and Kraken faults (`ldapr_unaligned`, for `completePre_needed`). -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.Ldapr

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.LdrStr
  KrakenASL.Proofs.LdUr KrakenASL.Proofs.Ldaprb

theorem fld (size : BitVec 2) (rn rt : BitVec 5) :
    ((ldaprWord size rn rt : BitVec 32) >>> 30).setWidth 2 = size ∧
    ((ldaprWord size rn rt : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((ldaprWord size rn rt : BitVec 32) >>> 0).setWidth 5 = rt := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i hi <;>
    simp only [ldaprWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|i <;> first | omega | simp

theorem matches_apr (w : RegWidth) (rn rt : BitVec 5) :
    (Cls.encodings .instr_ldapr_iclass_no_offset).any
      (·.matches (ldaprWord (w : MemWidth).sizeField rn rt)) = true := by
  cases w
  · have h : ldaprWord MemWidth.W32.sizeField rn rt &&& 0xfffffc00#32 = 0xb8bfc000#32 :=
      ldapr_fixed32 rn rt
    simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil,
      Bool.and_true, h]
    decide
  · have h : ldaprWord MemWidth.W64.sizeField rn rt &&& 0xfffffc00#32 = 0xf8bfc000#32 :=
      ldapr_fixed64 rn rt
    simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil,
      Bool.and_true, h]
    decide

/-! ## The acquire access of 4 or 8 bytes -/

/-- An access of `k` bytes, `0 < k ≤ 16`, that stays inside an aligned 16 bytes. -/
theorem allInQ_of (σ : St) (addr : BitVec 64) (k : Nat) (hk : 0 < k)
    (hin : addr.toNat % 16 + k ≤ 16) :
    (AllInAlignedQuantity 64 ⟨64, addr⟩ (k : Int) 16).run σ = .ok (true, σ) := by
  have hx := addr.isLt
  have e1 : (BitVec.ofInt 64 ((addr.toNat : Int) + ((k : Int) - 1))).toNat = addr.toNat + k - 1 := by
    rw [BitVec.toNat_ofInt]; omega
  have e0 : ∀ a b : Int, a.emod b = a % b := fun _ _ => rfl
  simp [AllInAlignedQuantity, AlignDownSize, «AlignDownSize-1», Asl.assert, Asl.checkInt, Asl.mod,
    Asl.Int.slice, Bits.UInt, Bits.addInt, Asl.Bits.eq, e1, e0]
  have key : ((addr.toNat + k - 1 : Nat) : Int) - ((addr.toNat + k - 1 : Nat) : Int) % 16 =
      (addr.toNat : Int) - (addr.toNat : Int) % 16 := by omega
  rw [key]

/-- The alignment check of an acquire access passes where it lies in an aligned 16 bytes: data
alignment is not enforced (`NoAlignCheck`), and with FEAT_LSE2 the 16 bytes are what is checked. -/
theorem checkAlign_acq_in16 (σ : St) (h : Inv σ) (addr : BitVec 64) (a : AccessDescriptor)
    (ha : AcqAcc a) (al : Bool) (k : Nat)
    (hin : (AllInAlignedQuantity 64 ⟨64, addr⟩ (k : Int) 16).run σ = .ok (true, σ)) :
    (AArch64_CheckAlignmentFault ⟨64, addr⟩ a al (k : Int)).run σ = .ok (false, σ) := by
  have hae := h.noAlignCheck σ rfl
  have e : (AccessType.AccessType_GPR == AccessType.AccessType_GCS) = false := rfl
  obtain ⟨v, hv, hw⟩ := sctlr_run σ h
  obtain ⟨r, hs⟩ : ∃ r, (Bits.slice v 6 1 : M Bits) = pure r := by
    obtain ⟨vw, vv⟩ := v
    simp only at hw
    exact ⟨_, by simp only [Bits.slice]; rw [ite_eq_left (by omega)]⟩
  simp only [AArch64_CheckAlignmentFault, bind_run, pure_run, Outcome.ok_bind', hae, ha.acctype, hv,
    hs, ha.rcw, ha.ls64, ha.exclusive, ha.atomicop, ha.lscp, ha.ispair, ite_run, e,
    IsFeatureImplemented, getThe_run, Bool.or_false, Bool.not_false,
    Bool.false_eq_true, ite_false, hin, Bool.not_true, Bool.and_true]
  repeat' (first | rfl | split)

theorem _root_.KrakenASL.Proofs.Ldaprb.AcqAcc.ld {a : AccessDescriptor} (ha : AcqAcc a) : LdAcc a := ⟨ha.acctype, ha.el⟩

/-- An acquire read of `k` mapped bytes inside an aligned 16 bytes returns them. -/
theorem mem_read_acq' (σ : St) (h : Inv σ) (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8)
    (addr : BitVec 64) (a : AccessDescriptor) (ha : AcqAcc a) (hin : addr.toNat % 16 + k ≤ 16)
    (bs : List UInt8) (hl : σ.mem.loadBytes addr k = some bs) (hlow : MemLow σ.mem) :
    (Spec.Mem ((8 * k : Nat) : Int) ⟨64, addr⟩ a).run σ =
      .ok (⟨8 * k, BitVec.ofNat (8 * k) (Nat.ofBytes bs)⟩, σ) :=
  mem_read_of σ h k hk addr a ha.ld ha.ispair
    (fun al => checkAlign_acq_in16 σ h addr a ha al k (allInQ_of σ addr k (by omega) hin)) bs hl hlow

/-- ... and faults where one of them is unmapped. -/
theorem mem_read_bad_acq' (σ : St) (h : Inv σ) (k : Nat) (hk : k = 1 ∨ k = 2 ∨ k = 4 ∨ k = 8)
    (addr : BitVec 64) (a : AccessDescriptor) (ha : AcqAcc a) (hin : addr.toNat % 16 + k ≤ 16)
    (hm : Asl.Mem.mapped σ.mem addr k = false) :
    ((Spec.Mem ((8 * k : Nat) : Int) ⟨64, addr⟩ a).run σ).Bad :=
  mem_read_bad_of σ h k hk addr a ha.ld ha.ispair
    (fun al => checkAlign_acq_in16 σ h addr a ha al k (allInQ_of σ addr k (by omega) hin)) hm

/-- An address that is a multiple of 4 or 8 lies, with its 4 or 8 bytes, inside an aligned 16. -/
theorem in16_of_aligned (w : RegWidth) (addr : BitVec 64)
    (h : addr.toNat % (w : MemWidth).bytes = 0) : addr.toNat % 16 + (w : MemWidth).bytes ≤ 16 := by
  cases w <;> simp only [MemWidth.bytes] at h ⊢ <;> omega

/-! ## The spec's side -/

/-- `LDAPR`'s run after its decode, on a processor with FEAT_LRCPC: the descriptor, then the base
register `n` (checking SP's alignment when it is SP), then a load of `w`'s size into `Rt`. -/
def aprRun (w : RegWidth) (n t : Nat) (σ : St) : Outcome (Exn × St) (Unit × St) :=
  ((CreateAccDescLDAcqPC ((n : Int) != 31) true (t : Int)).run σ).bind fun q =>
    (if (n : Int) = 31 then
        CheckSPAlignment >>= fun _ => SP 64 >>= ldTail (w.bits : Int) (w.bits : Int) «ZeroExtend-1» t q.1
      else X 64 (n : Int) >>= ldTail (w.bits : Int) (w.bits : Int) «ZeroExtend-1» t q.1).run q.2

theorem ldapr_eq (σ : St) (hf : σ.oracle_IsFeatureImplemented .FEAT_LRCPC = true) (w : RegWidth)
    (rn rt : BitVec 5) :
    (Cls.run .instr_ldapr_iclass_no_offset ⟨32, ldaprWord (w : MemWidth).sizeField rn rt⟩).run σ =
      aprRun w rn.toNat rt.toNat σ := by
  obtain ⟨f1, f2, f3⟩ := fld (w : MemWidth).sizeField rn rt
  simp only [Cls.run]
  unfold instr_ldapr_iclass_no_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, pure_bind, hu]
  simp only [bind_run, IsFeatureImplemented, getThe_run, pure_run, Outcome.ok_bind', hf,
    Bool.not_true, Bool.false_eq_true, ite_false]
  have hz : ∀ n : Nat, (Asl.Int.slice 0 0 (n : Int) : M Bits).run σ = .ok (⟨n, 0⟩, σ) := by
    intro n
    simp only [Asl.Int.slice]; rw [ite_eq_left (by omega)]
    show Outcome.ok _ = _; congr 3 <;> simp
  have hz32 : (Asl.Int.slice 0 0 32 : M Bits).run σ = .ok (⟨32, 0⟩, σ) := hz 32
  have hz64 : (Asl.Int.slice 0 0 64 : M Bits).run σ = .ok (⟨64, 0⟩, σ) := hz 64
  cases w <;>
  · simp only [MemWidth.sizeField, show ((⟨2, 2⟩ : Bits).UInt) = 2 from rfl,
      show ((⟨2, 3⟩ : Bits).UInt) = 3 from rfl, show (shl 8 2 : M Int) = pure 32 by rfl,
      show (shl 8 3 : M Int) = pure 64 by rfl, bind_pure_unit, pure_run, Outcome.ok_bind',
      show (Bits.eq ⟨2, 2⟩ (Bits.lit 2 3)) = false from rfl,
      show (Bits.eq ⟨2, 3⟩ (Bits.lit 2 3)) = true from rfl, Bool.false_eq_true, ite_false,
      ite_true, hz32, hz64]
    unfold aprRun
    congr 1; funext q
    simp only [hbeq, decide_eq_true_eq]
    split <;> rfl

/-- On a processor without FEAT_LRCPC the run begins with `EndOfDecode(Decode_UNDEF)`. -/
theorem ldapr_noFeat (σ : St) (hf : σ.oracle_IsFeatureImplemented .FEAT_LRCPC = false)
    (w : RegWidth) (rn rt : BitVec 5) :
    ∃ k, (Cls.run .instr_ldapr_iclass_no_offset ⟨32, ldaprWord (w : MemWidth).sizeField rn rt⟩).run σ =
      ((EndOfDecode .Decode_UNDEF).run σ).bind k := by
  obtain ⟨f1, f2, f3⟩ := fld (w : MemWidth).sizeField rn rt
  simp only [Cls.run]
  unfold instr_ldapr_iclass_no_offset
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, f3, pure_bind, hu]
  simp only [bind_run, IsFeatureImplemented, getThe_run, pure_run, Outcome.ok_bind', hf,
    Bool.not_false, ite_true]
  exact ⟨_, rfl⟩

/-- With FEAT_LRCPC, a load of the bytes `bs` at the base, if they lie inside an aligned 16. -/
theorem apr_all (σ : St) (h : Inv σ) (w : RegWidth) (base : RegOrSp .W64) (hsp : σ._SP_EL0.w = 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0 ∨ ¬ StackAlignChecked σ)
    (dst : RegOrZr w) (bs : List UInt8)
    (hl : σ.mem.loadBytes (baseVal σ (regField base).toNat) (w : MemWidth).bytes = some bs)
    (hin : (baseVal σ (regField base).toNat).toNat % 16 + (w : MemWidth).bytes ≤ 16)
    (hlow : MemLow σ.mem) :
    (aprRun w (regField base).toNat (zrField dst).toNat σ).All
      (fun p => p.2 = MovWide.wr σ (zrField dst).toNat
        ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64)) (fun _ => False) := by
  unfold aprRun
  rw [Outcome.All_bind]
  refine createAcq_all σ h _ _ _ _ (fun a ha => ?_)
  dsimp only
  rw [base_run' σ h base hsp hR hal]
  unfold ldTail
  have hk : (w : MemWidth).bytes = 1 ∨ (w : MemWidth).bytes = 2 ∨ (w : MemWidth).bytes = 4 ∨
      (w : MemWidth).bytes = 8 := by cases w <;> simp [MemWidth.bytes]
  have hb : (w.bits : Int) = ((8 * (w : MemWidth).bytes : Nat) : Int) := by cases w <;> rfl
  have hm := mem_read_acq' σ h _ hk _ a ha hin bs hl hlow
  rw [← hb] at hm
  have hz : («ZeroExtend-1» (w.bits : Int) (w.bits : Int)
      ⟨8 * (w : MemWidth).bytes, BitVec.ofNat (8 * (w : MemWidth).bytes) (Nat.ofBytes bs)⟩ : M Bits).run σ =
      .ok (⟨w.bits, BitVec.ofNat w.bits (Nat.ofBytes bs)⟩, σ) := by
    cases w <;> exact (ZE_ext σ _ _ (Nat.le_refl _) _).trans (by simp)
  have hx := MovWide.Xw_zr_run σ dst (BitVec.ofNat w.bits (Nat.ofBytes bs))
  rw [bind_run, hm, Outcome.ok_bind', bind_run, hz, Outcome.ok_bind', hx]
  exact rfl

theorem apr_sp_bad (σ : St) (h : Inv σ) (w : RegWidth) (t : Nat) (sp : BitVec 64)
    (hsp : σ._SP_EL0 = ⟨64, sp⟩) (hc : StackAlignChecked σ) (ha : sp.toNat % 16 ≠ 0) :
    (aprRun w 31 t σ).Bad := by
  unfold aprRun
  apply Outcome.Bad_bind_right
  apply createAcq_ex _ h
  intro a _
  exact base_sp_bad σ h sp hsp hc ha _

theorem apr_bad (σ : St) (h : Inv σ) (w : RegWidth) (base : RegOrSp .W64) (hsp : σ._SP_EL0.w = 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0) (t : Nat)
    (hin : (baseVal σ (regField base).toNat).toNat % 16 + (w : MemWidth).bytes ≤ 16)
    (hm : Asl.Mem.mapped σ.mem (baseVal σ (regField base).toNat) (w : MemWidth).bytes = false) :
    (aprRun w (regField base).toNat t σ).Bad := by
  unfold aprRun
  apply Outcome.Bad_bind_right
  apply createAcq_ex _ h
  intro a ha
  dsimp only
  rw [base_run' σ h base hsp hR (fun h => .inl (hal h))]
  unfold ldTail
  have hk : (w : MemWidth).bytes = 1 ∨ (w : MemWidth).bytes = 2 ∨ (w : MemWidth).bytes = 4 ∨
      (w : MemWidth).bytes = 8 := by cases w <;> simp [MemWidth.bytes]
  have hb : (w.bits : Int) = ((8 * (w : MemWidth).bytes : Nat) : Int) := by cases w <;> rfl
  rw [bind_run, hb]
  exact Outcome.Bad_bind_left _ _ (mem_read_bad_acq' σ h _ hk _ a ha hin hm)

/-! ## Kraken's side -/

theorem mod_bytesv (mw : MemWidth) (a : BitVec 64) :
    (a % mw.bytesv != 0#64) = !(a.toNat % mw.bytes == 0) := by
  have key : ∀ n : Nat, n < 2 ^ 64 → (a % BitVec.ofNat 64 n != 0#64) = !(a.toNat % n == 0) := by
    intro n hn
    rw [Bool.eq_iff_iff]
    simp [bne_iff_ne, ne_eq, BitVec.toNat_eq, BitVec.toNat_umod, Nat.mod_eq_of_lt hn]
  cases mw <;> exact key _ (by decide)

/-- Kraken's alignment check of a base-register-only access (`LDAPR`'s): SP's alignment when the
base is SP, then the address a multiple of the access size. -/
theorem checkAlignment_all [Kraken.Labels] (base : RegOrSp .W64) (s : MachineData)
    (p : Std.Rco Int64) (mw : MemWidth) (ok : Unit → Effects) (post : MachineState → Prop) :
    (UnscaledAddrExpr.checkAlignment ⟨base, .int64 0⟩ s p mw ok).All post ↔
      StackFine s base ∧ (kaddr s base (.int64 0) p).toNat % mw.bytes = 0 ∧ (ok ()).All post := by
  unfold UnscaledAddrExpr.checkAlignment
  have hk : UnscaledAddrExpr.eval ⟨base, .int64 0⟩ s p = kaddr s base (.int64 0) p := rfl
  rw [← hk]
  generalize UnscaledAddrExpr.eval ⟨base, .int64 0⟩ s p = A
  have hA : (A % mw.bytesv != 0#64) = !(A.toNat % mw.bytes == 0) := mod_bytesv mw A
  obtain ⟨b, _⟩ := base
  cases b with
  | SP =>
    simp only [UnscaledAddrExpr.checkSPAlignment, StackFine, RegOrSp.base]
    rw [show (RegOrSp.SP : RegOrSp .W64) = RegOrSp.low .SP .W64 from rfl, getSP, sp_bne]
    by_cases ha : s.regs.SP.toBitVec.toNat % 16 = 0
    · simp only [ha, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, true_implies,
        true_and, hA]
      by_cases hal : A.toNat % mw.bytes = 0 <;> simp [hal, Kraken.Effects.All]
    · simp only [UInt64.toNat_toBitVec] at ha
      simp [ha, Kraken.Effects.All]
  | reg x =>
    simp only [UnscaledAddrExpr.checkSPAlignment, StackFine, RegOrSp.base, reduceCtorEq,
      false_implies, true_and, hA]
    by_cases hal : A.toNat % mw.bytes = 0 <;> simp [hal, Kraken.Effects.All]

theorem kraken_ldapr [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨w, .LDAPR dst base⟩ s p).All post ↔
      StackFine s base ∧ (kaddr s base (.int64 0) p).toNat % (w : MemWidth).bytes = 0 ∧
      ∃ bs, Mem.loadBytes s.dmem (kaddr s base (.int64 0) p) (w : MemWidth).bytes = some bs ∧
        post ⟨{ s with
          regs := s.regs.setRegOrZr dst (BitVec.ofNat w.bits (Nat.ofBytes bs)) }, p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all,
    UnscaledAddrExpr.ofBase]
  rw [checkAlignment_all, kraken_uload]
  simp only [MachineData.setRegOrZr, Kraken.Effects.All]
  constructor
  · rintro ⟨h1, h2, -, h3⟩; exact ⟨h1, h2, h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨h1, h2, h1, h3⟩

/-- The address of a base-register-only access is the base register's value. -/
theorem kaddr0 [Kraken.Labels] (s : MachineData) (base : RegOrSp .W64) (p : Std.Rco Int64) :
    kaddr s base (.int64 0) p = s.regs.getRegOrSp base := by
  simp [kaddr, BitVec.signed, BitVec.ofInt_toInt, ConstExpr.interp!]

/-- Where the stack check passes and `AlignOK` holds, `LDAPR`'s address is aligned: through SP,
16-byte alignment implies it. -/
theorem aligned_of [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64)
    (p : Std.Rco Int64) (s : MachineData) (hst : StackFine s base)
    (ha : AlignOK ⟨w, .LDAPR dst base⟩ s) :
    (kaddr s base (.int64 0) p).toNat % (w : MemWidth).bytes = 0 := by
  rw [kaddr0]
  obtain ⟨r, _⟩ := base
  cases r with
  | SP =>
    have h16 := hst rfl
    rw [getSP]
    cases w <;> simp only [MemWidth.bytes] <;> omega
  | reg x => exact ha _ _ rfl

/-! ## Agreement -/

theorem enc_eq [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .LDAPR dst base⟩ (·.interp! p)) :
    e = ⟨.instr_ldapr_iclass_no_offset,
      ldaprWord (w : MemWidth).sizeField (regField base) (zrField dst)⟩ := by
  simpa only [encode, encodeRegN, encodePrfm, encodePair, encodeBarrier, encodeAcqRel,
    List.mem_singleton] using he

/-- Soundness on a processor with FEAT_LRCPC (`FeaturesOK`), and completeness on any processor
where the address is aligned (`AlignOK`, `CompletePre`): Kraken completes only on an aligned
address, which lies inside an aligned 16 bytes, where the spec's alignment check passes. -/
theorem ldapr_matches [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨w, .LDAPR dst base⟩ (·.interp! p)) :
    SoundFor ⟨w, .LDAPR dst base⟩ e p ∧ CompleteForAnyPC ⟨w, .LDAPR dst base⟩ e p := by
  obtain rfl := enc_eq dst base p e he
  have hmatch := matches_apr w (regField base) (zrField dst)
  have setup : ∀ s σ, Setting s p σ →
      Inv { σ with krakenBranched := false } ∧ Rel ⟨s, p.lower⟩ { σ with krakenBranched := false } ∧
      ({ σ with krakenBranched := false } : St)._SP_EL0.w = 64 ∧
      (∀ r : XReg, (({ σ with krakenBranched := false } : St)._R r.num).w = 64) ∧
      baseVal { σ with krakenBranched := false } (regField base).toNat = kaddr s base (.int64 0) p := by
    intro s σ hs
    have hrel0 := Branch.rel_kb s _ σ hs.rel
    exact ⟨hs.inv.of_fixed rfl, hrel0, by rw [hrel0.sp]; rfl, fun r => by rw [hrel0.gpr r]; rfl,
      addr0 s _ _ hrel0 base p⟩
  have hfin : ∀ (σ : St) (v : BitVec 64),
      { MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat v with
        «_PC» := (MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat v)._PC.add
          (Bits.lit 64 4) } = MovWide.movPost σ (zrField dst).toNat v := by
    intro σ v
    unfold MovWide.movPost MovWide.wr
    split <;> rfl
  have hkb : ∀ (σ : St) (v : BitVec 64),
      (MovWide.wr { σ with krakenBranched := false } (zrField dst).toNat v).krakenBranched = false := by
    intro σ v
    unfold MovWide.wr
    split <;> rfl
  have hrun : ∀ s σ (bs : List UInt8), Setting s p σ →
      σ.oracle_IsFeatureImplemented .FEAT_LRCPC = true → StackFine s base →
      (kaddr s base (.int64 0) p).toNat % 16 + (w : MemWidth).bytes ≤ 16 →
      Mem.loadBytes s.dmem (kaddr s base (.int64 0) p) (w : MemWidth).bytes = some bs →
      (Arm.run ⟨.instr_ldapr_iclass_no_offset,
          ldaprWord (w : MemWidth).sizeField (regField base) (zrField dst)⟩ σ).All
        (fun q => q.2 = MovWide.movPost σ (zrField dst).toNat
          ((BitVec.ofNat w.bits (Nat.ofBytes bs)).setWidth 64)) (fun _ => False) := by
    intro s σ bs hs hf hst hin hbs
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs
    have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
        (baseVal { σ with krakenBranched := false } (regField base).toNat) (w : MemWidth).bytes =
          some bs := by
      rw [hadd, hrel0.mem]; exact hbs
    have h1 := apr_all _ hi0 w base hsp0 hR0 (fun h => .inl (hal_of s _ _ hrel0 base hst h)) dst bs
      hl (by rw [hadd]; exact hin) hrel0.memLowσ
    rw [← ldapr_eq { σ with krakenBranched := false } hf] at h1
    exact arm_all ⟨.instr_ldapr_iclass_no_offset, _⟩ σ _ _ hmatch (hkb σ _) (hfin σ _) h1
  refine ⟨fun s σ post hs hF hk => ?_, fun s σ post hs harm => ?_⟩
  · have hf : σ.oracle_IsFeatureImplemented .FEAT_LRCPC = true := hF _ (by simp [Cls.requires])
    rw [kraken_ldapr] at hk
    obtain ⟨hst, hal, bs, hbs, hpost⟩ := hk
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h)
      (hrun s σ bs hs hf hst (in16_of_aligned w _ hal) hbs)
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    obtain ⟨hi, hff, hfr⟩ := MovWide.inv_post σ _ _ hs.inv
    exact ⟨hi, hff, hfr, _, MovWide.rel_post s p.lower p.upper σ hs.rel dst _
      (by rw [hs.len]; simp), hpost.2⟩
  · rw [kraken_ldapr]
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs.toSetting
    cases hf : σ.oracle_IsFeatureImplemented .FEAT_LRCPC
    · exfalso
      obtain ⟨k, hk⟩ := ldapr_noFeat { σ with krakenBranched := false } hf w (regField base)
        (zrField dst)
      apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
      rw [hk]
      exact Outcome.Bad_bind_left _ _ (endOfDecode_bad _)
    have hst : StackFine s base := by
      refine stackFine_of s σ base (fun hb => hs.pre.1 (by
          simp [Instr.spBase, Instr.spBase.isSP, hb])) (fun hc hb ha => ?_)
      obtain ⟨r, _⟩ := base
      cases hb
      apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
      rw [ldapr_eq { σ with krakenBranched := false } hf]
      exact apr_sp_bad _ hi0 w _ _ (by rw [hrel0.sp]; rfl)
        (StackAlignChecked.krakenBranched false hc) ha
    have hal := aligned_of dst base p s hst hs.pre.2
    have hin := in16_of_aligned w _ hal
    obtain ⟨bs, hbs⟩ : ∃ bs, Mem.loadBytes s.dmem (kaddr s base (.int64 0) p) (w : MemWidth).bytes =
        some bs := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (baseVal { σ with krakenBranched := false } (regField base).toNat) (w : MemWidth).bytes
      · exfalso
        apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
        rw [ldapr_eq { σ with krakenBranched := false } hf]
        exact apr_bad _ hi0 w base hsp0 hR0 (hal_of s _ _ hrel0 base hst) _
          (by rw [hadd]; exact hin) hmap
      · obtain ⟨bs, hb⟩ := loadBytes_of_mapped hmap
        rw [hadd, hrel0.mem] at hb
        exact ⟨bs, hb⟩
    refine ⟨hst, hal, bs, hbs, ?_⟩
    obtain ⟨q, hq, hq'⟩ :=
      Outcome.exists_of_All_All _ (hrun s σ bs hs.toSetting hf hst hin hbs) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (MovWide.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp))

/-! ## Where `CompletePre` fails (for `completePre_needed`) -/

/-- With FEAT_LRCPC, the spec completes from mapped bytes inside an aligned 16 bytes, aligned or
not, with or without FEAT_LSE2, where the stack check passes or is not made. -/
theorem ldapr_completes [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64)
    (p : Std.Rco Int64) (s : MachineData) (σ : St) (hs : Setting s p σ)
    (hf : σ.oracle_IsFeatureImplemented .FEAT_LRCPC = true)
    (hstk : StackFine s base ∨ ¬ StackAlignChecked σ)
    (hin : (kaddr s base (.int64 0) p).toNat % 16 + (w : MemWidth).bytes ≤ 16)
    (hmap : Asl.Mem.mapped s.dmem (kaddr s base (.int64 0) p) (w : MemWidth).bytes = true) :
    (Arm.run ⟨.instr_ldapr_iclass_no_offset,
        ldaprWord (w : MemWidth).sizeField (regField base) (zrField dst)⟩ σ).All (fun _ => True)
      (fun _ => False) := by
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  obtain ⟨bs, hbs⟩ := loadBytes_of_mapped hmap
  have hadd := addr0 s _ _ hrel0 base p
  have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
      (baseVal { σ with krakenBranched := false } (regField base).toNat) (w : MemWidth).bytes =
        some bs := by
    rw [hadd, hrel0.mem]; exact hbs
  have hal : (regField base).toNat = 31 →
      (baseVal { σ with krakenBranched := false } 31).toNat % 16 = 0 ∨
        ¬ StackAlignChecked { σ with krakenBranched := false } := by
    intro h
    rcases hstk with hst | hn
    · exact .inl (hal_of s _ _ hrel0 base hst h)
    · exact .inr (not_checked_kb hn)
  have h1 := apr_all _ hi0 w base (by rw [hrel0.sp]; rfl) (fun r => by rw [hrel0.gpr r]; rfl) hal
    dst bs hl (by rw [hadd]; exact hin) hrel0.memLowσ
  rw [← ldapr_eq { σ with krakenBranched := false } hf] at h1
  exact Outcome.All_mono _ (fun _ _ => trivial) (fun _ h => h)
    (arm_all ⟨.instr_ldapr_iclass_no_offset, _⟩ σ _ _ (matches_apr _ _ _)
      (by unfold MovWide.wr; split <;> rfl) rfl h1)

/-- Kraken faults on a misaligned SP. -/
theorem kraken_sp_bad [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64)
    (p : Std.Rco Int64) (hb : base.base = .SP) (s : MachineData)
    (ha : s.regs.SP.toBitVec.toNat % 16 ≠ 0) :
    ¬ (KrakenASL.Kraken.run ⟨w, .LDAPR dst base⟩ s p).All (fun _ => True) := by
  rw [kraken_ldapr]
  exact fun ⟨hst, _⟩ => ha (hst hb)

/-- ... and on an address that is not a multiple of the access size. -/
theorem kraken_unaligned_bad [Kraken.Labels] {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64)
    (p : Std.Rco Int64) (s : MachineData)
    (ha : (kaddr s base (.int64 0) p).toNat % (w : MemWidth).bytes ≠ 0) :
    ¬ (KrakenASL.Kraken.run ⟨w, .LDAPR dst base⟩ s p).All (fun _ => True) := by
  rw [kraken_ldapr]
  exact fun ⟨_, h, _⟩ => ha h

/-! ## For the headline -/

theorem ldapr_encode_iff {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64)
    (val : ConstExpr → Int64) :
    encode ⟨w, .LDAPR dst base⟩ val ≠ [] ↔
      (Instr.inScope ⟨w, .LDAPR dst base⟩ && Instr.isEncodable ⟨w, .LDAPR dst base⟩ val)
        = true := by
  simp [encode, encodeRegN, encodePrfm, encodePair, encodeBarrier, encodeAcqRel, Instr.inScope,
    Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair, Instr.inScopeBarrier,
    Instr.inScopeAcqRel, Instr.isEncodable, Instr.isEncodableRegN, Instr.isEncodablePrfm,
    Instr.isEncodablePair, Instr.isEncodableBarrier, Instr.isEncodableAcqRel]

theorem ldapr_matchesASL {w : RegWidth} (dst : RegOrZr w) (base : RegOrSp .W64) :
    MatchesASL ⟨w, .LDAPR dst base⟩ :=
  ⟨fun _ p e he => (ldapr_matches dst base p e he).1,
    fun _ _ p e he => (ldapr_matches dst base p e he).2.complete⟩

end KrakenASL.Proofs.Ldapr
