module

public import KrakenASL.Proofs.LdUr
public import KrakenASL.Proofs.LdrStrIdx
public import KrakenASL.Proofs.NoRetired
import all Kraken.Mem

/-! # `LDAPRB`: load-acquire RCpc register byte

The first class in scope whose decode needs a processor feature (FEAT_LRCPC, `Cls.requires`), and
the first acquire access. On a processor without the feature the decode raises an Undefined
Instruction exception (`ldaprb_noFeat`, `endOfDecode_bad`); with it, the class makes an acquire
access descriptor (`acqpc` set), reads the base register (checking SP's alignment when it is SP)
and loads one byte, zero-extended to 32 bits. The acquire changes nothing for one byte: the only
part of `Mem` that reads `acqpc` is the alignment check, which for an acquire access with
FEAT_LSE2 asks that the access lie in an aligned 16 bytes, as one byte always does
(`checkAlign_acq`). Kraken's `LDAPRB` is its `LDARB`, a byte load through the base, so the proof
follows `LdUr`'s for `LDURB` with offset 0, with the descriptor's lemmas restated for the acquire
descriptor (`AcqAcc`). -/

@[expose] public section

open Kraken.AArch64

namespace KrakenASL.Proofs.Ldaprb

open KrakenASL KrakenASL.Spec KrakenASL.Asl KrakenASL.Proofs KrakenASL.Proofs.LdrStr
  KrakenASL.Proofs.LdUr

theorem fld (rn rt : BitVec 5) :
    ((ldaprbWord rn rt : BitVec 32) >>> 5).setWidth 5 = rn ∧
    ((ldaprbWord rn rt : BitVec 32) >>> 0).setWidth 5 = rt := by
  refine ⟨?_, ?_⟩ <;> ext i hi <;>
    simp only [ldaprbWord, BitVec.getElem_setWidth, BitVec.getLsbD_ushiftRight,
      BitVec.getLsbD_append] <;>
    rcases i with _|_|_|_|_|i <;> first | omega | simp

theorem matches_aprb (rn rt : BitVec 5) :
    (Cls.encodings .instr_ldaprb).any (·.matches (ldaprbWord rn rt)) = true := by
  simp only [Cls.encodings, List.any_cons, List.any_nil, Encoding.matches, List.all_nil,
    Bool.and_true, ldaprb_fixed]
  decide

/-! ## The acquire access descriptor -/

/-- What the memory access path reads of `LDAPRB`'s descriptor: `GprAcc` but `acqpc`, which is
set. -/
structure AcqAcc (a : AccessDescriptor) : Prop where
  acctype : a.acctype = .AccessType_GPR
  el : a.el = Bits.lit 2 0
  exclusive : a.exclusive = false
  atomicop : a.atomicop = false
  rcw : a.rcw = false
  ls64 : a.ls64 = false
  lscp : a.lscp = false
  ispair : a.ispair = false

theorem createAcq_all (σ : St) (h : Inv σ) (tc : Bool) (rt : Int)
    (P : AccessDescriptor × St → Prop) (Q : Exn × St → Prop)
    (hP : ∀ a, AcqAcc a → P (a, σ)) :
    ((CreateAccDescLDAcqPC tc true rt).run σ).All P Q := by
  obtain ⟨ss, hss⟩ := secState_run σ h
  have hel := h.el0
  simp only [CreateAccDescLDAcqPC, «CreateAccDescLDAcqPC-1», NewAccDesc, GenMPAMCurEL, GenMPAMAtEL,
    «NewAccDesc-1», bind_run, getThe_run, pure_run, hel, hss, Asl.arbEnum, Asl.arbBits,
    arbInteger_run, arbBitVec_run, Outcome.ok_bind', Outcome.All_bind, Outcome.All_chooseBits,
    Outcome.All_chooseInt, Outcome.All_ok, ite_true, Int.reduceLE]
  intros
  exact hP _ ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem createAcq_ex (σ : St) (h : Inv σ) (tc : Bool) (rt : Int)
    (P : AccessDescriptor × St → Prop) (hP : ∀ a, AcqAcc a → P (a, σ)) :
    ((CreateAccDescLDAcqPC tc true rt).run σ).Ex P :=
  Outcome.Ex_of_All _ (createAcq_all σ h tc rt P (fun _ => False) hP)

/-- One byte lies in an aligned 16 bytes. -/
theorem allInQ_one (σ : St) (addr : BitVec 64) :
    (AllInAlignedQuantity 64 ⟨64, addr⟩ ((1 : Nat) : Int) 16).run σ = .ok (true, σ) := by
  simp [AllInAlignedQuantity, AlignDownSize, «AlignDownSize-1», Asl.assert, Asl.checkInt, Asl.mod,
    Asl.Int.slice, Bits.UInt, Bits.addInt, Asl.Bits.eq]

/-- The alignment check of a one-byte acquire access passes: data alignment is not enforced
(`NoAlignCheck`), and with FEAT_LSE2 the byte is in an aligned 16 bytes. -/
theorem checkAlign_acq (σ : St) (h : Inv σ) (addr : BitVec 64) (a : AccessDescriptor)
    (ha : AcqAcc a) (al : Bool) :
    (AArch64_CheckAlignmentFault ⟨64, addr⟩ a al ((1 : Nat) : Int)).run σ = .ok (false, σ) := by
  have hae := h.noAlignCheck σ rfl
  have e : (AccessType.AccessType_GPR == AccessType.AccessType_GCS) = false := rfl
  obtain ⟨v, hv, hw⟩ := sctlr_run σ h
  obtain ⟨r, hs⟩ : ∃ r, (Bits.slice v 6 1 : M Bits) = pure r := by
    obtain ⟨vw, vv⟩ := v
    simp only at hw
    exact ⟨_, by simp only [Bits.slice]; rw [ite_eq_left (by omega)]⟩
  simp only [AArch64_CheckAlignmentFault, bind_run, pure_run, Outcome.ok_bind', hae, ha.acctype, hv, hs,
    ha.rcw, ha.ls64, ha.exclusive, ha.atomicop, ha.lscp, ha.ispair, ite_run, e,
    IsFeatureImplemented, getThe_run, Bool.or_false, Bool.not_false,
    Bool.false_eq_true, ite_false, allInQ_one, Bool.not_true, Bool.and_true]
  repeat' (first | rfl | split)

theorem mem_read_acq (σ : St) (h : Inv σ) (addr : BitVec 64) (a : AccessDescriptor) (ha : AcqAcc a)
    (bs : List UInt8) (hl : σ.mem.loadBytes addr 1 = some bs) (hlow : MemLow σ.mem) :
    (Spec.Mem 8 ⟨64, addr⟩ a).run σ = .ok (⟨8, BitVec.ofNat 8 (Nat.ofBytes bs)⟩, σ) := by
  show (Spec.Mem ((8 * 1 : Nat) : Int) ⟨64, addr⟩ a).run σ =
    .ok (⟨8 * 1, BitVec.ofNat (8 * 1) (Nat.ofBytes bs)⟩, σ)
  obtain ⟨g, hg⟩ := sca_run σ h addr 1
  have e1 : (AccessType.AccessType_GPR == AccessType.AccessType_ASIMD) = false := rfl
  have e2 : (AccessType.AccessType_GPR == AccessType.AccessType_SVE) = false := rfl
  have hz : (Asl.Int.slice 0 0 ((8 * 1 : Nat) : Int) : M Bits).run σ = .ok (⟨8 * 1, 0⟩, σ) := by
    simp only [Asl.Int.slice]; rw [ite_eq_left (by omega)]
    show Outcome.ok _ = _; congr 3 <;> simp
  simp only [Spec.Mem, bind_run, div8_run, Outcome.ok_bind', ha.ispair, Bool.false_and,
    Bool.false_eq_true, ite_false, isAligned_run σ addr 1 Nat.one_pos, checkAlign_acq σ h addr a ha,
    ha.acctype, pure_run, e1, e2, Bool.and_false, IsFeatureImplemented, getThe_run, ite_run, hg, hz]
  have hla : Low addr := low_of_mapped0 hlow (mapped_of_loadBytes hl) Nat.one_pos
  have hA : (addr.toNat % 1 == 0) = true := by simp [Nat.mod_one]
  have hms := fun al => memSingle_run σ _ 1 rfl addr a al bs hl h ha.el hla
    (singleCheck_aligned σ h addr 1 (.inl rfl) (Nat.mod_one _) a)
  simp only [hA, ite_true, hms, Outcome.ok_bind', bigEndian_run σ h, Bool.false_eq_true, ite_false,
    ite_self]

theorem diverges_memCheck_acq (addr : Bits) (n : Int) (a : AccessDescriptor)
    (ha : a.acctype = .AccessType_GPR) (s : St)
    (hm : Asl.Mem.mapped s.mem (addr.v.setWidth 64) n.toNat = false) :
    ((KrakenMemCheck addr n a).run s).NoOk := by
  rw [KrakenMemCheck, bind_run]
  have hmm : (krakenMemMapped addr n).run s = .ok (false, s) := by
    simp only [krakenMemMapped, Asl.memMapped, bind_run, get_run, pure_run, Outcome.ok_bind', hm]
  rw [hmm, Outcome.ok_bind']
  dsimp only
  rw [ite_eq_left (show (!false) = true from rfl)]
  refine (diverges_bind_returns _ _ (noFault_returns a addr) ?_).run s
  rintro f ⟨h1, h2⟩
  exact diverges_abort_translation { f with statuscode := .Fault_Translation, level := 3 } rfl h2
    (by show f.accessdesc.acctype ≠ _; rw [h1, ha]; decide)

theorem memSingle_bad_acq (σ : St) (addr : BitVec 64) (a : AccessDescriptor) (ha : AcqAcc a)
    (al : Bool) (hm : Asl.Mem.mapped σ.mem addr 1 = false) (h : Inv σ) :
    ((AArch64_MemSingle ((8 * 1 : Nat) : Int) ⟨64, addr⟩ a al).run σ).Bad := by
  simp only [AArch64_MemSingle, bind_run, div8_run, Outcome.ok_bind']
  refine singleCheck_bad σ h addr 1 a _ ?_
  by_cases hla : Low addr
  · simp only [tagCheck_run σ h a ha.el, addrCheck_run σ addr hla, Outcome.ok_bind']
    refine Outcome.Bad_bind_left _ _ (Outcome.Bad_of_NoOk _
      (diverges_memCheck_acq _ _ a ha.acctype σ ?_) ((nr_KrakenMemCheck _ _ _).run _))
    simpa using hm
  · simp only [tagCheck_run σ h a ha.el, Outcome.ok_bind']
    exact Outcome.Bad_bind_left _ _ (addrCheck_bad σ addr hla)

/-- A one-byte acquire read of an unmapped byte faults. -/
theorem mem_read_bad_acq (σ : St) (h : Inv σ) (addr : BitVec 64) (a : AccessDescriptor)
    (ha : AcqAcc a) (hm : Asl.Mem.mapped σ.mem addr 1 = false) :
    ((Spec.Mem 8 ⟨64, addr⟩ a).run σ).Bad := by
  show ((Spec.Mem ((8 * 1 : Nat) : Int) ⟨64, addr⟩ a).run σ).Bad
  obtain ⟨g, hg⟩ := sca_run σ h addr 1
  have e1 : (AccessType.AccessType_GPR == AccessType.AccessType_ASIMD) = false := rfl
  have e2 : (AccessType.AccessType_GPR == AccessType.AccessType_SVE) = false := rfl
  have hz : (Asl.Int.slice 0 0 ((8 * 1 : Nat) : Int) : M Bits).run σ = .ok (⟨8 * 1, 0⟩, σ) := by
    simp only [Asl.Int.slice]; rw [ite_eq_left (by omega)]
    show Outcome.ok _ = _; congr 3 <;> simp
  simp only [Spec.Mem, bind_run, div8_run, Outcome.ok_bind', ha.ispair, Bool.false_and,
    Bool.false_eq_true, ite_false, isAligned_run σ addr 1 Nat.one_pos, checkAlign_acq σ h addr a ha,
    ha.acctype, pure_run, e1, e2, Bool.and_false, IsFeatureImplemented, getThe_run, ite_run, hg, hz]
  have hsingle : ∀ al (f : Bits × St → Outcome (Exn × St) (Bits × St)),
      (((AArch64_MemSingle ((8 * 1 : Nat) : Int) ⟨64, addr⟩ a al).run σ).bind f).Bad :=
    fun al f => Outcome.Bad_bind_left _ _ (memSingle_bad_acq σ addr a ha al hm h)
  have hA : (addr.toNat % 1 == 0) = true := by simp [Nat.mod_one]
  cases hL : σ.oracle_IsFeatureImplemented Feature.FEAT_LSE2 <;> cases g <;>
    simp only [hA, ite_true, ite_false, Bool.false_eq_true] <;> exact hsingle _ _

/-! ## The spec's side -/

/-- `LDAPRB`'s run after its decode, on a processor with FEAT_LRCPC: the descriptor, then the base
register `n` (checking SP's alignment when it is SP), then a byte load into `Rt`. -/
def aprbRun (n t : Nat) (σ : St) : Outcome (Exn × St) (Unit × St) :=
  ((CreateAccDescLDAcqPC ((n : Int) != 31) true (t : Int)).run σ).bind fun q =>
    (if (n : Int) = 31 then CheckSPAlignment >>= fun _ => SP 64 >>= ldTail 8 32 «ZeroExtend-1» t q.1
      else X 64 (n : Int) >>= ldTail 8 32 «ZeroExtend-1» t q.1).run q.2

theorem ldaprb_eq (σ : St) (hf : σ.oracle_IsFeatureImplemented .FEAT_LRCPC = true)
    (rn rt : BitVec 5) :
    (Cls.run .instr_ldaprb ⟨32, ldaprbWord rn rt⟩).run σ = aprbRun rn.toNat rt.toNat σ := by
  obtain ⟨f1, f2⟩ := fld rn rt
  simp only [Cls.run]
  unfold instr_ldaprb
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, pure_bind, hu]
  simp only [bind_run, IsFeatureImplemented, getThe_run, pure_run, Outcome.ok_bind', hf,
    Bool.not_true, Bool.false_eq_true, ite_false]
  unfold aprbRun
  congr 1; funext q
  simp only [hbeq, decide_eq_true_eq]
  split <;> rfl

/-- On a processor without FEAT_LRCPC the run begins with `EndOfDecode(Decode_UNDEF)`. -/
theorem ldaprb_noFeat (σ : St) (hf : σ.oracle_IsFeatureImplemented .FEAT_LRCPC = false)
    (rn rt : BitVec 5) :
    ∃ k, (Cls.run .instr_ldaprb ⟨32, ldaprbWord rn rt⟩).run σ =
      ((EndOfDecode .Decode_UNDEF).run σ).bind k := by
  obtain ⟨f1, f2⟩ := fld rn rt
  simp only [Cls.run]
  unfold instr_ldaprb
  simp only [Int.reduceSub, Int.reduceAdd]
  rw [slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide),
    slice_word _ _ _ (by decide), slice_word _ _ _ (by decide), slice_word _ _ _ (by decide)]
  simp only [Int.reduceToNat, f1, f2, pure_bind, hu]
  simp only [bind_run, IsFeatureImplemented, getThe_run, pure_run, Outcome.ok_bind', hf,
    Bool.not_false, ite_true]
  exact ⟨_, rfl⟩

theorem diverges_undefined : Diverges Undefined := by
  have := diverges_takeException
  have h32 : Diverges AArch32_Undefined := diverges_fail _
  have h64 : Diverges AArch64_Undefined := by
    unfold AArch64_Undefined
    diverge
  unfold Undefined
  diverge

/-- `EndOfDecode(Decode_UNDEF)` faults, from any state: whatever the branch target check does, it
goes on to an Undefined Instruction exception. -/
theorem endOfDecode_bad (σ : St) : ((EndOfDecode .Decode_UNDEF).run σ).Bad := by
  have e1 : (DecodeType.Decode_UNDEF == DecodeType.Decode_NOP) = false := rfl
  have e2 : (DecodeType.Decode_UNDEF == DecodeType.Decode_UNDEF) = true := rfl
  have hd : Diverges (EndOfDecode .Decode_UNDEF) := by
    have := diverges_undefined
    unfold EndOfDecode
    simp only [e1, e2, Bool.false_eq_true, ite_false, ite_true]
    repeat (first
      | (apply diverges_bind_left; assumption)
      | with_reducible apply diverges_ite
      | (with_reducible apply diverges_bind_right; intro _)
      | split
      | dsimp only)
  have hn : NR (EndOfDecode .Decode_UNDEF) := by
    have := nr_Undefined
    have := nr_BranchTargetCheck
    have := nr_UsingAArch32
    unfold EndOfDecode
    simp only [e1, e2, Bool.false_eq_true, ite_false, ite_true]
    nr
  exact hd.bad hn σ

/-- The features of the witness of `features_needed` (`Proofs/Headline.lean`): AArch64 at EL0 and
EL1 only, without FEAT_LRCPC. -/
def noRcpcFeat : Feature → Bool := fun f => match f with
  | .FEAT_AA64 | .FEAT_AA64EL0 | .FEAT_AA64EL1 => true
  | .FEAT_LRCPC => false
  | _ => false

/-- On that processor, `EndOfDecode(Decode_UNDEF)` raises an Undefined Instruction exception. -/
theorem endOfDecode_undef' (σ : St) (hf : σ.oracle_IsFeatureImplemented = noRcpcFeat)
    (hel : σ.PSTATE.EL = ⟨2, 0⟩) (hn : σ.PSTATE.nRW = ⟨1, 0⟩) (hpc : σ._PC.w = 64) :
    ((EndOfDecode .Decode_UNDEF).run σ).All (fun _ => False) (fun x => IsUndefined x.1) := by
  have hv : σ.PSTATE.EL.v.toNat = 0 := by rw [hel]; rfl
  have hnv : σ.PSTATE.nRW.v.toNat = 0 := by rw [hn]; rfl
  simp [EndOfDecode, IsFeatureImplemented, hf, noRcpcFeat, Undefined, UsingAArch32, HaveAArch32,
    HaveAArch64, AArch64_Undefined, EL2Enabled, EL2Enabled_with, HaveEL, ExceptionSyndrome,
    AArch64_TakeException, ThisInstrAddr, Asl.assert, Asl.Bits.eq, Asl.Bits.lit, hel, hv, hnv, hpc]
  simp [«Zeros-1», Asl.arbBits, Asl.arbEnum, Outcome.All, IsUndefined, Spec.throwExn]
  simp only [Asl.Int.slice]
  simp [StateT.run_pure]
  intro x y
  split <;> exact ⟨_, rfl, rfl⟩

/-- With FEAT_LRCPC, a load of the bytes `bs` at the base. -/
theorem aprb_all (σ : St) (h : Inv σ) (base : RegOrSp .W64) (hsp : σ._SP_EL0.w = 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0 ∨ ¬ StackAlignChecked σ)
    (dst : RegOrZr .W32) (bs : List UInt8)
    (hl : σ.mem.loadBytes (baseVal σ (regField base).toNat) 1 = some bs) (hlow : MemLow σ.mem) :
    (aprbRun (regField base).toNat (zrField dst).toNat σ).All
      (fun p => p.2 = MovWide.wr σ (zrField dst).toNat
        (((BitVec.ofNat 8 (Nat.ofBytes bs)).zeroExtend 32).setWidth 64)) (fun _ => False) := by
  unfold aprbRun
  rw [Outcome.All_bind]
  refine createAcq_all σ h _ _ _ _ (fun a ha => ?_)
  dsimp only
  rw [base_run' σ h base hsp hR hal]
  unfold ldTail
  have hz : («ZeroExtend-1» 32 8 ⟨8, BitVec.ofNat 8 (Nat.ofBytes bs)⟩ : M Bits).run σ =
      .ok (⟨32, (BitVec.ofNat 8 (Nat.ofBytes bs)).zeroExtend 32⟩, σ) :=
    ZE_ext σ 8 32 (by decide) _
  have hx := MovWide.Xw_zr_run (w := .W32) σ dst ((BitVec.ofNat 8 (Nat.ofBytes bs)).zeroExtend 32)
  rw [bind_run, mem_read_acq σ h _ a ha bs hl hlow, Outcome.ok_bind', bind_run, hz,
    Outcome.ok_bind']
  rw [show (32 : Int) = (RegWidth.W32.bits : Int) from rfl, hx]
  exact rfl

theorem aprb_sp_bad (σ : St) (h : Inv σ) (t : Nat) (sp : BitVec 64) (hsp : σ._SP_EL0 = ⟨64, sp⟩)
    (hc : StackAlignChecked σ) (ha : sp.toNat % 16 ≠ 0) : (aprbRun 31 t σ).Bad := by
  unfold aprbRun
  apply Outcome.Bad_bind_right
  apply createAcq_ex _ h
  intro a _
  exact base_sp_bad σ h sp hsp hc ha _

theorem aprb_bad (σ : St) (h : Inv σ) (base : RegOrSp .W64) (hsp : σ._SP_EL0.w = 64)
    (hR : ∀ r : XReg, (σ._R r.num).w = 64)
    (hal : (regField base).toNat = 31 → (baseVal σ 31).toNat % 16 = 0) (t : Nat)
    (hm : Asl.Mem.mapped σ.mem (baseVal σ (regField base).toNat) 1 = false) :
    (aprbRun (regField base).toNat t σ).Bad := by
  unfold aprbRun
  apply Outcome.Bad_bind_right
  apply createAcq_ex _ h
  intro a ha
  dsimp only
  rw [base_run' σ h base hsp hR (fun h => .inl (hal h))]
  unfold ldTail
  rw [bind_run]
  exact Outcome.Bad_bind_left _ _ (mem_read_bad_acq σ h _ a ha hm)

/-! ## Kraken's side -/

theorem kraken_ldaprb [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64)
    (p : Std.Rco Int64) (s : MachineData) (post : MachineState → Prop) :
    (KrakenASL.Kraken.run ⟨.W32, .LDAPRB dst base⟩ s p).All post ↔
      StackFine s base ∧ ∃ bs, Mem.loadBytes s.dmem (kaddr s base (.int64 0) p) 1 = some bs ∧
        post ⟨{ s with
          regs := s.regs.setRegOrZr dst ((BitVec.ofNat 8 (Nat.ofBytes bs)).zeroExtend 32) },
          p.upper⟩ := by
  simp only [KrakenASL.Kraken.run, Instr.interp, Operation.interp, exec_all,
    UnscaledAddrExpr.ofBase]
  rw [kraken_uload]
  exact Iff.rfl

theorem addr0 [Kraken.Labels] (s : MachineData) (pc : Int64) (σ : St) (hrel : Rel ⟨s, pc⟩ σ)
    (base : RegOrSp .W64) (p : Std.Rco Int64) :
    baseVal σ (regField base).toNat = kaddr s base (.int64 0) p := by
  have := addr_eq' s pc σ hrel base (.int64 0) p 0 (by rfl)
  simpa using this

/-! ## Agreement -/

theorem enc_eq [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64) (p : Std.Rco Int64)
    (e : Enc) (he : e ∈ encode ⟨.W32, .LDAPRB dst base⟩ (·.interp! p)) :
    e = ⟨.instr_ldaprb, ldaprbWord (regField base) (zrField dst)⟩ := by
  simpa only [encode, encodeRegN, encodePrfm, encodePair, encodeBarrier, encodeAcqRel,
    List.mem_singleton] using he

/-- Soundness on a processor with FEAT_LRCPC (`FeaturesOK`), and completeness on any processor
(without the feature the spec faults, so its hypothesis is false). -/
theorem ldaprb_matches [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64)
    (p : Std.Rco Int64) (e : Enc) (he : e ∈ encode ⟨.W32, .LDAPRB dst base⟩ (·.interp! p)) :
    SoundFor ⟨.W32, .LDAPRB dst base⟩ e p ∧ CompleteForAnyPC ⟨.W32, .LDAPRB dst base⟩ e p := by
  obtain rfl := enc_eq dst base p e he
  have hmatch := matches_aprb (regField base) (zrField dst)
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
      Mem.loadBytes s.dmem (kaddr s base (.int64 0) p) 1 = some bs →
      (Arm.run ⟨.instr_ldaprb, ldaprbWord (regField base) (zrField dst)⟩ σ).All
        (fun q => q.2 = MovWide.movPost σ (zrField dst).toNat
          (((BitVec.ofNat 8 (Nat.ofBytes bs)).zeroExtend 32).setWidth 64)) (fun _ => False) := by
    intro s σ bs hs hf hst hbs
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs
    have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
        (baseVal { σ with krakenBranched := false } (regField base).toNat) 1 = some bs := by
      rw [hadd, hrel0.mem]; exact hbs
    have h1 := aprb_all _ hi0 base hsp0 hR0 (fun h => .inl (hal_of s _ _ hrel0 base hst h)) dst bs
      hl hrel0.memLowσ
    rw [← ldaprb_eq { σ with krakenBranched := false } hf] at h1
    exact arm_all ⟨.instr_ldaprb, _⟩ σ _ _ hmatch (hkb σ _) (hfin σ _) h1
  refine ⟨fun s σ post hs hF hk => ?_, fun s σ post hs harm => ?_⟩
  · have hf : σ.oracle_IsFeatureImplemented .FEAT_LRCPC = true := hF _ (by simp [Cls.requires])
    rw [kraken_ldaprb] at hk
    obtain ⟨hst, bs, hbs, hpost⟩ := hk
    refine Outcome.All_mono _ (fun q hq => ?_) (fun _ h => h) (hrun s σ bs hs hf hst hbs)
    obtain ⟨_, σ'⟩ := q
    simp only at hq
    subst hq
    obtain ⟨hi, hff, hfr⟩ := MovWide.inv_post σ _ _ hs.inv
    exact ⟨hi, hff, hfr, _, MovWide.rel_post s p.lower p.upper σ hs.rel dst _
      (by rw [hs.len]; simp), hpost.2⟩
  · rw [kraken_ldaprb]
    obtain ⟨hi0, hrel0, hsp0, hR0, hadd⟩ := setup s σ hs.toSetting
    cases hf : σ.oracle_IsFeatureImplemented .FEAT_LRCPC
    · exfalso
      obtain ⟨k, hk⟩ := ldaprb_noFeat { σ with krakenBranched := false } hf (regField base)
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
      rw [ldaprb_eq { σ with krakenBranched := false } hf]
      exact aprb_sp_bad _ hi0 _ _ (by rw [hrel0.sp]; rfl) (StackAlignChecked.krakenBranched false hc) ha
    have hal := hal_of s _ _ hrel0 base hst
    obtain ⟨bs, hbs⟩ : ∃ bs, Mem.loadBytes s.dmem (kaddr s base (.int64 0) p) 1 = some bs := by
      cases hmap : Asl.Mem.mapped ({ σ with krakenBranched := false } : St).mem
          (baseVal { σ with krakenBranched := false } (regField base).toNat) 1
      · exfalso
        apply Outcome.not_All_of_Bad _ (arm_bad _ σ hmatch ?_) harm
        rw [ldaprb_eq { σ with krakenBranched := false } hf]
        exact aprb_bad _ hi0 base hsp0 hR0 hal _ hmap
      · obtain ⟨bs, hb⟩ := loadBytes_of_mapped hmap
        rw [hadd, hrel0.mem] at hb
        exact ⟨bs, hb⟩
    refine ⟨hst, bs, hbs, ?_⟩
    obtain ⟨q, hq, hq'⟩ := Outcome.exists_of_All_All _ (hrun s σ bs hs.toSetting hf hst hbs) harm
    obtain ⟨_, σ'⟩ := q
    simp only at hq'
    subst hq'
    exact hq _ (MovWide.rel_post s p.lower p.upper σ hs.rel dst _ (by rw [hs.len]; simp))

/-! ## Unchecked stack alignment (for `completePre_needed`) -/

/-- With FEAT_LRCPC and stack alignment unchecked, the spec completes from a mapped byte. -/
theorem ldaprb_unchecked [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64)
    (p : Std.Rco Int64) (s : MachineData) (σ : St) (hs : Setting s p σ)
    (hf : σ.oracle_IsFeatureImplemented .FEAT_LRCPC = true) (hn : ¬ StackAlignChecked σ)
    (hmap : Asl.Mem.mapped s.dmem (kaddr s base (.int64 0) p) 1 = true) :
    (Arm.run ⟨.instr_ldaprb, ldaprbWord (regField base) (zrField dst)⟩ σ).All (fun _ => True)
      (fun _ => False) := by
  have hrel0 := Branch.rel_kb s _ σ hs.rel
  have hi0 : Inv { σ with krakenBranched := false } := hs.inv.of_fixed rfl
  obtain ⟨bs, hbs⟩ := loadBytes_of_mapped hmap
  have hl : ({ σ with krakenBranched := false } : St).mem.loadBytes
      (baseVal { σ with krakenBranched := false } (regField base).toNat) 1 = some bs := by
    rw [addr0 s _ _ hrel0 base p, hrel0.mem]; exact hbs
  have h1 := aprb_all _ hi0 base (by rw [hrel0.sp]; rfl) (fun r => by rw [hrel0.gpr r]; rfl)
    (fun _ => .inr (not_checked_kb hn)) dst bs hl hrel0.memLowσ
  rw [← ldaprb_eq { σ with krakenBranched := false } hf] at h1
  exact Outcome.All_mono _ (fun _ _ => trivial) (fun _ h => h)
    (arm_all ⟨.instr_ldaprb, _⟩ σ _ _ (matches_aprb _ _) (by unfold MovWide.wr; split <;> rfl) rfl h1)

/-- Kraken faults on a misaligned SP. -/
theorem kraken_sp_bad [Kraken.Labels] (dst : RegOrZr .W32) (base : RegOrSp .W64)
    (p : Std.Rco Int64) (hb : base.base = .SP) (s : MachineData)
    (ha : s.regs.SP.toBitVec.toNat % 16 ≠ 0) :
    ¬ (KrakenASL.Kraken.run ⟨.W32, .LDAPRB dst base⟩ s p).All (fun _ => True) := by
  rw [kraken_ldaprb]
  exact fun ⟨hst, _⟩ => ha (hst hb)

/-! ## For the headline -/

theorem ldaprb_encode_iff (dst : RegOrZr .W32) (base : RegOrSp .W64) (val : ConstExpr → Int64) :
    encode ⟨.W32, .LDAPRB dst base⟩ val ≠ [] ↔
      (Instr.inScope ⟨.W32, .LDAPRB dst base⟩ && Instr.isEncodable ⟨.W32, .LDAPRB dst base⟩ val)
        = true := by
  simp [encode, encodeRegN, encodePrfm, encodePair, encodeBarrier, encodeAcqRel, Instr.inScope,
    Instr.inScopeRegN, Instr.inScopePrfm, Instr.inScopePair, Instr.inScopeBarrier,
    Instr.inScopeAcqRel, Instr.isEncodable, Instr.isEncodableRegN, Instr.isEncodablePrfm,
    Instr.isEncodablePair, Instr.isEncodableBarrier, Instr.isEncodableAcqRel]

theorem ldaprb_matchesASL (dst : RegOrZr .W32) (base : RegOrSp .W64) :
    MatchesASL ⟨.W32, .LDAPRB dst base⟩ :=
  ⟨fun _ p e he => (ldaprb_matches dst base p e he).1,
    fun _ _ p e he => (ldaprb_matches dst base p e he).2.complete⟩

/-- Only the load-acquires' encodings are of class `instr_ldaprb` or
`instr_ldapr_iclass_no_offset` (as `encode_classes`, case by case): so the entries of
`Cls.requires` are about them alone (`features_needed`). -/
theorem encode_acqRel (i : Instr) (val : ConstExpr → Int64) (e : Enc) (he : e ∈ encode i val)
    (hc : e.cls = .instr_ldaprb ∨ e.cls = .instr_ldapr_iclass_no_offset) :
    i.inScopeAcqRel = true := by
  unfold encode at he
  split at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · obtain ⟨_, _, _, rfl⟩ := addSubExtEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, rfl⟩ := addSubExtEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, rfl⟩ := addSubExtEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, rfl⟩ := addSubExtEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · simp only at he
    split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · obtain ⟨_, _, _, rfl⟩ := logImmEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, rfl⟩ := logImmEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, rfl⟩ := logImmEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, rfl⟩ := logImmEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, _, _, rfl⟩ := logShiftEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain rfl := bfmEnc_mem' he; (rcases hc with hc | hc <;> cases hc)
  · obtain rfl := bfmEnc_mem' he; (rcases hc with hc | hc <;> cases hc)
  · obtain rfl := bfmEnc_mem' he; (rcases hc with hc | hc <;> cases hc)
  · split at he
    · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
    · simp at he
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, rfl⟩ := addSubShiftEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, rfl⟩ := addSubShiftEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, rfl⟩ := addSubShiftEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, _, rfl⟩ := addSubShiftEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, rfl⟩ := ldStUoffEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, rfl⟩ := ldStUoffEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, rfl⟩ := ldStIdxEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, rfl⟩ := ldStIdxEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, rfl⟩ := ldStIdxEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, rfl⟩ := ldStIdxEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, rfl⟩ := ldStUrEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, rfl⟩ := ldStRegEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  · obtain ⟨_, _, rfl⟩ := ldStRegEnc_mem he; (rcases hc with hc | hc <;> cases hc)
  all_goals try (rcases ldStImmEnc_mem he with ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ <;>
    (rcases hc with hc | hc <;> cases hc) <;> done)
  all_goals try (obtain ⟨_, rfl⟩ := litEnc_mem he; (rcases hc with hc | hc <;> cases hc); done)
  · unfold encodeRegN at he
    split at he
    all_goals try (obtain ⟨_, _, rfl⟩ := ldStRegNEnc_mem he; (rcases hc with hc | hc <;> cases hc); done)
    unfold encodePrfm at he
    split at he
    · obtain ⟨_, rfl⟩ := ldStUoffEnc_mem he; (rcases hc with hc | hc <;> cases hc)
    · obtain ⟨_, _, rfl⟩ := ldStRegEnc_mem he; (rcases hc with hc | hc <;> cases hc)
    · unfold encodePair at he
      split at he
      all_goals try (obtain ⟨_, rfl⟩ := ldStPairEnc_mem he; (rcases hc with hc | hc <;> cases hc); done)
      unfold encodeBarrier at he
      split at he
      · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
      · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
      · simp only [List.mem_singleton] at he; subst he; (rcases hc with hc | hc <;> cases hc)
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at he
        rcases he with rfl | rfl <;> (rcases hc with hc | hc <;> cases hc)
      · unfold encodeAcqRel at he
        split at he
        · rfl
        · rfl
        · simp at he

end KrakenASL.Proofs.Ldaprb
