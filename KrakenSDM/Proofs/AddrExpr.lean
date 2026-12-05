module

public import KrakenSDM.Proofs.Add
public import KrakenSDM.Proofs.Value

/-!
# Memory operands (layer L2)

One lemma for every memory operand in scope (`AddrExpr.inScope`), at 64-bit address size: a base
register with or without an index (with a SIB byte when there is an index or the base is `rsp` or
`r12`), or `rip`, with any displacement whose value fits in 32 bits, labels included. `ea_mem`: for
the bytes `memFields` gives, the spec's `Effective_Address` (and `Handle_RIP_Relative_Address`)
computes `memAddr`. `interp_addr`: Kraken's `AddrExpr.interp` computes the same `memAddr`. Every
memory form's proof goes through these two.
-/

@[expose] public section

namespace KrakenSDM.Spec

def DispAt (σ : St) (md : Nat) (ip disp : BitVec 64) (n : Nat) : Prop :=
  (md = 0 ∧ disp = 0 ∧ n = 0) ∨
  (md = 1 ∧ n = 1 ∧ ∃ x : BitVec 8, (Mem_Fetch ⟨64, ip⟩ 8).run σ = .ok (⟨8, x⟩, σ) ∧ disp = x.signExtend 64) ∨
  (md = 2 ∧ n = 4 ∧ ∃ x : BitVec 32, (Mem_Fetch ⟨64, ip⟩ 32).run σ = .ok (⟨32, x⟩, σ) ∧ disp = x.signExtend 64)

/-- The value of the index register `ix` (none: `rsp`'s slot, no index). -/
def ixVal (σ : St) : Option Reg64 → BitVec 64 | some r => σ.gpr r.fin | none => 0
def ixNum : Option Reg64 → Nat | some r => r.num | none => 4


theorem idx_eq_bv (r : Reg64) (k : Nat) (hk : k < 32) : idx r = Isa.bv 5 k ↔ r.num = k := by
  rw [idx_eq]; show Isa.bv 5 r.num = _ ↔ _
  exact bv_eq_iff 5 _ _ (by have := Reg64.num_lt r; omega) hk

theorem matchMask_idx (r : Reg64) : Isa.matchMask (idx r) "xx101" = decide (r.num % 8 = 5) := by
  cases r <;> rfl

theorem pow_scale (sc : Nat) (hsc : sc < 4) : Isa.pow 2 (Isa.Unsigned (Isa.bv 2 sc)) = 2 ^ sc := by
  simp only [Isa.bv, Isa.Unsigned_mk, Isa.pow, checked_eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show sc < 2 ^ 2 by omega)]
  simp

theorem Read_SIB_run (σ : St) (h : Inv σ) (ctx : Instruction_Context) (b : Reg64) (ix : Option Reg64)
    (sc : Nat) (hsc : sc < 4)
    (hb4 : ctx.rex_b4 = Isa.bv 1 0) (hb3 : ctx.rex_b3 = Isa.bv 1 (b.num / 8))
    (hx4 : ctx.rex_x4 = Isa.bv 1 0) (hx3 : ctx.rex_x3 = Isa.bv 1 (ixNum ix / 8))
    (hix : ix ≠ some .rsp) (md : Nat) (ip disp : BitVec 64) (n : Nat) (hd : DispAt σ md (ip + 1#64) disp n)
    (h5 : md = 0 → b.num % 8 ≠ 5)
    (hfetch : (Mem_Fetch ⟨64, ip⟩ 8).run σ = .ok (⟨8, (modrmByte sc (ixNum ix % 8) (b.num % 8)).toBitVec⟩, σ)) :
    (Read_SIB ctx (Isa.bv 2 md) 1 ⟨64, ip⟩).run σ =
      .ok ((Get_Effective_Segment ctx (if b.num = 4 ∨ b.num = 5 then σ.ss else σ.ds), ⟨64, σ.gpr b.fin + disp⟩,
        ⟨64, ixVal σ ix⟩, 2 ^ sc, ⟨64, ip + BitVec.ofNat 64 (1 + n)⟩, decide (b = .rsp)), σ) := by
  have hi8 : ixNum ix % 8 < 8 := Nat.mod_lt _ (by decide)
  have hb8 : b.num % 8 < 8 := Nat.mod_lt _ (by decide)
  obtain ⟨s6, s3, s0⟩ := modrm_slices sc (ixNum ix % 8) (b.num % 8) hsc hi8 hb8
  have hR := Read_GPR_run σ h.longMode.2 h.cs64
  have hb5 : b.num = 4 ∨ b.num = 5 ↔ (b.num = 4 ∨ b.num = 5) := Iff.rfl
  simp only [Read_SIB, run_bind, hfetch, Outcome.bind, s6, s3, s0, hb4, hb3, hx4, hx3, idx_bits, hR, slice_full64,
    IsaEq.eq_bits, idx_eq_bv b 4 (by decide), idx_eq_bv b 5 (by decide), matchMask_idx, pow_scale sc hsc]
  have hip : ∀ k : Nat, (⟨64, ip⟩ : Bits) + (k : Int) = ⟨64, ip + BitVec.ofNat 64 k⟩ := bits64_add ip
  have hip1 : ∀ k : Nat, (⟨64, ip⟩ : Bits) + (1 : Int) + ((k : Nat) : Int) = ⟨64, ip + BitVec.ofNat 64 (1 + k)⟩ := by
    intro k; rw [bits_add_add, show (1 : Int) + (k : Int) = ((1 + k : Nat) : Int) by omega, hip]
  have hix' : ∀ r : Reg64, ix = some r → r.num ≠ 4 := by
    intro r hr h4; subst hr; cases r <;> simp_all [Reg64.num]
  have hmd3 : ∀ k, k < 3 → (Isa.bv 2 k = Isa.bv 2 3 ↔ False) := by
    intro k hk; rw [bv_eq_iff 2 _ _ (by have : (2:Nat)^2 = 4 := rfl; omega) (by decide)]; simp; omega
  unfold DispAt at hd
  have hn4 : (Isa.bv 1 0 ++ Isa.bv 1 (4 / 8) ++ Isa.bv 3 (4 % 8) = Isa.bv 5 4) = True := by
    simp only [eq_iff_iff, iff_true]; decide
  have hixr : ∀ r : Reg64, ix = some r → (r.num = 4) = False := fun r hr => eq_false (hix' r hr)
  have e1 : (⟨64, ip⟩ : Bits) + (1 : Int) = ⟨64, ip + 1#64⟩ := rfl
  have e2 : (⟨64, ip⟩ : Bits) + (2 : Int) = ⟨64, ip + 2#64⟩ := rfl
  have e5 : (⟨64, ip + 1#64⟩ : Bits) + (4 : Int) = ⟨64, ip + 5#64⟩ := by
    show (⟨64, ip + 1#64 + BitVec.ofInt 64 4⟩ : Bits) = _; rw [BitVec.add_assoc]; rfl
  have hz : Isa.Zero 64 = ⟨64, 0#64⟩ := rfl
  have hrsp : decide (b.num = 4) = decide (b = .rsp) := by cases b <;> rfl
  have hm1 : ∀ a v : BitVec 64, (⟨64, a⟩ : Bits) + (⟨64, v⟩ : Bits) * (1 : Int) = ⟨64, a + v⟩ := by
    intro a v; show (⟨64, a + (v * BitVec.ofInt 64 1).setWidth 64⟩ : Bits) = _; simp
  have hse : ∀ {k} (x : BitVec k), Isa.Sign_Extend ⟨k, x⟩ 64 = ⟨64, x.signExtend 64⟩ := fun _ => rfl
  rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, x, hf, rfl⟩ | ⟨rfl, rfl, x, hf, rfl⟩ <;>
  rcases ix with _ | r <;>
  (try rw [e1] at hf) <;>
  simp only [ixNum, ixVal, idx_bits, Logic.or, Isa.assert, hmd3 0 (by decide), hmd3 1 (by decide), hmd3 2 (by decide),
    bv_eq_iff 2 1 0 (by decide) (by decide), bv_eq_iff 2 2 0 (by decide) (by decide), bv_eq_iff 2 2 1 (by decide) (by decide),
    hn4, idx_eq_bv _ 4 (by decide)] <;>
  simp [SS, DS, h5] <;>
  (try simp only [hixr _ rfl]) <;>
  by_cases hbb : b.num = 4 ∨ b.num = 5 <;>
  simp [*]

theorem Effective_Address_sib_run (σ : St) (ctx : Instruction_Context) (md : Nat) (hmd : md < 3) (ip : BitVec 64)
    (seg : Segment) (base index nip : BitVec 64) (scale : Int) (u : Bool)
    (hsib : (Read_SIB ctx (Isa.bv 2 md) 1 ⟨64, ip⟩).run σ =
      .ok ((seg, ⟨64, base⟩, ⟨64, index⟩, scale, ⟨64, nip⟩, u), σ)) :
    (Effective_Address 64 ctx (Isa.bv 2 md) (Isa.bv 3 4) 1 ⟨64, ip⟩).run σ =
      .ok ((⟨64, base + index * BitVec.ofInt 64 scale⟩, Get_Effective_Segment ctx seg, ⟨64, nip⟩, false, u), σ) := by
  have h16 : IsaEq.eq (64 : Int) 16 = false := by decide
  have h3 : (Isa.bv 2 md = Isa.bv 2 3) ↔ False := by
    rw [bv_eq_iff 2 _ _ (by have : (2:Nat)^2 = 4 := rfl; omega) (by decide)]; simp; omega
  have hm : (⟨64, index⟩ : Bits) * scale = ⟨64, index * BitVec.ofInt 64 scale⟩ := rfl
  have ha : (⟨64, base⟩ : Bits) + (⟨64, index * BitVec.ofInt 64 scale⟩ : Bits) =
      ⟨64, base + index * BitVec.ofInt 64 scale⟩ := by
    show (⟨64, base + (index * BitVec.ofInt 64 scale).setWidth 64⟩ : Bits) = _; simp
  simp only [Effective_Address, h16, Bool.false_eq_true, ite_false, IsaEq.eq_bits, h3, decide_false, Bool.not_false,
    Isa.assert, ite_true, decide_true, run_bind]
  simp [liftM, hsib, hm, ha, Outcome.bind]

theorem Effective_Address_rip_run (σ : St) (ctx : Instruction_Context) (hm : ctx.is_mode64 = true)
    (ip : BitVec 64) (x : BitVec 32) (hf : (Mem_Fetch ⟨64, ip⟩ 32).run σ = .ok (⟨32, x⟩, σ)) :
    (Effective_Address 64 ctx (Isa.bv 2 0) (Isa.bv 3 5) 1 ⟨64, ip⟩).run σ =
      .ok ((⟨64, x.signExtend 64⟩, Get_Effective_Segment ctx σ.ds, ⟨64, ip + 4#64⟩, true, false), σ) := by
  have h16 : IsaEq.eq (64 : Int) 16 = false := by decide
  simp only [Effective_Address, h16, Bool.false_eq_true, ite_false, IsaEq.eq_bits, Isa.assert, Logic.and_bool,
    bv_eq_iff 2 0 3 (by decide) (by decide), bv_eq_iff 3 5 4 (by decide) (by decide), decide_true,
    ite_true, Bool.and_self, run_bind, hm]
  simp [DS, liftM, hf, Outcome.bind]
  exact ⟨rfl, rfl⟩


/-- The address of memory operand `m` with displacement `d`, register values `g`, and the
instruction ending at `upper`: what Kraken's `AddrExpr.interp` computes at 64-bit address size
(`kraken_memAddr`). -/
def memAddr (g : Reg64 → BitVec 64) (upper : BitVec 64) (m : AddrExpr) (d : Int64) : BitVec 64 :=
  (match m.base with | some (.reg r) => g r | some .rip => upper | none => 0) +
  (match m.idx with | some ⟨r, c⟩ => g r * BitVec.ofNat 64 c.bytes | none => 0) + d.toBitVec

theorem ofs_add (a : BitVec 64) (k n : Nat) :
    a + BitVec.ofNat 64 k + BitVec.ofNat 64 n = a + BitVec.ofNat 64 (k + n) := by
  rw [BitVec.add_assoc]; congr 1; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_add]

/-- The displacement bytes `dispFields` gives, at offset `pre` of a placed encoding: what the spec
reads for that `mod`. -/
theorem dispAt_fields (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (nb : Nat) (wide : Bool) (d : Int64) (hfit : fitsSigned 32 d.toInt)
    (pre rest : List UInt8) (hbytes : e.bytes = pre ++ (dispFields nb wide d.toInt).2 ++ rest)
    (h15 : e.bytes.length ≤ 15) :
    DispAt σ (dispFields nb wide d.toInt).1 (p.lower.toBitVec + BitVec.ofNat 64 pre.length) d.toBitVec
      (dispFields nb wide d.toInt).2.length ∧ ((dispFields nb wide d.toInt).1 = 0 → nb % 8 ≠ 5) := by
  unfold dispFields at hbytes ⊢
  by_cases h0 : wide = false ∧ d.toInt = 0 ∧ nb % 8 ≠ 5
  · simp only [h0, ne_eq, not_false_eq_true, and_self, ite_true, List.length_nil]
    refine ⟨Or.inl ⟨rfl, ?_, rfl⟩, fun _ => trivial⟩
    apply BitVec.eq_of_toInt_eq; simpa using h0.2.1
  simp only [h0, ite_false] at hbytes ⊢
  by_cases h8 : wide = false ∧ fitsSigned 8 d.toInt = true
  · simp only [h8, and_self, ite_true] at hbytes ⊢
    have hlen : (leBytes 1 (d.toInt % 256).toNat).length = 1 := by simp [leBytes]
    have hf := fetch_placed e p σ h hp hrip pre.length 8 (by rw [hbytes]; simp [hlen])
      (by rw [hbytes] at h15; simp [hlen] at h15 ⊢; omega)
    have htake : (e.bytes.drop pre.length).take ((8 : Int) / 8).toNat = leBytes 1 (d.toInt % 256).toNat := by
      rw [hbytes, List.append_assoc, List.drop_left]; simp [leBytes]
    rw [htake, foldr_leBytes1] at hf
    have hs := sext 8 (by decide) (by decide) d h8.2
    simp only [show ((2 : Int) ^ 8) = 256 from rfl, show (2 : Nat) ^ 8 = 256 from rfl] at hs
    exact ⟨Or.inr (Or.inl ⟨rfl, hlen, _, hf, hs.symm⟩), by simp⟩
  · simp only [h8, ite_false] at hbytes ⊢
    have hlen : (leBytes 4 (d.toInt % 4294967296).toNat).length = 4 := by simp [leBytes]
    have hf := fetch_placed e p σ h hp hrip pre.length 32 (by rw [hbytes]; simp [hlen])
      (by rw [hbytes] at h15; simp [hlen] at h15 ⊢; omega)
    have htake : (e.bytes.drop pre.length).take ((32 : Int) / 8).toNat =
        leBytes 4 (d.toInt % 4294967296).toNat := by
      rw [hbytes, List.append_assoc, List.drop_left]
      show List.take 4 (leBytes 4 (d.toInt % 4294967296).toNat ++ rest) = _
      exact List.take_left' hlen
    rw [htake, foldr_leBytes4] at hf
    have hs := sext 32 (by decide) (by decide) d hfit
    simp only [show ((2 : Int) ^ 32) = 4294967296 from rfl] at hs
    exact ⟨Or.inr (Or.inr ⟨rfl, hlen, _, hf, hs.symm⟩), by simp⟩

/-- The segment of a memory operand in an instruction without a segment prefix, `DS` or `SS`
possibly already made null, is `NullData`. -/
theorem seg_null (σ : St) (h : Inv σ) (c : Instruction_Context) (hc : c.seg_prefix_present = false)
    (hm : c.is_mode64 = true) (p : Prop) [Decidable p] : NullData (Get_Effective_Segment c (if p then σ.ss else σ.ds)) :=
  nullData_eff c hc hm _ (by split; exact h.dataSegs.2.1; exact h.dataSegs.1)

theorem seg_null2 (σ : St) (h : Inv σ) (c : Instruction_Context) (hc : c.seg_prefix_present = false)
    (hm : c.is_mode64 = true) (p : Prop) [Decidable p] :
    NullData (Get_Effective_Segment c (Get_Effective_Segment c (if p then σ.ss else σ.ds))) :=
  nullData_eff c hc hm _ (seg_null σ h c hc hm p).2

theorem hrip_none (a x : BitVec 64) : Handle_RIP_Relative_Address 64 false ⟨64, a⟩ ⟨64, x⟩ = ⟨64, a⟩ := by
  simp [Handle_RIP_Relative_Address, Isa.Zero_Extend]

/-- The spec computes address `addr` for a memory operand whose ModRM byte ends at `ip`: the
effective address, in a null `DS` or `SS` (`NullData`), ending at `nip`, and with the `rip`
adjustment for an instruction ending at `upper`; `u` is whether the base register is `rsp`
(`base_uses_rsp`, which `pop m` uses). -/
def EAIs (σ : St) (ctx : Instruction_Context) (md rm : Nat) (ip nip upper addr : BitVec 64) (u : Bool) : Prop :=
  ∃ (ea : BitVec 64) (seg : Segment) (r : Bool),
    (Effective_Address 64 ctx (Isa.bv 2 md) (Isa.bv 3 rm) 1 ⟨64, ip⟩).run σ = .ok ((⟨64, ea⟩, seg, ⟨64, nip⟩, r, u), σ) ∧
    NullData seg ∧
    Handle_RIP_Relative_Address 64 r ⟨64, ea⟩ ⟨64, upper⟩ = ⟨64, addr⟩

theorem ea_sib (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (bb : Reg64) (ix : Option Reg64) (sc : Nat) (hsc : sc < 4)
    (hix : ix ≠ some .rsp) (wide : Bool) (d : Int64) (hfit : fitsSigned 32 d.toInt)
    (hB : e.fields.rexB = bb.num / 8) (hX : e.fields.rexX = ixNum ix / 8) (pre rest : List UInt8)
    (hbytes : e.bytes = pre ++ ([modrmByte sc (ixNum ix % 8) (bb.num % 8)] ++ (dispFields bb.num wide d.toInt).2) ++ rest)
    (h15 : e.bytes.length ≤ 15) (upper : BitVec 64) :
    EAIs σ (e.context σ.ds) (dispFields bb.num wide d.toInt).1 4 (p.lower.toBitVec + BitVec.ofNat 64 pre.length)
      (p.lower.toBitVec + BitVec.ofNat 64
        (pre.length + ([modrmByte sc (ixNum ix % 8) (bb.num % 8)] ++ (dispFields bb.num wide d.toInt).2).length))
      upper (σ.gpr bb.fin + ixVal σ ix * BitVec.ofNat 64 (2 ^ sc) + d.toBitVec) (decide (bb = .rsp)) := by
  have hmd := (dispFields_lt bb.num wide d.toInt)
  obtain ⟨hdisp, h5⟩ := dispAt_fields σ h e p hp hrip bb.num wide d hfit (pre ++ [modrmByte sc (ixNum ix % 8) (bb.num % 8)])
    rest (by rw [hbytes]; simp only [List.append_assoc, List.cons_append]) h15
  have hk : pre.length < e.bytes.length := by rw [hbytes]; simp
  have hf := fetch_byte e p σ h hp hrip pre.length hk (by omega)
  have hsib : e.bytes[pre.length] = modrmByte sc (ixNum ix % 8) (bb.num % 8) := by simp [hbytes]
  rw [hsib, bits64_add] at hf
  have hip1 : p.lower.toBitVec + BitVec.ofNat 64 (pre ++ [modrmByte sc (ixNum ix % 8) (bb.num % 8)]).length =
      p.lower.toBitVec + BitVec.ofNat 64 pre.length + 1#64 := by
    rw [ofs_add]; simp
  rw [hip1] at hdisp
  have hR := Read_SIB_run σ h (e.context σ.ds) bb ix sc hsc rfl (by simp only [Enc.context, hB]) rfl
    (by simp only [Enc.context, hX]) hix _ _ _ _ hdisp h5 hf
  have hE := Effective_Address_sib_run σ (e.context σ.ds) _ hmd _ _ _ _ _ _ _ hR
  have hn : p.lower.toBitVec + BitVec.ofNat 64 pre.length +
      BitVec.ofNat 64 (1 + (dispFields bb.num wide d.toInt).2.length) = p.lower.toBitVec + BitVec.ofNat 64
        (pre.length + ([modrmByte sc (ixNum ix % 8) (bb.num % 8)] ++ (dispFields bb.num wide d.toInt).2).length) := by
    rw [ofs_add]; simp [Nat.add_comm]
  rw [hn] at hE
  refine ⟨_, _, false, hE, ?_, ?_⟩
  · exact seg_null2 σ h _ rfl rfl _
  · rw [hrip_none]
    have h2 : BitVec.ofInt 64 ((2 : Int) ^ sc) = BitVec.ofNat 64 (2 ^ sc) := by
      rw [← BitVec.ofInt_natCast]; simp
    rw [h2, BitVec.add_assoc, BitVec.add_assoc, BitVec.add_comm d.toBitVec]
theorem Effective_Address_rm_run (σ : St) (h : Inv σ) (ctx : Instruction_Context) (b : Reg64)
    (hb4 : ctx.rex_b4 = Isa.bv 1 0) (hb3 : ctx.rex_b3 = Isa.bv 1 (b.num / 8))
    (hrm : b.num % 8 ≠ 4) (md : Nat) (ip disp : BitVec 64) (n : Nat) (hd : DispAt σ md ip disp n)
    (h5 : md = 0 → b.num % 8 ≠ 5) :
    (Effective_Address 64 ctx (Isa.bv 2 md) (Isa.bv 3 (b.num % 8)) 1 ⟨64, ip⟩).run σ =
      .ok ((⟨64, σ.gpr b.fin + disp⟩, Get_Effective_Segment ctx (if b.num = 5 then σ.ss else σ.ds),
        ⟨64, ip + BitVec.ofNat 64 n⟩, false, false), σ) := by
  rcases hd with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, x, hf, rfl⟩ | ⟨rfl, rfl, x, hf, rfl⟩
  · simpa using Effective_Address_base_run σ h ctx b hb4 hb3 hrm (h5 rfl) ip
  · simpa using Effective_Address_disp8_run σ h ctx b hb4 hb3 hrm ip x hf
  · simpa using Effective_Address_disp32_run σ h ctx b hb4 hb3 hrm ip x hf

theorem ea_base (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (bb : Reg64) (hb : bb.num % 8 ≠ 4) (wide : Bool) (d : Int64)
    (hfit : fitsSigned 32 d.toInt) (hB : e.fields.rexB = bb.num / 8) (pre rest : List UInt8)
    (hbytes : e.bytes = pre ++ (dispFields bb.num wide d.toInt).2 ++ rest) (h15 : e.bytes.length ≤ 15)
    (upper : BitVec 64) :
    EAIs σ (e.context σ.ds) (dispFields bb.num wide d.toInt).1 (bb.num % 8)
      (p.lower.toBitVec + BitVec.ofNat 64 pre.length)
      (p.lower.toBitVec + BitVec.ofNat 64 (pre.length + (dispFields bb.num wide d.toInt).2.length))
      upper (σ.gpr bb.fin + d.toBitVec) false := by
  obtain ⟨hdisp, h5⟩ := dispAt_fields σ h e p hp hrip bb.num wide d hfit pre rest hbytes h15
  have hE := Effective_Address_rm_run σ h (e.context σ.ds) bb rfl (by simp only [Enc.context, hB]) hb _ _ _ _
    hdisp h5
  rw [ofs_add] at hE
  refine ⟨_, _, false, hE, ?_, hrip_none _ _⟩
  exact seg_null σ h _ rfl rfl _

theorem ea_rip (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (d : Int64) (hfit : fitsSigned 32 d.toInt) (pre rest : List UInt8)
    (hbytes : e.bytes = pre ++ leBytes 4 (d.toInt % 2 ^ 32).toNat ++ rest) (h15 : e.bytes.length ≤ 15)
    (upper : BitVec 64) :
    EAIs σ (e.context σ.ds) 0 5 (p.lower.toBitVec + BitVec.ofNat 64 pre.length)
      (p.lower.toBitVec + BitVec.ofNat 64 (pre.length + (leBytes 4 (d.toInt % 2 ^ 32).toNat).length))
      upper (upper + d.toBitVec) false := by
  have hlen : (leBytes 4 (d.toInt % 2 ^ 32).toNat).length = 4 := by simp [leBytes]
  have hf := fetch_placed e p σ h hp hrip pre.length 32
    (by rw [hbytes]; simp only [List.length_append, hlen]; omega)
    (by rw [hbytes] at h15; simp only [List.length_append, hlen] at h15; omega)
  have htake : (e.bytes.drop pre.length).take ((32 : Int) / 8).toNat = leBytes 4 (d.toInt % 2 ^ 32).toNat := by
    rw [hbytes, List.append_assoc, List.drop_left]
    show List.take 4 (leBytes 4 (d.toInt % 2 ^ 32).toNat ++ rest) = _
    exact List.take_left' hlen
  rw [htake, foldr_leBytes4] at hf
  have hE := Effective_Address_rip_run σ (e.context σ.ds) rfl _
    (BitVec.ofNat 32 ((d.toInt % 2 ^ 32).toNat % 2 ^ 32)) hf
  have hs := sext 32 (by decide) (by decide) d hfit
  rw [hs] at hE
  rw [hlen, ← ofs_add]
  refine ⟨_, _, true, hE, ?_, ?_⟩
  · exact nullData_eff _ rfl rfl _ h.dataSegs.1
  · have ha : (⟨64, d.toBitVec⟩ : Bits) + (⟨64, upper⟩ : Bits) = ⟨64, upper + d.toBitVec⟩ := by
      show (⟨64, d.toBitVec + upper.setWidth 64⟩ : Bits) = _; simp [BitVec.add_comm]
    simp only [Handle_RIP_Relative_Address, ite_true, Id.run, ha, slice_full64]
    simp [Isa.Zero_Extend]; rfl

/-- Whether memory operand `m`'s base register is `rsp`. -/
def usesRsp (m : AddrExpr) : Bool := decide (m.base = some (.reg .rsp))

theorem ea_mem (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (val : Val) (wide : Bool) (m : AddrExpr) (d : Int64)
    (hd : val m.disp = some d) (md rm b x : Nat) (tail : List UInt8)
    (hm : memFields val wide m = some (md, rm, b, x, tail)) (hB : e.fields.rexB = b) (hX : e.fields.rexX = x)
    (pre rest : List UInt8) (hbytes : e.bytes = pre ++ tail ++ rest) (h15 : e.bytes.length ≤ 15) :
    EAIs σ (e.decode p.lower.toBitVec σ.ds).context md rm (p.lower.toBitVec + BitVec.ofNat 64 pre.length)
      (p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length)) p.upper.toBitVec
      (memAddr (fun r => σ.gpr r.fin) p.upper.toBitVec m d) (usesRsp m) := by
  obtain ⟨base, ix, disp⟩ := m
  simp only at hd
  simp only [memFields, hd, Option.bind_eq_bind, Option.bind_some] at hm
  cases hfit : fitsSigned 32 d.toInt with
  | false => simp [hfit, guard, failure] at hm
  | true =>
  simp only [hfit, guard, ite_true, Option.pure_def, Option.bind_some] at hm
  show EAIs σ (e.context σ.ds) _ _ _ _ _ _ _
  rcases base with _ | bb | _
  · simp at hm
  · rcases ix with _ | ⟨i, sc⟩
    · by_cases h4 : bb.num % 8 = 4
      · simp only [h4, ite_true, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
        have hsib : UInt8.ofNat (32 + 4) = modrmByte 0 (ixNum none % 8) (bb.num % 8) := by
          simp [modrmByte, ixNum, h4]
        rw [hsib] at hbytes ⊢
        have := ea_sib σ h e p hp hrip bb none 0 (by decide) (by simp) wide d hfit hB hX pre rest hbytes h15
          p.upper.toBitVec
        simpa [memAddr, ixVal, usesRsp] using this
      · simp only [h4, ite_false, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
        have hr : bb ≠ .rsp := by rintro rfl; exact h4 rfl
        simpa [memAddr, usesRsp, hr] using ea_base σ h e p hp hrip bb h4 wide d hfit hB pre rest hbytes h15 p.upper.toBitVec
    · by_cases hi : (i != Reg64.rsp) = true
      · simp only [hi, ite_true, Option.bind_some, Option.some.injEq, Prod.mk.injEq] at hm
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
        have hsc : scaleBits sc < 4 := by cases sc <;> decide
        have hsib : UInt8.ofNat (64 * scaleBits sc + 8 * (i.num % 8) + bb.num % 8) =
            modrmByte (scaleBits sc) (ixNum (some i) % 8) (bb.num % 8) := rfl
        rw [hsib] at hbytes ⊢
        have := ea_sib σ h e p hp hrip bb (some i) (scaleBits sc) hsc (by rintro ⟨⟩; exact absurd hi (by decide)) wide d hfit hB hX pre rest
          hbytes h15 p.upper.toBitVec
        have h2 : 2 ^ scaleBits sc = sc.bytes := by cases sc <;> rfl
        simpa [memAddr, ixVal, h2, usesRsp] using this
      · simp [hi, failure] at hm
  · rcases ix with _ | _
    · simp only [Option.some.injEq, Prod.mk.injEq] at hm
      obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := hm
      simpa [memAddr, usesRsp] using ea_rip σ h e p hp hrip d hfit pre rest hbytes h15 p.upper.toBitVec
    · simp at hm

/-- `ea_mem` at the start of a step (`resetStep`), from Kraken's state `s₀`: the displacement has a
value `d`, and the spec's effective address is Kraken's `memAddr`. -/
theorem ea_mem_at (σ : St) (h : Inv σ) (e : Enc) (p : Std.Rco Int64) (hp : Placed e p σ) {s₀ : MachineData}
    (hrel : Rel ⟨s₀, p.lower⟩ σ) (val : Val) (wide : Bool) (m : AddrExpr) (md rm b x : Nat) (tail : List UInt8)
    (hm : memFields val wide m = some (md, rm, b, x, tail)) (hB : e.fields.rexB = b) (hX : e.fields.rexX = x)
    (pre rest : List UInt8) (hbytes : e.bytes = pre ++ tail ++ rest) (h15 : e.bytes.length ≤ 15) :
    ∃ d, val m.disp = some d ∧
      EAIs (resetStep σ) (e.decode p.lower.toBitVec σ.ds).context md rm (p.lower.toBitVec + BitVec.ofNat 64 pre.length)
        (p.lower.toBitVec + BitVec.ofNat 64 (pre.length + tail.length)) p.upper.toBitVec
        (memAddr s₀.regs.get64 p.upper.toBitVec m d) (usesRsp m) := by
  obtain ⟨d, hd⟩ : ∃ d, val m.disp = some d := by
    obtain ⟨base, idx, disp⟩ := m
    simp only [memFields] at hm
    cases hv : val disp
    · simp [hv] at hm
    · exact ⟨_, rfl⟩
  refine ⟨d, hd, ?_⟩
  have hg : (fun r : Reg64 => (resetStep σ).gpr r.fin) = s₀.regs.get64 := funext hrel.gpr
  have := ea_mem (resetStep σ) (Inv_resetStep σ h) e p ⟨hp.1, hp.2, hp.3⟩ hrel.pc val wide m d hd md rm b x tail hm hB hX
    pre rest hbytes h15
  rwa [hg] at this

/-- Kraken's address for memory operand `m` is `memAddr`, once its displacement has a value. -/
theorem interp_addr [Labels] (m : AddrExpr) (regs : Reg64s) (p : Std.Rco Int64) (ret : BitVec 64 → Effects)
    (post : MachineState → Prop) :
    (@AddrExpr.interp ⟨.W64⟩ m regs p ret).All post ↔
      ∃ d, m.disp.value p = some d ∧ (ret (memAddr regs.get64 p.upper.toBitVec m d)).All post := by
  have hs : ∀ x : BitVec 64, (@BitVec.toAddressSize ⟨.W64⟩ x).signed = x.toInt := fun x => by
    simp [BitVec.toAddressSize, BitVec.take, BitVec.signed, Width.bits]
  simp only [AddrExpr.interp, interp_value]
  apply exists_congr; intro d; apply and_congr_right; intro _
  suffices h : BitVec.ofInt Width.W64.bits _ = memAddr regs.get64 p.upper.toBitVec m d by rw [h]
  simp only [hs, Width.bits, memAddr, BitVec.ofInt_add]
  congr 1
  · congr 1
    · rcases m.base with _ | _ | _ <;> simp [BitVec.ofInt_toInt]
    · rcases m.idx with _ | ⟨r, c⟩ <;> simp [BitVec.ofInt_mul]
  · exact BitVec.ofInt_toInt (x := d.toBitVec)

end KrakenSDM.Spec
