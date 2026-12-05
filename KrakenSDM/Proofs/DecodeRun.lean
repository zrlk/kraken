module

public import KrakenSDM.Proofs.Decode

/-!
# The spec's decoder on an encoder's bytes

`decodeForm_run`: for bytes laid out as the encoder lays them out (an optional `66` prefix, an
optional REX prefix, the opcode with its escape bytes, and the ModRM byte), `decodeForm` returns
`Enc.decode` and leaves the state unchanged. The prefix loop is stepped one byte at a time
(`Decode_Legacy_Prefixes_run`); unrolling it in one go is too slow.
-/

@[expose] public section

namespace KrakenSDM.Spec

def ctx0 (ds : Segment) : Instruction_Context :=
  { segment := ds, seg_prefix_present := false, lock_prefix_present := false, osz_prefix_present := false,
    asz_prefix_present := false, rex_prefix_present := false, vex_prefix_present := false,
    evex_prefix_present := false, rep_prefix := 0, rex2_prefix_present := false, no_track_prefix := false,
    mode := .IA32e_Mode, is_mode64 := true, rex_w := Isa.bv 1 0, rex_r3 := Isa.bv 1 0, rex_r4 := Isa.bv 1 0,
    rex_x3 := Isa.bv 1 0, rex_x4 := Isa.bv 1 0, rex_b3 := Isa.bv 1 0, rex_b4 := Isa.bv 1 0, vvvv := Isa.bv 4 0,
    evex_v4 := Isa.bv 1 0, vex_LL := Isa.bv 2 0, vex_pp := Isa.bv 2 0, evex_z := Isa.bv 1 0,
    evex_LLRC := Isa.bv 2 0, evex_b := Isa.bv 1 0, evex_aaa := Isa.bv 3 0, evex_u := Isa.bv 1 0,
    evex_dfv := Isa.bv 4 0, evex_nd := Isa.bv 1 0, evex_nf := Isa.bv 1 0, evex_scc := Isa.bv 4 0,
    operand_size := 32, address_size := 32 }

theorem setWidth1_eq {n} (x : BitVec n) : x.setWidth 1 = BitVec.ofBool (x.getLsbD 0) := by
  ext i hi; have : i = 0 := by omega
  subst this; simp

theorem Current_Mode_run (σ : St) (h : Inv σ) : Current_Mode.run σ = .ok (.IA32e_Mode, σ) := by
  have hpe := h.paging.2.1; have hlma := h.longMode.2
  simp at hpe hlma
  simp [Current_Mode, CR0, IA32_EFER, CR0_Type.PE, IA32_EFER_Type.LMA, Sliceable.slice, checked, IsaEq.eq, Isa.bv,
    setWidth1_eq, hpe, hlma]

theorem Initial_run (σ : St) (h : Inv σ) : Initial_Instruction_Context.run σ = .ok (ctx0 σ.ds, σ) := by
  simp [Initial_Instruction_Context, DS, Current_Mode_run σ h, In64 σ h.longMode.2 h.cs64, ctx0]
  done

/-- The legacy prefixes the spec's decoder recognises. -/
def legacyPrefixes : List Nat := [0x26, 0x2E, 0x36, 0x3E, 0x64, 0x65, 0x66, 0x67, 0xF0, 0xF2, 0xF3]

theorem matchMask_rex (x : BitVec 8) : Isa.matchMask ⟨8, x⟩ "0100xxxx" = (x.toNat / 16 == 4) := by
  revert x; decide

theorem Decode_Legacy_Prefix_other (σ : St) (ctx : Instruction_Context) (x : BitVec 8)
    (hx : x.toNat ∉ legacyPrefixes) :
    (Decode_Legacy_Prefix ⟨8, x⟩ ctx).run σ = .ok ((false, ctx), σ) := by
  simp only [legacyPrefixes, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
  have e : ∀ n : Nat, n < 256 → x.toNat ≠ n → IsaEq.eq (⟨8, x⟩ : Bits) (Isa.bv 8 n) = false := by
    intro n hn hne; simp [IsaEq.eq, checked, Isa.bv]; intro h; apply hne; rw [h]; simp; omega
  simp [Decode_Legacy_Prefix, Decode_Segment_Prefix, e _ (by decide) hx.1, e _ (by decide) hx.2.1,
    e _ (by decide) hx.2.2.1, e _ (by decide) hx.2.2.2.1, e _ (by decide) hx.2.2.2.2.1,
    e _ (by decide) hx.2.2.2.2.2.1, e _ (by decide) hx.2.2.2.2.2.2.1, e _ (by decide) hx.2.2.2.2.2.2.2.1,
    e _ (by decide) hx.2.2.2.2.2.2.2.2.1, e _ (by decide) hx.2.2.2.2.2.2.2.2.2.1, e _ (by decide) hx.2.2.2.2.2.2.2.2.2.2]

theorem Decode_Legacy_Prefix_66 (σ : St) (ctx : Instruction_Context) :
    (Decode_Legacy_Prefix (Isa.bv 8 0x66) ctx).run σ = .ok ((true, ctx.set_osz_prefix_present true), σ) := by
  simp [Decode_Legacy_Prefix, Decode_Segment_Prefix, IsaEq.eq, checked, Isa.bv]

theorem run_forIn_done {β} (a : Nat) (l : List Nat) (b : β) (f : Nat → β → M (ForInStep β)) (σ : St) (c : β)
    (h : (f a b).run σ = .ok (.done c, σ)) : (forIn (a :: l) b f).run σ = .ok (c, σ) := by
  simp [List.forIn_cons, h, Outcome.bind]

theorem run_forIn_yield {β} (a : Nat) (l : List Nat) (b : β) (f : Nat → β → M (ForInStep β)) (σ : St) (c : β)
    (h : (f a b).run σ = .ok (.yield c, σ)) : (forIn (a :: l) b f).run σ = (forIn l c f).run σ := by
  simp [List.forIn_cons, h, Outcome.bind]

/-- The context after legacy prefix `66` (if `osz`) and then REX prefix `r` (if any). -/
def ctxP (ds : Segment) (osz : Bool) (rex : Option UInt8) : Instruction_Context :=
  let c := { ctx0 ds with osz_prefix_present := osz }
  match rex with
  | none => c
  | some r => Decode_REX_Prefix ⟨8, r.toBitVec⟩ c

/-- The prefix bytes the encoder emits: `66` if `osz`, then the REX byte, if any. -/
def prefixBytes (osz : Bool) (rex : Option UInt8) : List UInt8 :=
  (if osz then [0x66] else []) ++ rex.toList

theorem Decode_Legacy_Prefixes_run (σ : St) (h : Inv σ) (ip : Bits) (osz : Bool) (rex : Option UInt8)
    (x : UInt8) (hx : x.toNat ∉ legacyPrefixes) (hr : x.toNat / 16 ≠ 4) (hrex : ∀ r ∈ rex, r.toNat / 16 = 4)
    (hf : ∀ k (hk : k < (prefixBytes osz rex ++ [x]).length),
      (Mem_Fetch (ip + (k : Int)) 8).run σ = .ok (⟨8, (prefixBytes osz rex ++ [x])[k].toBitVec⟩, σ)) :
    (Decode_Legacy_Prefixes ip).run σ =
      .ok ((ctxP σ.ds osz rex, ⟨8, x.toBitVec⟩, ((prefixBytes osz rex).length : Int)), σ) := by
  simp only [Decode_Legacy_Prefixes, Isa.repeatFuel, show List.range 16 = 0 :: 1 :: 2 :: List.range' 3 13 from rfl,
    run_bind, Initial_run σ h, Outcome.bind]
  have hl := Decode_Legacy_Prefix_other σ
  have h66 := Decode_Legacy_Prefix_66 σ
  simp only [Isa.bv] at h66
  have h0 := hf 0 (by cases osz <;> cases rex <;> simp [prefixBytes])
  have h1 := hf 1
  have h2 := hf 2
  cases osz <;> cases rex <;> simp [prefixBytes] at h0 h1 h2
  case false.none =>
    rw [run_forIn_done _ _ _ _ _ (ctxP σ.ds false none, ⟨8, x.toBitVec⟩, 0, false, true)]
    · rfl
    · simp [h0, ctx0, ctxP, matchMask_rex, hr, hl _ x.toBitVec hx, Logic.not, Logic.and]
  case false.some r =>
    rw [run_forIn_yield _ _ _ _ _ (ctxP σ.ds false (some r), ⟨8, r.toBitVec⟩, 1, true, false)]
    · rw [run_forIn_done _ _ _ _ _ (ctxP σ.ds false (some r), ⟨8, x.toBitVec⟩, 1, false, true)]
      · rfl
      · simp [h1, ctx0, ctxP, matchMask_rex, hr, hl _ x.toBitVec hx, Logic.not, Logic.and]
    · simp [h0, ctx0, ctxP, matchMask_rex, (by simpa using hrex r rfl), Logic.not, Logic.and]
  case true.none =>
    rw [run_forIn_yield _ _ _ _ _ (ctxP σ.ds true none, ⟨8, (0x66 : UInt8).toBitVec⟩, 1, true, false)]
    · rw [run_forIn_done _ _ _ _ _ (ctxP σ.ds true none, ⟨8, x.toBitVec⟩, 1, false, true)]
      · rfl
      · simp [h1, ctx0, ctxP, matchMask_rex, hr, hl _ x.toBitVec hx, Logic.not, Logic.and]
    · simp [h0, ctx0, ctxP, matchMask_rex, h66, Logic.not, Logic.and, Clear_REX_Prefix, Instruction_Context.set_osz_prefix_present, Instruction_Context.set_rex_prefix_present, Instruction_Context.set_rex_w, Instruction_Context.set_rex_r3, Instruction_Context.set_rex_x3, Instruction_Context.set_rex_b3]

  case true.some r =>
    rw [run_forIn_yield _ _ _ _ _ (ctxP σ.ds true none, ⟨8, (0x66 : UInt8).toBitVec⟩, 1, true, false)]
    · rw [run_forIn_yield _ _ _ _ _ (ctxP σ.ds true (some r), ⟨8, r.toBitVec⟩, 2, true, false)]
      · rw [run_forIn_done _ _ _ _ _ (ctxP σ.ds true (some r), ⟨8, x.toBitVec⟩, 2, false, true)]
        · rfl
        · simp [h2, ctx0, ctxP, matchMask_rex, hr, hl _ x.toBitVec hx, Logic.not, Logic.and]
      · simp [h1, ctx0, ctxP, matchMask_rex, (by simpa using hrex r rfl), Logic.not, Logic.and]
    · simp [h0, ctx0, ctxP, matchMask_rex, h66, Logic.not, Logic.and, Clear_REX_Prefix, Instruction_Context.set_osz_prefix_present, Instruction_Context.set_rex_prefix_present, Instruction_Context.set_rex_w, Instruction_Context.set_rex_r3, Instruction_Context.set_rex_x3, Instruction_Context.set_rex_b3]

theorem bits_add_add (ip : Bits) (a b : Int) : ip + a + b = ip + (a + b) := by
  obtain ⟨w, v⟩ := ip
  show (⟨w, v + BitVec.ofInt w a + BitVec.ofInt w b⟩ : Bits) = ⟨w, v + BitVec.ofInt w (a + b)⟩
  rw [BitVec.ofInt_add, BitVec.add_assoc]

theorem ctxP_mode64 (ds : Segment) (osz : Bool) (rex : Option UInt8) : (ctxP ds osz rex).is_mode64 = true := by
  cases rex <;> rfl

theorem ctxP_asz (ds : Segment) (osz : Bool) (rex : Option UInt8) : (ctxP ds osz rex).asz_prefix_present = false := by
  cases rex <;> rfl

/-- The operand size the spec's decoder computes from `66` and REX.W. -/
def oszOf (osz : Bool) (rex : Option UInt8) : Int :=
  if (rex.map (·.toNat / 8 % 2 == 1)).getD false then 64 else if osz then 16 else 32

theorem bit_slice (r : UInt8) (i : Nat) :
    BitVec.setWidth 1 (r.toBitVec >>> i) = BitVec.ofNat 1 (r.toNat / 2 ^ i % 2) := by
  apply BitVec.eq_of_toNat_eq
  have := r.toBitVec.isLt
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_ofNat,
    UInt8.toNat_toBitVec]
  omega

theorem rex_w_slice (r : UInt8) :
    ((⟨1, BitVec.setWidth 1 (r.toBitVec >>> 3)⟩ : Bits) = Isa.bv 1 0) ↔ ¬(r.toNat / 8 % 2 = 1) := by
  rw [bit_slice]; simp only [Isa.bv, Bits.mk.injEq, true_and, heq_eq_eq]
  constructor
  · intro hh h1; have := congrArg BitVec.toNat hh; simp at this; omega
  · intro hh; apply BitVec.eq_of_toNat_eq; simp; omega

theorem Operand_Size_run (σ : St) (h : Inv σ) (ds : Segment) (osz : Bool) (rex : Option UInt8) :
    (Operand_Size ((ctxP ds osz rex).set_address_size 64)).run σ = .ok (oszOf osz rex, σ) := by
  cases rex <;>
    simp [Operand_Size, In64 σ h.longMode.2 h.cs64, ctxP, ctx0, oszOf, Decode_REX_Prefix, Logic.or,
      Instruction_Context.set_address_size, Instruction_Context.set_rex_prefix_present, Instruction_Context.set_rex_w,
      Instruction_Context.set_rex_r3, Instruction_Context.set_rex_x3, Instruction_Context.set_rex_b3, rex_w_slice]
  all_goals (try split) <;> simp_all [Isa.bv]

theorem Decode_Prefixes_run (σ : St) (h : Inv σ) (ip : Bits) (osz : Bool) (rex : Option UInt8)
    (map : Instruction_Map) (esc : List UInt8) (hesc : escOf map = some esc) (x : UInt8)
    (hx : (esc ++ [x])[0]!.toNat ∉ legacyPrefixes ++ [0x62, 0xC4, 0xC5, 0xD5])
    (hr : (esc ++ [x])[0]!.toNat / 16 ≠ 4) (hrex : ∀ r ∈ rex, r.toNat / 16 = 4)
    (h0F : map = .Map_Legacy_0 → x.toNat ≠ 0x0F) (hm : map = .Map_Legacy_1 → x.toNat ≠ 0x38 ∧ x.toNat ≠ 0x3A)
    (hf : ∀ k (hk : k < (prefixBytes osz rex ++ esc ++ [x]).length),
      (Mem_Fetch (ip + (k : Int)) 8).run σ = .ok (⟨8, (prefixBytes osz rex ++ esc ++ [x])[k].toBitVec⟩, σ)) :
    (Decode_Prefixes ip).run σ =
      .ok ((((ctxP σ.ds osz rex).set_address_size 64).set_operand_size (oszOf osz rex), map,
        ip + (((prefixBytes osz rex).length + esc.length : Nat) : Int)), σ) := by
  have hne : ∀ (y : UInt8) (n : Nat), n < 256 → y.toNat ≠ n → IsaEq.eq (⟨8, y.toBitVec⟩ : Bits) (Isa.bv 8 n) = false := by
    intro y n hn hyn; simp [IsaEq.eq, checked, Isa.bv]; intro hh; apply hyn
    have := congrArg BitVec.toNat hh; simp at this; omega
  have hpre := Decode_Legacy_Prefixes_run σ h ip osz rex (esc ++ [x])[0]! (by
      intro hh; exact hx (List.mem_append_left _ hh)) hr hrex (by
    intro k hk
    have hk' : k < (prefixBytes osz rex ++ esc ++ [x]).length := by
      cases map <;> simp [escOf] at hesc <;> subst hesc <;> simp at hk ⊢ <;> omega
    rw [hf k hk']
    congr 3
    cases map <;> simp [escOf] at hesc <;> subst hesc
    · simp
    · by_cases hlt : k < (prefixBytes osz rex).length
      · simp [List.getElem_append_left hlt]
      · simp at hk; have : k = (prefixBytes osz rex).length := by omega
        subst this; simp)
  have hy : ∀ n ∈ [0x62, 0xC4, 0xC5, 0xD5],
      IsaEq.eq (⟨8, (esc ++ [x])[0]!.toBitVec⟩ : Bits) (Isa.bv 8 n) = false := by
    intro n hn; exact hne _ _ (by simp at hn; omega) (fun hh => hx (List.mem_append_right _ (hh ▸ hn)))
  simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hy
  simp only [Decode_Prefixes, run_bind, hpre, Outcome.bind, Address_Size, ctxP_mode64, ctxP_asz, ite_true,
    run_pure, Fetch_Extended_Prefix_Bytes, hy.1, hy.2.1, hy.2.2.1, hy.2.2.2, Bool.false_eq_true, ite_false,
    Logic.and, Bool.false_and]
  simp only [Operand_Size_run σ h, Outcome.bind]
  cases map <;> simp [escOf] at hesc <;> subst hesc
  · have h0 := hne x 0x0F (by decide) (h0F rfl)
    simp [Decode_Legacy_Map, h0]
  · have hf1 := hf ((prefixBytes osz rex).length + 1) (by simp)
    simp [List.getElem_append_right] at hf1
    have h0 : IsaEq.eq (⟨8, (0x0F : UInt8).toBitVec⟩ : Bits) (Isa.bv 8 0x0F) = true := by decide
    obtain ⟨h38, h3A⟩ := hm rfl
    have h56 : (⟨8, x.toBitVec⟩ : Bits) ≠ Isa.bv 8 0x38 := by
      have := hne x 0x38 (by decide) h38; simp [IsaEq.eq, checked] at this; exact this
    have h58 : (⟨8, x.toBitVec⟩ : Bits) ≠ Isa.bv 8 0x3A := by
      have := hne x 0x3A (by decide) h3A; simp [IsaEq.eq, checked] at this; exact this
    simp only [Isa.bv, ne_eq, Bits.mk.injEq, true_and, heq_eq_eq] at h56 h58
    simp [Decode_Legacy_Map, bits_add_add, hf1, h56, h58, Isa.bv]
    done



/-- What `decodeForm` needs of an opcode byte `b` in map `map` (escape bytes `esc`): a byte that is
not a prefix and not an escape. -/
def FormEncoding.byteOk (map : Instruction_Map) (esc : List UInt8) (b : Nat) : Bool :=
  let first := ((esc ++ [UInt8.ofNat b])[0]!).toNat
  b < 256 && !(legacyPrefixes ++ [0x62, 0xC4, 0xC5, 0xD5]).contains first && first / 16 != 4 &&
    (map != .Map_Legacy_0 || b != 0x0F) && (map != .Map_Legacy_1 || (b != 0x38 && b != 0x3A))

/-- What `decodeForm` needs of a form's encoding string: an opcode map in scope, opcode bytes that
are not prefixes (all eight of a `+r` opcode, whose base has its low three bits clear), and only a
`66` mandatory prefix. Checked for every form by `FormName.valid`. -/
def FormEncoding.valid (enc : FormEncoding) : Bool :=
  match escOf enc.map with
  | none => false
  | some esc =>
    (List.range (if enc.plusR then 8 else 1)).all (fun k => FormEncoding.byteOk enc.map esc (enc.opcode + k)) &&
    (!enc.plusR || enc.opcode % 8 == 0) &&
    (enc.mandatoryPrefix == none || enc.mandatoryPrefix == some 0x66) &&
    (match enc.modrm with | some (some n) => n < 8 | _ => true)

theorem FormName.valid (f : FormName) : f.encoding.valid = true := by
  cases f <;> rfl

/-- The REX fields are bits. -/
structure Fields.Bits1 (f : Fields) : Prop where
  r : f.rexR ≤ 1
  x : f.rexX ≤ 1
  b : f.rexB ≤ 1

theorem rex_byte (f : Fields) (rex : Option UInt8) (h : f.rex? = some rex) (hb : f.Bits1) :
    (∀ r ∈ rex, r.toNat / 16 = 4) ∧ oszOf f.osz rex = (if f.rexW then 64 else if f.osz then 16 else 32) ∧
    ∀ ds, ((ctxP ds f.osz rex).set_address_size 64).set_operand_size (oszOf f.osz rex) =
      { segment := ds, seg_prefix_present := false, lock_prefix_present := false,
        osz_prefix_present := f.osz, asz_prefix_present := false, rex_prefix_present := rex.isSome,
        vex_prefix_present := false, evex_prefix_present := false, rep_prefix := 0,
        rex2_prefix_present := false, no_track_prefix := false, mode := .IA32e_Mode, is_mode64 := true,
        rex_w := Isa.bv 1 f.rexW.toNat, rex_r3 := Isa.bv 1 f.rexR, rex_r4 := Isa.bv 1 0, rex_x3 := Isa.bv 1 f.rexX,
        rex_x4 := Isa.bv 1 0, rex_b3 := Isa.bv 1 f.rexB, rex_b4 := Isa.bv 1 0, vvvv := Isa.bv 4 0,
        evex_v4 := Isa.bv 1 0, vex_LL := Isa.bv 2 0, vex_pp := Isa.bv 2 0, evex_z := Isa.bv 1 0,
        evex_LLRC := Isa.bv 2 0, evex_b := Isa.bv 1 0, evex_aaa := Isa.bv 3 0, evex_u := Isa.bv 1 0,
        evex_dfv := Isa.bv 4 0, evex_nd := Isa.bv 1 0, evex_nf := Isa.bv 1 0, evex_scc := Isa.bv 4 0,
        operand_size := if f.rexW then 64 else if f.osz then 16 else 32, address_size := 64 } := by
  obtain ⟨hr, hx, hb⟩ := hb
  simp only [Fields.rex?] at h
  split at h
  · simp at h
  · simp only [Option.some.injEq] at h
    subst h
    split
    · rename_i hu
      have hw : f.rexW.toNat ≤ 1 := Bool.toNat_le _
      have hn : (UInt8.ofNat (0x40 + 8 * f.rexW.toNat + 4 * f.rexR + 2 * f.rexX + f.rexB)).toNat =
          64 + 8 * f.rexW.toNat + 4 * f.rexR + 2 * f.rexX + f.rexB := by
        rw [UInt8.toNat_ofNat']; omega
      generalize UInt8.ofNat (0x40 + 8 * f.rexW.toNat + 4 * f.rexR + 2 * f.rexX + f.rexB) = r at hn ⊢
      have hbit : ∀ (i v : Nat), v = (64 + 8 * f.rexW.toNat + 4 * f.rexR + 2 * f.rexX + f.rexB) / 2 ^ i % 2 →
          (Sliceable.slice (⟨8, r.toBitVec⟩ : Bits) (i : Int) 1) = Isa.bv 1 v := by
        intro i v hv
        simp only [Sliceable.slice, checked, Isa.bv]
        show (⟨1, BitVec.setWidth 1 (r.toBitVec >>> i)⟩ : Bits) = _
        rw [bit_slice, hn, hv]
      have h3 : Sliceable.slice (⟨8, r.toBitVec⟩ : Bits) 3 1 = Isa.bv 1 f.rexW.toNat :=
        hbit 3 f.rexW.toNat (by cases f.rexW <;> simp <;> omega)
      have h2 : Sliceable.slice (⟨8, r.toBitVec⟩ : Bits) 2 1 = Isa.bv 1 f.rexR := hbit 2 f.rexR (by omega)
      have h1 : Sliceable.slice (⟨8, r.toBitVec⟩ : Bits) 1 1 = Isa.bv 1 f.rexX := hbit 1 f.rexX (by omega)
      have h0 : Sliceable.slice (⟨8, r.toBitVec⟩ : Bits) 0 1 = Isa.bv 1 f.rexB := hbit 0 f.rexB (by omega)
      refine ⟨by simp; omega, ?_, fun ds => ?_⟩
      · simp only [oszOf, Option.map_some, Option.getD_some, hn]
        cases f.rexW <;> simp <;> omega
      · simp only [ctxP, ctx0, Decode_REX_Prefix, Id.run, Instruction_Context.set_rex_prefix_present,
          Instruction_Context.set_rex_w, Instruction_Context.set_rex_r3, Instruction_Context.set_rex_x3,
          Instruction_Context.set_rex_b3, Instruction_Context.set_address_size, Instruction_Context.set_operand_size]
        simp only [pure]
        rw [h3, h2, h1, h0]
        simp [oszOf, hn]
        cases f.rexW <;> simp <;> omega
    · rename_i hu
      simp only [Bool.or_eq_true, bne_iff_ne, ne_eq, not_or, Decidable.not_not] at hu
      obtain ⟨⟨⟨⟨hw, hR⟩, hX⟩, hB⟩, hn⟩ := hu
      simp at hw
      simp only [hw, hR, hX, hB]
      refine ⟨by simp, by simp [oszOf], fun ds => ?_⟩
      simp [ctxP, ctx0, oszOf, Instruction_Context.set_address_size, Instruction_Context.set_operand_size]

theorem bits64_add (a : BitVec 64) (n : Nat) : (⟨64, a⟩ : Bits) + (n : Int) = ⟨64, a + BitVec.ofNat 64 n⟩ := by
  show (⟨64, _ + BitVec.ofInt 64 (n : Int)⟩ : Bits) = _
  rw [BitVec.ofInt_natCast]

theorem fetch_byte (e : Enc) (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (k : Nat) (hk : k < e.bytes.length) (h15 : k < 15) :
    (Mem_Fetch ((⟨64, p.lower.toBitVec⟩ : Bits) + (k : Int)) 8).run σ = .ok (⟨8, e.bytes[k].toBitVec⟩, σ) := by
  have hf := fetch_placed e p σ h hp hrip k 8 (by simp; omega) (by simp; omega)
  have ha : ((⟨64, p.lower.toBitVec⟩ : Bits) + (k : Int)) = ⟨64, p.lower.toBitVec + BitVec.ofNat 64 k⟩ := by
    show (⟨64, _ + BitVec.ofInt 64 (k : Int)⟩ : Bits) = _
    rw [BitVec.ofInt_natCast]
  rw [ha, hf]
  have hd : (e.bytes.drop k).take ((8 : Int) / 8).toNat = [e.bytes[k]] := by
    simp [List.take_one, List.head?_drop, List.getElem?_eq_getElem hk]
  rw [hd]
  simp

theorem slice8 (x : UInt8) (lo w : Nat) :
    Sliceable.slice (⟨8, x.toBitVec⟩ : Bits) (lo : Int) (w : Int) = ⟨w, BitVec.ofNat w (x.toNat / 2 ^ lo % 2 ^ w)⟩ := by
  simp only [Sliceable.slice, checked, Int.toNat_natCast]
  congr 1
  apply BitVec.eq_of_toNat_eq
  simp [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]

/-- The ModRM byte the encoder emits for `mod`, `reg` and `r/m`. -/
def modrmByte (m r rm : Nat) : UInt8 := UInt8.ofNat (64 * m + 8 * r + rm)

theorem modrm_slices (m r rm : Nat) (hm : m < 4) (hr : r < 8) (hrm : rm < 8) :
    Sliceable.slice (⟨8, (modrmByte m r rm).toBitVec⟩ : Bits) 6 2 = Isa.bv 2 m ∧
    Sliceable.slice (⟨8, (modrmByte m r rm).toBitVec⟩ : Bits) 3 3 = Isa.bv 3 r ∧
    Sliceable.slice (⟨8, (modrmByte m r rm).toBitVec⟩ : Bits) 0 3 = Isa.bv 3 rm := by
  have hn : (modrmByte m r rm).toNat = 64 * m + 8 * r + rm := by
    simp only [modrmByte]; rw [UInt8.toNat_ofNat']; omega
  have s6 : Sliceable.slice (⟨8, (modrmByte m r rm).toBitVec⟩ : Bits) 6 2 = _ := slice8 (modrmByte m r rm) 6 2
  have s3 : Sliceable.slice (⟨8, (modrmByte m r rm).toBitVec⟩ : Bits) 3 3 = _ := slice8 (modrmByte m r rm) 3 3
  have s0 : Sliceable.slice (⟨8, (modrmByte m r rm).toBitVec⟩ : Bits) 0 3 = _ := slice8 (modrmByte m r rm) 0 3
  refine ⟨?_, ?_, ?_⟩
  · rw [s6, hn]; simp only [Isa.bv]; congr 2; omega
  · rw [s3, hn]; simp only [Isa.bv]; congr 2; omega
  · rw [s0, hn]; simp only [Isa.bv]; congr 2; omega

/-- The ModRM byte of `f`, if it has one, as `Fields.finish` emits it. -/
def Fields.modrmBytes (f : Fields) : List UInt8 :=
  (f.modrm.map fun (m, r, rm) => UInt8.ofNat (64 * m + 8 * r + rm)).toList

/-- An encoder's fields agree with form `form`'s encoding string and operand size `os`. -/
structure Fits (form : FormName) (f : Fields) (os : Int) : Prop where
  bits : f.Bits1
  modrmB : ∀ m r rm, f.modrm = some (m, r, rm) → m < 4 ∧ r < 8 ∧ rm < 8
  /-- The opcode byte, plus `k` for a `+r` opcode. -/
  opcode : ∃ esc k, escOf form.encoding.map = some esc ∧ f.opcode = esc ++ [UInt8.ofNat (form.encoding.opcode + k)] ∧
    k < 8 ∧ (form.encoding.plusR = false → k = 0)
  osz : form.encoding.mandatoryPrefix = some 0x66 → f.osz = true
  modrm : match form.encoding.modrm with
    | none => f.modrm = none
    | some none => f.modrm.isSome
    | some (some n) => ∃ m rm, f.modrm = some (m, n, rm)
  mem : ∀ m r rm, f.modrm = some (m, r, rm) → (m = 3 ↔ form.encoding.memory = false)
  size : form.encoding.sizeFor (if f.rexW then 64 else if f.osz then 16 else 32) = os

theorem decodeForm_run (e : Enc) (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ)
    (hrip : σ.rip = p.lower.toBitVec) (rex : Option UInt8) (hrex : e.fields.rex? = some rex) (rest : List UInt8)
    (hbytes : e.bytes = prefixBytes e.fields.osz rex ++ e.fields.opcode ++ e.fields.modrmBytes ++ rest)
    (hip : e.ipOffset = (prefixBytes e.fields.osz rex ++ e.fields.opcode ++ e.fields.modrmBytes).length)
    (hfits : Fits e.form e.fields e.operandSize) :
    (decodeForm e.form).run σ = .ok (e.decode p.lower.toBitVec σ.ds, σ) := by
  obtain ⟨esc, k, hesc, hop, hk8, hk0⟩ := hfits.opcode
  have hv := FormName.valid e.form
  simp only [FormEncoding.valid, hesc, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hv
  obtain ⟨⟨⟨hall, hlow⟩, hmp⟩, hdig⟩ := hv
  have hbk := hall k (by cases hpr : e.form.encoding.plusR <;> simp_all)
  simp only [FormEncoding.byteOk, Bool.and_eq_true, decide_eq_true_eq] at hbk
  obtain ⟨⟨⟨⟨h256, hpre⟩, h4⟩, h0F⟩, h38⟩ := hbk
  have hopc : ((if e.form.encoding.plusR then (e.form.encoding.opcode + k) / 8 == e.form.encoding.opcode / 8
      else e.form.encoding.opcode + k == e.form.encoding.opcode) = true) := by
    cases hpr : e.form.encoding.plusR
    · simp [hk0 hpr]
    · simp only [hpr, Bool.not_true, Bool.false_or, beq_iff_eq] at hlow; simp; omega
  generalize e.form.encoding.opcode + k = b at h256 hpre h4 h0F h38 hop hopc
  obtain ⟨hrx, hosz, hctx⟩ := rex_byte e.fields rex hrex hfits.bits
  have hesc2 : esc.length ≤ 1 := by
    cases hm : e.form.encoding.map <;> rw [hm] at hesc <;> simp [escOf] at hesc <;> subst hesc <;> simp
  have hpl : (prefixBytes e.fields.osz rex).length ≤ 2 := by
    cases e.fields.osz <;> cases rex <;> simp [prefixBytes]
  have hml : e.fields.modrmBytes.length ≤ 1 := by
    cases hm : e.fields.modrm <;> simp [Fields.modrmBytes, hm]
  have hfb : ∀ k (hk : k < (prefixBytes e.fields.osz rex ++ esc ++ [UInt8.ofNat b]).length),
      (Mem_Fetch ((⟨64, p.lower.toBitVec⟩ : Bits) + (k : Int)) 8).run σ =
        .ok (⟨8, (prefixBytes e.fields.osz rex ++ esc ++ [UInt8.ofNat b])[k].toBitVec⟩, σ) := by
    intro k hk
    have hk' : k < e.bytes.length := by rw [hbytes, hop]; simp at hk ⊢; omega
    rw [fetch_byte e p σ h hp hrip k hk' (by simp at hk; omega)]
    congr 3
    simp only [hbytes, hop, ← List.append_assoc]
    rw [List.getElem_append_left (by simp at hk ⊢; omega), List.getElem_append_left (by simp at hk ⊢; omega)]
  have hdp := Decode_Prefixes_run σ h ⟨64, p.lower.toBitVec⟩ e.fields.osz rex e.form.encoding.map esc hesc
    (UInt8.ofNat b) (by simpa using hpre) (by simpa using h4) hrx
    (fun hm => by simp [hm] at h0F; rw [UInt8.toNat_ofNat']; omega)
    (fun hm => by simp [hm] at h38; rw [UInt8.toNat_ofNat']; omega) hfb
  have hfo : (Mem_Fetch ((⟨64, p.lower.toBitVec⟩ : Bits) +
      (((prefixBytes e.fields.osz rex).length + esc.length : Nat) : Int)) 8).run σ =
      .ok (⟨8, (UInt8.ofNat b).toBitVec⟩, σ) := by
    have := hfb ((prefixBytes e.fields.osz rex).length + esc.length) (by simp)
    rw [this]; simp [List.getElem_append_right]
  have hopn : (UInt8.ofNat b).toBitVec.toNat = b := by
    simp only [UInt8.toNat_toBitVec]; rw [UInt8.toNat_ofNat']; omega
  have hob : (UInt8.ofNat b).toBitVec = BitVec.ofNat 8 (b % 256) := by
    apply BitVec.eq_of_toNat_eq; rw [UInt8.toNat_toBitVec, UInt8.toNat_ofNat']; simp
  have hmod := hfits.modrm
  have hsize := hfits.size
  simp only [FormEncoding.sizeFor] at hsize
  have hoszp := hfits.osz
  have hkindF := hfits.mem
  simp only [decodeForm, run_bind, RIP, run_get, run_pure, Outcome.bind, hrip, hdp, beq_self_eq_true, ite_true,
    hctx σ.ds]
  have hmp' : e.form.encoding.mandatoryPrefix = none ∨ e.form.encoding.mandatoryPrefix = some 0x66 := by
    simpa using hmp
  rcases hmp' with hm | hm
  case' inl => rw [hm]
  case' inr => rw [hm, ite_eq_left_of_eq_true _ _ (eq_true (hoszp hm))]
  all_goals
    simp only [run_bind, hfo, Outcome.bind, hopn, hopc, ite_true, bits_add_add]
    cases hmd : e.form.encoding.modrm with
    | none =>
      rw [hmd] at hmod
      have hip' : e.ipOffset = (prefixBytes e.fields.osz rex).length + esc.length + 1 := by
        simp [hip, hop, Fields.modrmBytes, hmod]; omega
      simp only [run_pure]
      rw [show (((prefixBytes e.fields.osz rex).length + esc.length : Nat) : Int) + 1 =
        (((prefixBytes e.fields.osz rex).length + esc.length + 1 : Nat) : Int) by push_cast; rfl, bits64_add, ← hip']
      simp [Enc.decode, Enc.context, hmod, hrex, hop, Isa.bv, hob] <;> simp_all
    | some d =>
      rw [hmd] at hmod hdig
      obtain ⟨m, r, rm, hmr⟩ : ∃ m r rm, e.fields.modrm = some (m, r, rm) := by
        cases d with
        | none => obtain ⟨⟨m, r, rm⟩, hh⟩ := Option.isSome_iff_exists.mp hmod; exact ⟨m, r, rm, hh⟩
        | some n => obtain ⟨m, rm, hh⟩ := hmod; exact ⟨m, n, rm, hh⟩
      obtain ⟨hm4, hr8, hrm8⟩ := hfits.modrmB m r rm hmr
      have hmb : e.fields.modrmBytes = [modrmByte m r rm] := by simp [Fields.modrmBytes, hmr, modrmByte]
      have hip' : e.ipOffset = (prefixBytes e.fields.osz rex).length + esc.length + 1 + 1 := by
        simp [hip, hop, hmb]; omega
      have hfm : (Mem_Fetch ((⟨64, p.lower.toBitVec⟩ : Bits) +
          ((((prefixBytes e.fields.osz rex).length + esc.length : Nat) : Int) + 1)) 8).run σ =
          .ok (⟨8, (modrmByte m r rm).toBitVec⟩, σ) := by
        have hk : (prefixBytes e.fields.osz rex).length + esc.length + 1 < e.bytes.length := by
          simp [hbytes, hop, hmb]; omega
        rw [show (((prefixBytes e.fields.osz rex).length + esc.length : Nat) : Int) + 1 =
          (((prefixBytes e.fields.osz rex).length + esc.length + 1 : Nat) : Int) by push_cast; rfl,
          fetch_byte e p σ h hp hrip _ hk (by omega)]
        congr 2
        have : e.bytes[(prefixBytes e.fields.osz rex).length + esc.length + 1]? = some (modrmByte m r rm) := by
          simp only [hbytes, hop, hmb]
          rw [List.append_assoc, List.append_assoc, List.getElem?_append_right (by omega),
            show (prefixBytes e.fields.osz rex).length + esc.length + 1 - (prefixBytes e.fields.osz rex).length =
              esc.length + 1 by omega, List.append_assoc, List.getElem?_append_right (by omega)]
          simp
        rw [List.getElem?_eq_getElem hk] at this
        rw [Option.some.inj this]
      obtain ⟨s6, s3, s0⟩ := modrm_slices m r rm hm4 hr8 hrm8
      simp only [hfm, run_bind, Outcome.bind, s6, s3, s0]
      have hr' : (modrmByte m r rm).toNat >>> 3 % 8 = r := by
        simp only [modrmByte]; rw [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]; omega
      have hkind : ((modrmByte m r rm).toNat >>> 6 % 4 != 3) = e.form.encoding.memory := by
        have hm' : (modrmByte m r rm).toNat >>> 6 % 4 = m := by
          simp only [modrmByte]; rw [UInt8.toNat_ofNat', Nat.shiftRight_eq_div_pow]; omega
        have hk := hkindF m r rm hmr
        rw [hm']; cases hme : e.form.encoding.memory <;> simp_all
      cases d
      case' some n =>
        obtain ⟨m', rm', hh⟩ := hmod
        rw [hmr] at hh; cases hh
      all_goals
        rw [show (((prefixBytes e.fields.osz rex).length + esc.length : Nat) : Int) + 1 + 1 =
          (((prefixBytes e.fields.osz rex).length + esc.length + 1 + 1 : Nat) : Int) by push_cast; omega,
          bits64_add, ← hip']
        simp [Enc.decode, Enc.context, hmr, hrex, hop, Isa.bv, hob] <;> simp_all

-- The encoder's encodings fit their forms

/-- Bounds on a place's register number or `/digit`. -/
def Place.ok : Place → Prop
  | .reg n _ _ | .rmReg n _ _ | .opReg n _ _ => n < 16
  | .digit n => n < 8
  | _ => True

/-- What is known about a ModRM byte: absent (`none`), present (`some none`), or present with
`reg = n` (`some (some n)`). The same shape as `FormEncoding.modrm`. -/
def ModrmAbs : Option (Option Nat) → Option (Nat × Nat × Nat) → Prop
  | none, m => m = none
  | some none, m => m.isSome
  | some (some n), m => ∃ mo rm, m = some (mo, n, rm)

/-- What `Place.apply` does to the ModRM byte, in `ModrmAbs` terms. -/
def Place.shape (s : Option (Option Nat)) : Place → Option (Option Nat)
  | .reg .. => some none
  | .digit n => some (some n)
  | .rmReg .. | .rmMem _ => some (s.getD none)
  | .opReg .. | .imm _ => s

/-- What `Place.apply` does to the opcode bytes. -/
def Place.opcode (op : List UInt8) : Place → List UInt8
  | .opReg n _ _ => setLow op n
  | _ => op

def Place.isOpReg : Place → Bool | .opReg .. => true | _ => false

/-- The REX fields are bits and the ModRM fields fit. -/
structure Fields.Good (f : Fields) : Prop where
  bits : f.Bits1
  modrmB : ∀ m r rm, f.modrm = some (m, r, rm) → m < 4 ∧ r < 8 ∧ rm < 8

theorem Reg64.num_lt (r : Reg64) : r.num < 16 := by cases r <;> decide

theorem dispFields_lt (nb : Nat) (wide : Bool) (d : Int) : (dispFields nb wide d).1 < 3 := by
  simp only [dispFields]; split
  · decide
  · split <;> simp

theorem memFields_bounds (val : Val) (wide : Bool) (m : AddrExpr) (mod rm b x : Nat) (tail : List UInt8)
    (h : memFields val wide m = some (mod, rm, b, x, tail)) : mod < 3 ∧ rm < 8 ∧ b ≤ 1 ∧ x ≤ 1 := by
  obtain ⟨base, idx, disp⟩ := m
  simp only [memFields] at h
  cases hv : val disp
  · simp [hv] at h
  rename_i d
  simp only [hv] at h
  by_cases hf : fitsSigned 32 d.toInt = true <;> simp [hf, guard, failure] at h
  rcases base with _ | bb | _
  · simp at h
  · have hd := dispFields_lt bb.num wide d.toInt
    have hb := Reg64.num_lt bb
    rcases idx with _ | ⟨i, sc⟩
    · by_cases h4 : bb.num % 8 = 4 <;> simp [h4] at h <;> obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h <;> omega
    · have hi := Reg64.num_lt i
      have hi' : (i != Reg64.rsp) = true := by
        cases hh : (i != Reg64.rsp)
        · simp [hh] at h
        · rfl
      simp only [hi', ite_true] at h
      simp at h
      obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h; omega
  · rcases idx with _ | _ <;> simp at h
    obtain ⟨rfl, rfl, rfl, rfl, -⟩ := h; omega

/-- What `Place.apply` says about `ModRM.r/m`: a memory operand (`some true`), a register
(`some false`), or not yet placed (`none`). -/
def Place.kind (k : Option Bool) : Place → Option Bool
  | .rmReg .. => some false
  | .rmMem _ => some true
  | _ => k

/-- `k` describes the `mod` field of `m`: memory exactly when `mod` is not 3. -/
def KindAbs (k : Option Bool) (m : Option (Nat × Nat × Nat)) : Prop :=
  ∀ b, k = some b → ∃ mo r rm, m = some (mo, r, rm) ∧ (mo = 3 ↔ b = false)

theorem ModrmAbs.getD (s : Option (Option Nat)) (m : Option (Nat × Nat × Nat)) (hs : ModrmAbs s m) (mo rm : Nat) :
    ModrmAbs (some (s.getD none)) (some (mo, (m.getD (0, 0, 0)).2.1, rm)) := by
  rcases s with _ | _ | n
  · simp [ModrmAbs]
  · simp [ModrmAbs]
  · obtain ⟨mo', rm', rfl⟩ := hs; exact ⟨mo, rm, rfl⟩

theorem Place.apply_good (val : Val) (wide : Bool) (p : Place) (f f' : Fields) (hp : p.ok) (hf : f.Good)
    (h : p.apply val wide f = some f') :
    f'.Good ∧ f'.opcode = p.opcode f.opcode ∧ f'.osz = f.osz ∧ f'.rexW = f.rexW ∧
      (∀ s, ModrmAbs s f.modrm → ModrmAbs (p.shape s) f'.modrm) ∧
      ∀ k, KindAbs k f.modrm → KindAbs (p.kind k) f'.modrm := by
  have hg := hf.modrmB (f.modrm.getD (0, 0, 0)).1 (f.modrm.getD (0, 0, 0)).2.1 (f.modrm.getD (0, 0, 0)).2.2
  have hg' : f.modrm.isSome → _ := fun hs => hg (by cases hm : f.modrm <;> simp_all)
  obtain ⟨⟨hr, hx, hb⟩, hmB⟩ := hf
  cases p with
  | reg n need no =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    simp only [Place.ok] at hp
    refine ⟨⟨⟨by simp; omega, hx, hb⟩, ?_⟩, rfl, rfl, rfl, fun s _ => by simp [Place.shape, ModrmAbs], ?_⟩
    · intro m r rm hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
      cases hmo : f.modrm <;> simp_all <;> omega
    · intro k hk b hb'
      obtain ⟨mo, r, rm, hm, hiff⟩ := hk b hb'
      exact ⟨mo, n % 8, rm, by simp [hm], hiff⟩
  | rmReg n need no =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    simp only [Place.ok] at hp
    refine ⟨⟨⟨hr, hx, by simp; omega⟩, ?_⟩, rfl, rfl, rfl, fun s hs => ModrmAbs.getD s _ hs _ _, ?_⟩
    · intro m r rm hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
      cases hmo : f.modrm <;> simp_all <;> omega
    · intro k _ b hb'
      simp only [Place.kind, Option.some.injEq] at hb'; subst hb'
      exact ⟨3, _, _, rfl, by simp⟩
  | rmMem a =>
    simp only [Place.apply] at h
    cases hmf : memFields val wide a with
    | none => simp [hmf] at h
    | some v =>
      obtain ⟨mod, rm, b, x, tail⟩ := v
      obtain ⟨h1, h2, h3, h4⟩ := memFields_bounds val wide a mod rm b x tail hmf
      simp only [hmf] at h
      have h : _ = f' := Option.some.inj h; subst h
      refine ⟨⟨⟨hr, h4, h3⟩, ?_⟩, rfl, rfl, rfl, fun s hs => ModrmAbs.getD s _ hs _ _, ?_⟩
      · intro m r rm' hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
        cases hmo : f.modrm <;> simp_all <;> omega
      · intro k _ b hb'
        simp only [Place.kind, Option.some.injEq] at hb'; subst hb'
        exact ⟨mod, _, _, rfl, by simp; omega⟩
  | opReg n need no =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    simp only [Place.ok] at hp
    exact ⟨⟨⟨hr, hx, by simp; omega⟩, hmB⟩, rfl, rfl, rfl, fun s hs => hs, fun k hk => hk⟩
  | digit n =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    simp only [Place.ok] at hp
    refine ⟨⟨⟨hr, hx, hb⟩, ?_⟩, rfl, rfl, rfl, fun s _ => ⟨_, _, rfl⟩, ?_⟩
    · intro m r rm hm; simp only [Option.some.injEq, Prod.mk.injEq] at hm; obtain ⟨rfl, rfl, rfl⟩ := hm
      cases hmo : f.modrm <;> simp_all <;> omega
    · intro k hk b hb'
      obtain ⟨mo, r, rm, hm, hiff⟩ := hk b hb'
      exact ⟨mo, n, rm, by simp [hm], hiff⟩
  | imm bs =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    exact ⟨⟨⟨hr, hx, hb⟩, hmB⟩, rfl, rfl, rfl, fun s hs => hs, fun k hk => hk⟩


theorem foldlM_good (val : Val) (wide : Bool) :
    ∀ (ps : List Place) (f f' : Fields) (s : Option (Option Nat)) (k : Option Bool), (∀ p ∈ ps, p.ok) →
      f.Good → ModrmAbs s f.modrm → KindAbs k f.modrm → ps.foldlM (Place.apply val wide) f = some f' →
      f'.Good ∧ f'.opcode = ps.foldl Place.opcode f.opcode ∧ f'.osz = f.osz ∧ f'.rexW = f.rexW ∧
        ModrmAbs (ps.foldl Place.shape s) f'.modrm ∧ KindAbs (ps.foldl Place.kind k) f'.modrm
  | [], f, f', s, k, _, hf, hs, hk, h => by
    simp only [List.foldlM_nil] at h; cases h; exact ⟨hf, rfl, rfl, rfl, hs, hk⟩
  | p :: ps, f, f', s, k, hok, hf, hs, hk, h => by
    simp only [List.foldlM_cons] at h
    cases hp : p.apply val wide f with
    | none => simp [hp] at h
    | some g =>
      simp only [hp] at h
      obtain ⟨hg, ho, hz, hw, hm, hkd⟩ := Place.apply_good val wide p f g (hok p (by simp)) hf hp
      obtain ⟨hg', ho', hz', hw', hm', hk'⟩ :=
        foldlM_good val wide ps g f' (p.shape s) (p.kind k) (fun q hq => hok q (by simp [hq])) hg (hm s hs)
          (hkd k hk) h
      refine ⟨hg', ?_, hz'.trans hz, hw'.trans hw, hm', hk'⟩
      rw [ho', ho]; rfl

theorem setLow_plus (esc : List UInt8) (b k n : Nat) (hb : b % 8 = 0) (hk : k < 8) (h256 : b + 7 < 256) :
    setLow (esc ++ [UInt8.ofNat (b + k)]) n = esc ++ [UInt8.ofNat (b + n % 8)] := by
  simp only [setLow, List.dropLast_concat, List.getLast?_concat, Option.getD_some, UInt8.toNat_ofNat']
  congr 3
  rw [Nat.mod_eq_of_lt (by omega)]
  omega

/-- The opcode bytes after the places of a `+r` row: each `+r` place sets the low three bits of the
opcode byte. -/
theorem opcode_fold (esc : List UInt8) (b : Nat) (hb : b % 8 = 0) (h256 : b + 7 < 256) :
    ∀ (ps : List Place) (k : Nat), k < 8 → ∃ k', k' < 8 ∧
      ps.foldl Place.opcode (esc ++ [UInt8.ofNat (b + k)]) = esc ++ [UInt8.ofNat (b + k')]
  | [], k, hk => ⟨k, hk, rfl⟩
  | p :: ps, k, hk => by
    cases p with
    | opReg n _ _ =>
      simp only [List.foldl_cons, Place.opcode]
      rw [setLow_plus esc b k n hb hk h256]
      exact opcode_fold esc b hb h256 ps (n % 8) (Nat.mod_lt _ (by decide))
    | _ => exact opcode_fold esc b hb h256 ps k hk

/-- Without a `+r` place, the places leave the opcode bytes alone. -/
theorem opcode_fold_none (op : List UInt8) :
    ∀ (ps : List Place), ps.any Place.isOpReg = false → ps.foldl Place.opcode op = op
  | [], _ => rfl
  | p :: ps, h => by
    cases p <;> simp only [List.any_cons, Place.isOpReg, Bool.true_or, Bool.false_or, reduceCtorEq] at h <;>
      exact opcode_fold_none op ps h

/-- Form encoding `enc`'s ModRM requirement holds of any ModRM byte of shape `sh`. -/
def Covers : Option (Option Nat) → Option (Option Nat) → Prop
  | none, none => True
  | some none, some _ => True
  | some (some n), some (some k) => n = k
  | _, _ => False

theorem ModrmAbs.of_covers (enc sh : Option (Option Nat)) (m : Option (Nat × Nat × Nat)) (hc : Covers enc sh)
    (h : ModrmAbs sh m) : ModrmAbs enc m := by
  rcases enc with _ | _ | n <;> rcases sh with _ | _ | k <;> simp_all [Covers, ModrmAbs]
  all_goals first | (obtain ⟨_, _, rfl⟩ := h; rfl) | (obtain ⟨_, _, rfl⟩ := h; exact ⟨_, _, rfl⟩) | skip

theorem finish_shape (f : Fields) (form : FormName) (os : Int) (e : Enc) (h : f.finish form os = some e) :
    ∃ rex, f.rex? = some rex ∧ e.form = form ∧ e.fields = f ∧ e.operandSize = os ∧
      e.bytes = prefixBytes f.osz rex ++ f.opcode ++ f.modrmBytes ++ (f.tail ++ f.imm) ∧
      e.ipOffset = (prefixBytes f.osz rex ++ f.opcode ++ f.modrmBytes).length := by
  simp only [Fields.finish] at h
  cases hr : f.rex? with
  | none => simp [hr] at h
  | some rex =>
    simp only [hr] at h
    cases h
    exact ⟨rex, rfl, rfl, rfl, rfl, by simp [prefixBytes, Fields.modrmBytes], by simp [prefixBytes, Fields.modrmBytes]⟩

/-- What a row needs for its encodings to fit its form. -/
structure Row.Ok (r : Row) : Prop where
  places : ∀ p ∈ r.places, p.ok
  base : r.base.Good
  baseModrm : r.base.modrm = none
  opcode : ∃ esc, escOf r.form.encoding.map = some esc ∧ r.base.opcode = esc ++ [UInt8.ofNat r.form.encoding.opcode]
  /-- A `+r` place only in a `+r` form. -/
  plusR : r.places.any Place.isOpReg = true → r.form.encoding.plusR = true
  osz : r.form.encoding.mandatoryPrefix = some 0x66 → r.base.osz = true
  modrm : Covers r.form.encoding.modrm (r.places.foldl Place.shape none)
  kind : r.form.encoding.modrm.isSome → r.places.foldl Place.kind none = some r.form.encoding.memory
  size : r.form.encoding.sizeFor (if r.base.rexW then 64 else if r.base.osz then 16 else 32) = r.operandSize

theorem Row.fits (val : Val) (wide : Bool) (r : Row) (e : Enc) (h : r.encode val wide = some e) (hr : r.Ok) :
    ∃ rex rest, e.fields.rex? = some rex ∧
      e.bytes = prefixBytes e.fields.osz rex ++ e.fields.opcode ++ e.fields.modrmBytes ++ rest ∧
      e.ipOffset = (prefixBytes e.fields.osz rex ++ e.fields.opcode ++ e.fields.modrmBytes).length ∧
      Fits e.form e.fields e.operandSize := by
  simp only [Row.encode] at h
  cases hf : r.places.foldlM (Place.apply val wide) r.base with
  | none => simp [hf] at h
  | some f =>
    simp only [hf] at h
    obtain ⟨rex, hrex, hform, hfld, hos, hb, hip⟩ := finish_shape f r.form r.operandSize e h
    obtain ⟨hg, ho, hz, hw, hm, hk⟩ :=
      foldlM_good val wide r.places r.base f none none hr.places hr.base (by simp [ModrmAbs, hr.baseModrm])
        (by simp [KindAbs]) hf
    have h' := ModrmAbs.of_covers _ _ _ hr.modrm hm
    rw [hform, hfld, hos]
    refine ⟨rex, f.tail ++ f.imm, hrex, hb, hip, hg.bits, hg.modrmB, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨esc, hesc, hop⟩ := hr.opcode
      rw [ho, hop]
      cases hpr : r.form.encoding.plusR
      · have h0 : r.places.any Place.isOpReg = false := by
          cases hh : r.places.any Place.isOpReg
          · rfl
          · exact absurd (hr.plusR hh) (by simp [hpr])
        exact ⟨esc, 0, hesc, by rw [opcode_fold_none _ _ h0]; simp, by decide, fun _ => rfl⟩
      · have hv := FormName.valid r.form
        simp only [FormEncoding.valid, hesc, hpr, Bool.and_eq_true, List.all_eq_true, List.mem_range, ite_true,
          Bool.not_true, Bool.false_or, beq_iff_eq] at hv
        obtain ⟨⟨⟨hall, hlow⟩, -⟩, -⟩ := hv
        have h7 := hall 7 (by decide)
        simp only [FormEncoding.byteOk, Bool.and_eq_true, decide_eq_true_eq] at h7
        obtain ⟨k', hk', hf⟩ := opcode_fold esc r.form.encoding.opcode hlow h7.1.1.1.1 r.places 0 (by decide)
        exact ⟨esc, k', hesc, by simpa using hf, hk', by simp⟩
    · rw [hz]; exact hr.osz
    · revert h'; cases r.form.encoding.modrm with
      | none => exact id
      | some x => cases x <;> exact id
    · intro m rg rm hmr
      have hsome : r.form.encoding.modrm.isSome := by
        revert h'; cases r.form.encoding.modrm with
        | none => intro h'; simp [ModrmAbs, hmr] at h'
        | some x => intro _; rfl
      obtain ⟨mo, r', rm', hm', hiff⟩ := hk _ (hr.kind hsome)
      rw [hmr] at hm'; cases hm'; exact hiff
    · rw [hw, hz]; exact hr.size


@[simp] theorem FormName.kind_digits (f : FormName) (ps : List Place) (k : Option Bool) :
    (f.digits ++ ps).foldl Place.kind k = ps.foldl Place.kind k := by
  simp only [FormName.digits]; split <;> rfl

@[simp] theorem FormName.isOpReg_digits (f : FormName) (ps : List Place) :
    (f.digits ++ ps).any Place.isOpReg = ps.any Place.isOpReg := by
  simp only [FormName.digits]; split <;> rfl

/-- A form's row is `Ok` given what only its places determine: their bounds, a `+r` place only in a
`+r` form, and a ModRM byte of the form's shape and kind. The rest comes from the encoding string. -/
theorem formRow_ok (form : FormName) (osz rexW : Bool) (ps : List Place) (hps : ∀ p ∈ ps, p.ok)
    (hpr : ps.any Place.isOpReg = true → form.encoding.plusR = true)
    (hm : Covers form.encoding.modrm ((form.digits ++ ps).foldl Place.shape none))
    (hk : form.encoding.modrm.isSome → ps.foldl Place.kind none = some form.encoding.memory) :
    (formRow form osz rexW ps).Ok := by
  have hv := FormName.valid form
  simp only [FormEncoding.valid] at hv
  obtain ⟨esc, hesc⟩ : ∃ esc, escOf form.encoding.map = some esc := by
    cases h : escOf form.encoding.map with
    | none => simp [h] at hv
    | some esc => exact ⟨esc, rfl⟩
  simp only [hesc, Bool.and_eq_true] at hv
  refine ⟨?_, ⟨⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, fun _ _ _ h => nomatch h⟩, rfl,
    ⟨esc, hesc, by simp [formRow, FormName.opcodeBytes, hesc]⟩, ?_, ?_, hm, ?_, rfl⟩
  · intro p hp
    simp only [formRow, List.mem_append] at hp
    rcases hp with hp | hp
    · simp only [FormName.digits] at hp
      split at hp
      · rename_i n hn
        simp only [List.mem_singleton] at hp; subst hp
        simp only [hn, decide_eq_true_eq] at hv
        exact hv.2
      · exact absurd hp List.not_mem_nil
    · exact hps p hp
  · simp only [formRow, FormName.isOpReg_digits]; exact hpr
  · intro h; simp only [formRow] at h ⊢; simp [h]
  · simp only [formRow, FormName.kind_digits]; exact hk

theorem Place.ok_ofReg {w} (r : Reg w) : (Place.ofReg r).ok := by
  cases r with
  | low r w => cases w <;> exact Reg64.num_lt r
  | _ => show _ < 16; decide

theorem Place.ok_ofRm {w} (o : RegOrMem w) : (Place.ofRm o).ok := by
  cases o with
  | reg r => cases r with
    | low r w => cases w <;> exact Reg64.num_lt r
    | _ => show _ < 16; decide
  | mem m => trivial

@[simp] theorem Place.shape_ofRm {w} (o : RegOrMem w) (s) : (Place.ofRm o).shape s = some (s.getD none) := by
  cases o <;> rfl
@[simp] theorem Place.shape_ofReg {w} (r : Reg w) (s) : (Place.ofReg r).shape s = some none := rfl
@[simp] theorem Place.kind_ofRm {w} (o : RegOrMem w) (k) : (Place.ofRm o).kind k = some (isMem o) := by
  cases o <;> rfl
@[simp] theorem Place.kind_ofReg {w} (r : Reg w) (k) : (Place.ofReg r).kind k = k := rfl
@[simp] theorem Place.isOpReg_ofRm {w} (o : RegOrMem w) : (Place.ofRm o).isOpReg = false := by cases o <;> rfl
@[simp] theorem Place.isOpReg_ofReg {w} (r : Reg w) : (Place.ofReg r).isOpReg = false := rfl
@[simp] theorem Place.isOpReg_ofOpReg {w} (r : Reg w) : (Place.ofOpReg r).isOpReg = true := rfl
@[simp] theorem Place.shape_ofOpReg {w} (r : Reg w) (s) : (Place.ofOpReg r).shape s = s := rfl
@[simp] theorem Place.kind_ofOpReg {w} (r : Reg w) (k) : (Place.ofOpReg r).kind k = k := rfl

theorem Place.ok_ofOpReg {w} (r : Reg w) : (Place.ofOpReg r).ok := by
  cases r with
  | low r w => cases w <;> exact Reg64.num_lt r
  | _ => show _ < 16; decide

/-- Close `ps.any Place.isOpReg = true → form.encoding.plusR = true` for a concrete form. -/
macro "plusROk" : tactic => `(tactic| (
  intro h
  first
    | rfl
    | (simp only [List.any_cons, List.any_nil, Place.isOpReg_ofRm, Place.isOpReg_ofReg, Bool.or_false,
        Bool.false_or] at h
       simp [Place.isOpReg] at h)))


/-- Close a `Row.Ok` goal for a row with a concrete form and concrete places but the operands. -/
macro "rowOk" : tactic => `(tactic| (
  apply formRow_ok
  · try simp only [List.forall_mem_cons, List.forall_mem_nil, Place.ok_ofReg, Place.ok_ofRm, Place.ok_ofOpReg]
    try simp_all [Place.ok]
  · plusROk
  · try simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, Place.shape_ofReg, Place.shape_ofRm,
      Place.shape_ofOpReg]
    try simp only [Place.shape, Option.getD_some, Option.getD_none]
    first | exact True.intro | rfl
  · intro h
    first
      | exact absurd h (by simp only [Bool.not_eq_true]; rfl)
      | (try simp only [List.foldl_cons, List.foldl_nil, Place.kind_ofReg, Place.kind_ofRm, Place.kind_ofOpReg]
         try simp only [Place.kind, isMem]
         rfl)))

/-- `∀ r ∈ aluRows op val w dst src, r.Ok`, for a concrete `AluOp` `op` (unfolded by `simp`). -/
macro "aluRowsOk " op:ident : tactic => `(tactic| (
  intro val w dst src
  cases w <;> rcases dst with d | m <;> rcases src with (s | s) | c <;>
    simp only [aluRows, $op:ident, isMem, ite_true, ite_false, Bool.false_eq_true, List.forall_mem_cons]
  all_goals try split
  all_goals try (rename_i short full _; cases short)
  all_goals try split
  all_goals try simp only [List.forall_mem_cons, Option.toList, List.map_cons, List.map_nil, and_true,
    List.nil_append, List.cons_append, implies_true, List.not_mem_nil, false_imp_iff]
  all_goals repeat' apply And.intro
  all_goals first
    | rowOk
    | (rename_i hc; exact absurd hc (by decide))
    | (intro x hx; split at hx <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hx <;>
        first | (subst hx; rowOk) | exact absurd hx id)))

theorem alu_rows_ok_add : ∀ (val : Val) (w : Width) (dst : Dst w) (src : Operand w),
    ∀ r ∈ aluRows .add val w dst src, r.Ok := by aluRowsOk AluOp.add

theorem alu_rows_ok_sub : ∀ (val : Val) (w : Width) (dst : Dst w) (src : Operand w),
    ∀ r ∈ aluRows .sub val w dst src, r.Ok := by aluRowsOk AluOp.sub

theorem alu_rows_ok_adc : ∀ (val : Val) (w : Width) (dst : Dst w) (src : Operand w),
    ∀ r ∈ aluRows .adc val w dst src, r.Ok := by aluRowsOk AluOp.adc

theorem alu_rows_ok_sbb : ∀ (val : Val) (w : Width) (dst : Dst w) (src : Operand w),
    ∀ r ∈ aluRows .sbb val w dst src, r.Ok := by aluRowsOk AluOp.sbb

theorem alu_rows_ok_and : ∀ (val : Val) (w : Width) (dst : Dst w) (src : Operand w),
    ∀ r ∈ aluRows .and val w dst src, r.Ok := by aluRowsOk AluOp.and

theorem alu_rows_ok_or : ∀ (val : Val) (w : Width) (dst : Dst w) (src : Operand w),
    ∀ r ∈ aluRows .or val w dst src, r.Ok := by aluRowsOk AluOp.or

theorem alu_rows_ok_xor : ∀ (val : Val) (w : Width) (dst : Dst w) (src : Operand w),
    ∀ r ∈ aluRows .xor val w dst src, r.Ok := by aluRowsOk AluOp.xor

theorem alu_rows_ok_cmp : ∀ (val : Val) (w : Width) (dst : Dst w) (src : Operand w),
    ∀ r ∈ aluRows .cmp val w dst src, r.Ok := by aluRowsOk AluOp.cmp

theorem alu_rows_ok (op : AluOp) (hop : op ∈ [.add, .sub, .adc, .sbb, .and, .or, .xor, .cmp]) (val : Val)
    (w : Width) (dst : Dst w) (src : Operand w) : ∀ r ∈ aluRows op val w dst src, r.Ok := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact alu_rows_ok_add val w dst src
  · exact alu_rows_ok_sub val w dst src
  · exact alu_rows_ok_adc val w dst src
  · exact alu_rows_ok_sbb val w dst src
  · exact alu_rows_ok_and val w dst src
  · exact alu_rows_ok_or val w dst src
  · exact alu_rows_ok_xor val w dst src
  · exact alu_rows_ok_cmp val w dst src

theorem mul_rows_ok (w : Width) (src : RegOrMem w) : ∀ r ∈ mulRows w src, r.Ok := by
  intro r hr
  simp only [mulRows, List.mem_singleton] at hr; subst hr
  cases w <;> rcases src with s | m <;> rowOk

theorem un_rows_ok (op : UnOp) (hop : op ∈ [.inc, .dec, .neg, .not]) (w : Width) (dst : RegOrMem w) :
    ∀ r ∈ unRows op w dst, r.Ok := by
  intro r hr
  simp only [unRows, List.mem_singleton] at hr; subst hr
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hop
  rcases hop with rfl | rfl | rfl | rfl <;> cases w <;> rcases dst with s | m <;>
    simp only [UnOp.inc, UnOp.dec, UnOp.neg, UnOp.not] <;> rowOk

theorem test_rows_ok (val : Val) (w : Width) (a : RegOrMem w) (b : Operand w) : ∀ r ∈ testRows val w a b, r.Ok := by
  intro r hr
  cases w <;> rcases a with d | m <;> rcases b with (s | s) | c <;>
    simp only [testRows, isMem, show (Width.W8 == Width.W8) = true from rfl,
      show (Width.W16 == Width.W8) = false from rfl, show (Width.W32 == Width.W8) = false from rfl,
      show (Width.W64 == Width.W8) = false from rfl, ite_true, ite_false, Bool.false_eq_true,
      List.mem_cons, List.not_mem_nil, or_false] at hr
  all_goals (try split at hr) <;>
    (try simp only [List.mem_cons, List.not_mem_nil, or_false, List.mem_append] at hr)
  all_goals first
    | (subst hr; rowOk)
    | (rcases hr with hr | hr
       · subst hr; rowOk
       · split at hr <;> simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> subst hr <;> rowOk)

theorem shld_rows_ok (val : Val) (w : Width) (dst : Dst w) (src : Reg w) (count : ShiftCountExpr) :
    ∀ r ∈ shldRows val w dst src count, r.Ok := by
  intro r hr
  cases w <;> rcases dst with d | m <;> rcases count with _ | c <;>
    simp only [shldRows, isMem, show (Width.W8 == Width.W8) = true from rfl,
      show (Width.W16 == Width.W8) = false from rfl, show (Width.W32 == Width.W8) = false from rfl,
      show (Width.W64 == Width.W8) = false from rfl, ite_true, ite_false, Bool.false_eq_true,
      List.not_mem_nil] at hr
  all_goals (try split at hr) <;> (try split at hr) <;> simp at hr
  all_goals first | (subst hr; rowOk) | (obtain ⟨-, rfl⟩ := hr; rowOk)

theorem jcc_rows_ok (cc : CondCode) (rel : Option Int64) : ∀ r ∈ jccRows cc rel, r.Ok := by
  intro r hr
  rcases rel with _ | rel
  · simp [jccRows] at hr
  simp only [jccRows, List.mem_append] at hr
  rcases hr with hr | hr <;> split at hr <;> simp at hr <;> obtain ⟨f, hf, rfl⟩ := hr <;>
    cases cc <;> (have h := hf.symm; simp only [CondCode.formStem] at h; cases h; rowOk)

theorem paddd_rows_ok (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) : ∀ r ∈ padddRows aw dst src, r.Ok := by
  intro r hr
  rcases aw with _ | _ | _ <;> rcases dst with (d | d | d) | m <;> simp only [padddRows] at hr
  all_goals try exact absurd hr (List.not_mem_nil)
  split at hr
  · rename_i hd
    rcases src with ⟨s⟩ | m
    · rcases s with ⟨s⟩
      by_cases hs : s.num < 16 <;> simp [hs] at hr
      subst hr; rowOk
    · simp [Option.toList] at hr; subst hr; rowOk
  · exact absurd hr List.not_mem_nil


theorem mov_rows_ok (val : Val) (w : Width) (dst : Dst w) (src : Operand w) : ∀ r ∈ movRows val w dst src, r.Ok := by
  intro r hr
  cases w <;> rcases dst with d | m <;> rcases src with (s | s) | c <;>
    simp only [movRows, isMem, show (Width.W8 == Width.W8) = true from rfl,
      show (Width.W16 == Width.W8) = false from rfl, show (Width.W32 == Width.W8) = false from rfl,
      show (Width.W64 == Width.W8) = false from rfl, show (Width.W64 == Width.W64) = true from rfl,
      show (Width.W8 == Width.W64) = false from rfl, show (Width.W16 == Width.W64) = false from rfl,
      show (Width.W32 == Width.W64) = false from rfl, ite_true, ite_false, Bool.false_eq_true,
      List.mem_cons, List.not_mem_nil, or_false] at hr
  all_goals first
    | (rcases hr with rfl | rfl <;> rowOk)
    | (subst hr; rowOk)
    | exact absurd hr id
    | skip
  all_goals
    split at hr
    · exact absurd hr List.not_mem_nil
    simp only [List.mem_append] at hr
    rcases hr with hr | hr
    · split at hr
      · exact absurd hr List.not_mem_nil
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr; rowOk
    · first
        | exact absurd hr List.not_mem_nil
        | (simp only [List.mem_map, Option.mem_toList] at hr; obtain ⟨_, _, rfl⟩ := hr; rowOk)

theorem movx_rows_ok (sx : Bool) (w w' : Width) (dst : Dst w) (src : RegOrMem w') :
    ∀ r ∈ movxRows sx w w' dst src, r.Ok := by
  intro r hr
  rcases dst with d | m
  · cases sx <;> cases w <;> cases w' <;> rcases src with s | s <;>
      simp only [movxRows, isMem, Option.toList, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hr <;> subst hr <;> rowOk
  · simp [movxRows] at hr

theorem lea_rows_ok (w : Width) (dst : Reg w) (m : AddrExpr) : ∀ r ∈ leaRows w dst m, r.Ok := by
  intro r hr
  cases w <;> simp [leaRows] at hr <;> obtain ⟨h, rfl⟩ := hr <;> first | exact absurd h (by decide) | rowOk

theorem bswap_rows_ok (w : Width) (dst : Reg w) : ∀ r ∈ bswapRows w dst, r.Ok := by
  intro r hr
  cases w <;> simp only [bswapRows, show (Width.W8 == Width.W32 || Width.W8 == Width.W64) = false from rfl,
    show (Width.W16 == Width.W32 || Width.W16 == Width.W64) = false from rfl,
    show (Width.W32 == Width.W32 || Width.W32 == Width.W64) = true from rfl,
    show (Width.W64 == Width.W32 || Width.W64 == Width.W64) = true from rfl, ite_true, ite_false,
    Bool.false_eq_true, List.mem_cons, List.not_mem_nil, or_false] at hr
  all_goals first | exact absurd hr id | (subst hr; rowOk)

theorem cmov_rows_ok (cc : CondCode) (w : Width) (dst : Reg w) (src : RegOrMem w) : ∀ r ∈ cmovRows cc w dst src, r.Ok := by
  intro r hr
  cases w <;> simp only [cmovRows, show (Width.W8 == Width.W8) = true from rfl,
      show (Width.W16 == Width.W8) = false from rfl, show (Width.W32 == Width.W8) = false from rfl,
      show (Width.W64 == Width.W8) = false from rfl, ite_true, ite_false, Bool.false_eq_true,
      List.not_mem_nil, List.mem_map, Option.mem_toList] at hr
  all_goals obtain ⟨f, hf, rfl⟩ := hr
  all_goals rcases src with s | s <;>
    cases cc <;> (have h := hf.symm; simp only [CondCode.stem, isMem] at h; cases h; rowOk)

theorem set_rows_ok (cc : CondCode) (w : Width) (dst : Dst w) : ∀ r ∈ setRows cc w dst, r.Ok := by
  intro r hr
  cases w <;> simp only [setRows, show (Width.W8 != Width.W8) = false from rfl,
      show (Width.W16 != Width.W8) = true from rfl, show (Width.W32 != Width.W8) = true from rfl,
      show (Width.W64 != Width.W8) = true from rfl, ite_true, ite_false, Bool.false_eq_true,
      List.not_mem_nil, List.mem_map, Option.mem_toList] at hr
  all_goals obtain ⟨f, hf, rfl⟩ := hr
  all_goals rcases dst with s | s <;>
    cases cc <;> (have h := hf.symm; simp only [CondCode.stem, isMem] at h; cases h; rowOk)


theorem push_rows_ok (val : Val) (w : Width) (src : Operand w) : ∀ r ∈ pushRows val w src, r.Ok := by
  intro r hr
  cases w <;> rcases src with (s | m) | c <;>
    simp (config := {decide := true}) only [pushRows, List.mem_cons, List.not_mem_nil, or_false,
      ite_true, ite_false] at hr
  all_goals first
    | exact absurd hr id
    | (rcases hr with rfl | rfl <;> rowOk)
    | (subst hr; rowOk)
    | skip
  all_goals
    split at hr
    · exact absurd hr List.not_mem_nil
    simp only [List.mem_append, List.mem_map, Option.mem_toList, List.mem_cons, List.not_mem_nil, or_false] at hr
    rcases hr with ⟨_, _, rfl⟩ | rfl <;> rowOk

theorem pop_rows_ok (w : Width) (dst : Dst w) : ∀ r ∈ popRows w dst, r.Ok := by
  intro r hr
  cases w <;> rcases dst with d | m <;>
    simp (config := {decide := true}) only [popRows, List.mem_cons, List.not_mem_nil, or_false,
      ite_true, ite_false] at hr
  all_goals first
    | exact absurd hr id
    | (rcases hr with rfl | rfl <;> rowOk)
    | (subst hr; rowOk)

theorem branch_rows_ok (val : Val) (call : Bool) (t : RelRegOrMem) : ∀ r ∈ branchRows val call t, r.Ok := by
  intro r hr
  rcases t with c | d | m
  · simp only [branchRows] at hr
    split at hr
    · exact absurd hr List.not_mem_nil
    simp only [List.mem_append] at hr
    rcases hr with hr | hr <;> split at hr <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr <;> subst hr <;> cases call <;> rowOk
  all_goals
    simp only [branchRows, List.mem_cons, List.not_mem_nil, or_false] at hr; subst hr
    cases call <;> rowOk

theorem rows_ok (i : Instr) (val : Val) : ∀ r ∈ rows i val, r.Ok := by
  rcases i with ⟨aw, w, op⟩ | ⟨aw, w, op⟩
  · cases aw
    case W64 =>
      cases op
      case add => exact alu_rows_ok_add _ _ _ _
      case sub => exact alu_rows_ok_sub _ _ _ _
      case adc => exact alu_rows_ok_adc _ _ _ _
      case sbb => exact alu_rows_ok_sbb _ _ _ _
      case and => exact alu_rows_ok_and _ _ _ _
      case or => exact alu_rows_ok_or _ _ _ _
      case xor => exact alu_rows_ok_xor _ _ _ _
      case cmp => exact alu_rows_ok_cmp _ _ _ _
      case inc => exact un_rows_ok .inc (by simp) _ _
      case dec => exact un_rows_ok .dec (by simp) _ _
      case neg => exact un_rows_ok .neg (by simp) _ _
      case not => exact un_rows_ok .not (by simp) _ _
      case mul => exact mul_rows_ok _ _
      case test => exact test_rows_ok _ _ _ _
      case shld => exact shld_rows_ok _ _ _ _ _
      case jcc => exact jcc_rows_ok _ _
      case mov => exact mov_rows_ok _ _ _ _
      case movsx => exact movx_rows_ok true _ _ _ _
      case movzx => exact movx_rows_ok false _ _ _ _
      case lea => exact lea_rows_ok _ _ _
      case cmovcc => exact cmov_rows_ok _ _ _ _
      case setcc => exact set_rows_ok _ _ _
      case bswap => exact bswap_rows_ok _ _
      case push => exact push_rows_ok _ _ _
      case pop => exact pop_rows_ok _ _
      case jmp => exact branch_rows_ok _ false _
      case call => exact branch_rows_ok _ true _
      case ret => intro r hr; simp only [rows, List.mem_singleton] at hr; subst hr; rowOk
      case cld => intro r hr; simp only [rows, List.mem_singleton] at hr; subst hr; rowOk
      case std => intro r hr; simp only [rows, List.mem_singleton] at hr; subst hr; rowOk
      all_goals intro r hr; simp [rows] at hr
    all_goals intro r hr; simp [rows] at hr
  · cases aw
    case W64 =>
      cases op
      case paddd => exact paddd_rows_ok _ _ _
      all_goals intro r hr; simp [rows] at hr
    all_goals intro r hr; simp [rows] at hr

/-- Every encoding the encoder produces is laid out as `decodeForm_run` needs and fits its form. -/
theorem encode_fits (i : Instr) (choice : Nat) (val : Val) (e : Enc) (he : encode i choice val = some e) :
    ∃ rex rest, e.fields.rex? = some rex ∧
      e.bytes = prefixBytes e.fields.osz rex ++ e.fields.opcode ++ e.fields.modrmBytes ++ rest ∧
      e.ipOffset = (prefixBytes e.fields.osz rex ++ e.fields.opcode ++ e.fields.modrmBytes).length ∧
      Fits e.form e.fields e.operandSize := by
  obtain ⟨r, hr, wide, hm⟩ := mem_encodings (mem_of_encode he)
  exact Row.fits val wide r e hm (rows_ok i val r hr)

theorem Sdm.run_eq [Labels] (i : Instr) (choice : Nat) (val : Val) (e : Enc) (he : encode i choice val = some e)
    (p : Std.Rco Int64) (σ : St) (h : Inv σ) (hp : Placed e p σ) (hrip : σ.rip = p.lower.toBitVec) :
    Sdm.run e σ = Sdm.runAt e p.lower.toBitVec σ := by
  obtain ⟨rex, rest, hrex, hbytes, hip, hfits⟩ := encode_fits i choice val e he
  have hd := decodeForm_run e p (resetStep σ) (Inv_resetStep σ h) ⟨hp.1, hp.2, hp.3⟩ hrip rex hrex rest hbytes hip
    hfits
  simp only [Sdm.run, Sdm.runAt, step, run_bind, run_Branch_Taken_write, run_modify, Outcome.bind]
  rw [show ({ σ with branchTaken := false, defaultErrorCode := 0 } : St) = resetStep σ from rfl, hd]
  rfl

end KrakenSDM.Spec
