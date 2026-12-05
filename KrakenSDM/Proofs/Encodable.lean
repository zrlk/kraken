module

public import KrakenSDM.Encodable

/-!
# The encoder covers exactly the encodable instructions

`encodings_ne_nil_iff`: the encoder produces an encoding of `i` exactly when `i` is in scope and an
assembler accepts it (`Instr.inScope`, `Instr.isEncodable`), under any one valuation of its
constants. That alone does not make the theorems non-vacuous where a constant depends on the
instruction's own length; `Placeable` (proved in `Proofs/Placeable.lean`) covers that.

The proof follows the encoder: a row encodes when each operand fits and the REX rule holds for the
row as a whole (`Row.encode_isSome'`), which `rexInfo` computes operand by operand. Each operand's
contribution is then stated in Kraken's terms (`Place.info_ofReg`, `Place.info_ofRm`), and each
instruction's rows are checked against `isEncodable`.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem memFields_isSome (val : Val) (wide : Bool) (m : AddrExpr) :
    (memFields val wide m).isSome = (m.inScope && m.ok val) := by
  obtain ⟨base, idx, disp⟩ := m
  simp only [memFields, AddrExpr.inScope, AddrExpr.ok]
  cases val disp with
  | none => rcases base with _ | _ | _ <;> rcases idx with _ | _ <;> simp [Option.bind]
  | some d =>
    by_cases hf : fitsSigned 32 d.toInt = true <;>
      rcases base with _ | _ | _ <;> rcases idx with _ | ⟨i, sc⟩ <;>
      simp [hf, guard, Option.bind, failure] <;> split <;> simp_all

/-- What a memory operand contributes: REX.B and REX.X bits. -/
theorem memFields_rex (val : Val) (wide : Bool) (m : AddrExpr) (mod rm b x : Nat) (tail : List UInt8)
    (h : memFields val wide m = some (mod, rm, b, x, tail)) : (b != 0 || x != 0) = m.needsRex := by
  obtain ⟨base, idx, disp⟩ := m
  have hb : ∀ r : Reg64, (r.num / 8 != 0) = decide (8 ≤ r.num) := by intro r; cases r <;> decide
  simp only [memFields, AddrExpr.needsRex] at h ⊢
  cases hv : val disp
  · simp [hv] at h
  rename_i d
  simp only [hv] at h
  by_cases hf : fitsSigned 32 d.toInt = true <;> simp [hf, guard, failure] at h
  rcases base with _ | bb | _
  · simp at h
  · rcases idx with _ | ⟨i, sc⟩
    · by_cases h4 : bb.num % 8 = 4 <;> simp [h4] at h <;> obtain ⟨-, -, rfl, rfl, -⟩ := h <;>
        simpa using hb bb
    · have hi' : (i != Reg64.rsp) = true := by
        cases hh : (i != Reg64.rsp)
        · simp [hh] at h
        · rfl
      simp only [hi', ite_true] at h
      simp at h
      obtain ⟨-, -, rfl, rfl, -⟩ := h; simp [hb]
  · rcases idx with _ | _ <;> simp at h
    obtain ⟨-, -, rfl, rfl, -⟩ := h; rfl

/-- The REX prefix the fields need. -/
def rexUsed (f : Fields) : Bool := f.rexW || f.rexR != 0 || f.rexX != 0 || f.rexB != 0 || f.needRex

theorem finish_isSome (f : Fields) (form : FormName) (n : Int) :
    (f.finish form n).isSome = !(rexUsed f && f.noRex) := by
  simp only [Fields.finish, Fields.rex?, rexUsed]
  split
  · rename_i h; simp [Option.bind, h]
  · rename_i h
    show (some _ : Option Enc).isSome = _
    cases hu : (f.rexW || f.rexR != 0 || f.rexX != 0 || f.rexB != 0 || f.needRex) <;>
      cases hn : f.noRex <;> simp_all

/-- A row succeeds exactly when every operand fits and the REX rule holds for the result. -/
theorem Row.encode_isSome (val : Val) (wide : Bool) (r : Row) :
    (r.encode val wide).isSome = match r.places.foldlM (Place.apply val wide) r.base with
      | some f => !(rexUsed f && f.noRex) | none => false := by
  simp only [Row.encode]
  cases r.places.foldlM (Place.apply val wide) r.base <;> simp [Option.bind, finish_isSome]

/-- The fields that decide the REX prefix. -/
def Fields.rexPart (f : Fields) : Bool × Nat × Nat × Nat × Bool × Bool :=
  (f.rexW, f.rexR, f.rexX, f.rexB, f.needRex, f.noRex)

theorem memFields_wide (val : Val) (wide : Bool) (m : AddrExpr) :
    (memFields val wide m).map (fun (_, _, b, x, _) => (b, x)) =
      (memFields val false m).map (fun (_, _, b, x, _) => (b, x)) := by
  obtain ⟨base, idx, disp⟩ := m
  simp only [memFields]
  cases val disp with
  | none => rfl
  | some d =>
    by_cases hf : fitsSigned 32 d.toInt = true <;> simp [hf, guard, failure, Option.bind]
    rcases base with _ | b | _ <;> rcases idx with _ | ⟨i, sc⟩ <;> simp
    · split <;> simp
    · cases i != Reg64.rsp <;> simp

/-- The displacement size (`wide`) changes `mod` and the displacement bytes only, not what decides
the REX prefix. -/
theorem Place.apply_wide (val : Val) (wide : Bool) (p : Place) (f g : Fields) (h : f.rexPart = g.rexPart) :
    (p.apply val wide f).map Fields.rexPart = (p.apply val false g).map Fields.rexPart := by
  simp only [Fields.rexPart, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  cases p with
  | rmMem m =>
    have hm := memFields_wide val wide m
    simp only [Place.apply]
    cases hw : memFields val wide m <;> cases hf : memFields val false m <;> rw [hw, hf] at hm <;>
      simp_all [Option.bind, Fields.rexPart]
  | _ => simp [Place.apply, Fields.rexPart, h1, h2, h3, h4, h5, h6]

theorem foldl_wide (val : Val) (wide : Bool) (ps : List Place) (f g : Fields) (h : f.rexPart = g.rexPart) :
    (ps.foldlM (Place.apply val wide) f).map Fields.rexPart =
      (ps.foldlM (Place.apply val false) g).map Fields.rexPart := by
  induction ps generalizing f g with
  | nil => simpa using h
  | cons p ps ih =>
    have hp := Place.apply_wide val wide p f g h
    simp only [List.foldlM_cons]
    cases ha : p.apply val wide f <;> cases hb : p.apply val false g <;> rw [ha, hb] at hp <;>
      simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at hp
    · rfl
    · exact ih _ _ hp

/-- Whether a row encodes does not depend on the displacement size, so the encodability proofs
look at the shortest one. -/
theorem Row.encode_isSome_wide (val : Val) (r : Row) :
    (r.encode val true).isSome = (r.encode val false).isSome := by
  rw [Row.encode_isSome, Row.encode_isSome]
  have h := foldl_wide val true r.places r.base r.base rfl
  cases ha : r.places.foldlM (Place.apply val true) r.base <;>
    cases hb : r.places.foldlM (Place.apply val false) r.base <;> rw [ha, hb] at h <;>
    simp only [Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at h
  simp only [Fields.rexPart, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  simp [rexUsed, h1, h2, h3, h4, h5, h6]

/-- What the operands of a row add to the REX decision: whether REX is needed, and whether it is
forbidden. -/
structure RexInfo where
  need : Bool
  forbid : Bool

/-- An operand's contribution, or `none` if it cannot be encoded. -/
def Place.info (val : Val) : Place → Option RexInfo
  | .reg n need no => some ⟨decide (8 ≤ n) || need, no⟩
  | .rmReg n need no => some ⟨decide (8 ≤ n) || need, no⟩
  | .rmMem m => if m.inScope && m.ok val then some ⟨m.needsRex, false⟩ else none
  | .opReg n need no => some ⟨decide (8 ≤ n) || need, no⟩
  | .digit _ => some ⟨false, false⟩
  | .imm _ => some ⟨false, false⟩

def RexInfo.add (val : Val) (a : RexInfo) (p : Place) : Option RexInfo :=
  (p.info val).map fun i => ⟨a.need || i.need, a.forbid || i.forbid⟩

def Place.usesR : Place → Bool | .reg .. => true | _ => false
def Place.usesB : Place → Bool | .rmReg .. | .rmMem _ | .opReg .. => true | _ => false

/-- The REX bits a place sets are still clear in `f`. -/
def Place.fresh (p : Place) (f : Fields) : Prop :=
  (p.usesR → f.rexR = 0) ∧ (p.usesB → f.rexB = 0 ∧ f.rexX = 0)

theorem ne_zero_div8 (n : Nat) : (n / 8 != 0) = decide (8 ≤ n) := by
  by_cases h : 8 ≤ n
  · have : n / 8 ≠ 0 := by omega
    simp [this, h]
  · have : n / 8 = 0 := by omega
    simp [this, h]

theorem Place.apply_step (val : Val) (wide : Bool) (p : Place) (f : Fields) (h : p.fresh f) :
    match p.apply val wide f, (⟨rexUsed f, f.noRex⟩ : RexInfo).add val p with
    | some f', some i => rexUsed f' = i.need ∧ f'.noRex = i.forbid
    | none, none => True
    | _, _ => False := by
  obtain ⟨hR, hB⟩ := h
  cases p with
  | reg n need no =>
    simp only [Place.usesR, forall_const] at hR
    simp [Place.apply, RexInfo.add, Place.info, rexUsed, hR, ne_zero_div8]
    cases f.rexW <;> cases decide (8 ≤ n) <;> cases need <;> simp
  | rmReg n need no =>
    obtain ⟨hb, hx⟩ := hB rfl
    simp [Place.apply, RexInfo.add, Place.info, rexUsed, hb, hx, ne_zero_div8]
    cases f.rexW <;> cases decide (8 ≤ n) <;> cases need <;> simp
  | rmMem m =>
    obtain ⟨hb, hx⟩ := hB rfl
    have hs := memFields_isSome val wide m
    simp only [Place.apply, RexInfo.add, Place.info]
    cases hr : memFields val wide m with
    | none =>
      rw [hr] at hs
      simp [Option.bind, ← hs]
    | some v =>
      obtain ⟨mod, rm, b, x, tail⟩ := v
      have hbx := memFields_rex val wide m mod rm b x tail hr
      rw [hr] at hs
      simp only [Option.isSome_some] at hs
      simp [Option.bind, ← hs, rexUsed, hb, hx, ← hbx]
      cases f.rexW <;> cases f.rexR != 0 <;> cases f.needRex <;> cases b != 0 <;> cases x != 0 <;> simp
  | opReg n need no =>
    obtain ⟨hb, hx⟩ := hB rfl
    simp [Place.apply, RexInfo.add, Place.info, rexUsed, hb, hx, ne_zero_div8]
    cases f.rexW <;> cases decide (8 ≤ n) <;> cases need <;> simp
  | digit n => simp [Place.apply, RexInfo.add, Place.info, rexUsed]
  | imm bs => simp [Place.apply, RexInfo.add, Place.info, rexUsed]

/-- Two places of one row set different REX bits. -/
def Place.disjoint (p q : Place) : Prop := ¬(p.usesR ∧ q.usesR) ∧ ¬(p.usesB ∧ q.usesB)

theorem Place.apply_keeps (val : Val) (wide : Bool) (p q : Place) (f f' : Fields)
    (h : p.apply val wide f = some f') (hq : q.fresh f)
    (hd : p.disjoint q) : q.fresh f' := by
  obtain ⟨hR, hB⟩ := hq
  obtain ⟨dR, dB⟩ := hd
  cases p with
  | reg n need no =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    refine ⟨fun hu => absurd ⟨rfl, hu⟩ dR, fun hu => hB hu⟩
  | rmReg n need no =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    exact ⟨fun hu => hR hu, fun hu => absurd ⟨rfl, hu⟩ dB⟩
  | rmMem m =>
    simp only [Place.apply, Option.bind_eq_bind] at h
    cases hr : memFields val wide m <;> simp [hr, Option.bind] at h
    subst h
    exact ⟨fun hu => hR hu, fun hu => absurd ⟨rfl, hu⟩ dB⟩
  | opReg n need no =>
    simp only [Place.apply, Option.some.injEq] at h; subst h
    exact ⟨fun hu => hR hu, fun hu => absurd ⟨rfl, hu⟩ dB⟩
  | digit n =>
    simp only [Place.apply, Option.some.injEq] at h; subst h; exact ⟨hR, hB⟩
  | imm bs =>
    simp only [Place.apply, Option.some.injEq] at h; subst h; exact ⟨hR, hB⟩

/-- The REX decision for a list of places, starting from `a`; `none` if one cannot be encoded. -/
def rexInfo (val : Val) (a : RexInfo) (ps : List Place) : Option RexInfo := ps.foldlM (RexInfo.add val) a

theorem foldl_apply (val : Val) (wide : Bool) (ps : List Place) (f : Fields) (hf : ∀ q ∈ ps, q.fresh f)
    (hd : ps.Pairwise Place.disjoint) :
    match ps.foldlM (Place.apply val wide) f, rexInfo val ⟨rexUsed f, f.noRex⟩ ps with
    | some f', some i => rexUsed f' = i.need ∧ f'.noRex = i.forbid
    | none, none => True
    | _, _ => False := by
  induction ps generalizing f with
  | nil => simp [rexInfo]
  | cons p ps ih =>
    have hs := Place.apply_step val wide p f (hf p (by simp))
    simp only [List.foldlM_cons, rexInfo]
    cases ha : p.apply val wide f <;> cases hi : (⟨rexUsed f, f.noRex⟩ : RexInfo).add val p <;> rw [ha, hi] at hs <;>
      simp only at hs
    · simp [Option.bind]
    · rename_i f' i
      obtain ⟨h1, h2⟩ := hs
      have := ih f' (fun q hq => Place.apply_keeps val wide p q f f' ha (hf q (by simp [hq]))
        (List.rel_of_pairwise_cons hd hq)) hd.of_cons
      simp only [rexInfo] at this ⊢
      rw [show (i : RexInfo) = ⟨rexUsed f', f'.noRex⟩ by cases i; simp_all]
      exact this

/-- A row encodes exactly when its operands fit and the REX rule holds. -/
theorem Row.encode_isSome' (val : Val) (wide : Bool) (r : Row) (hf : ∀ q ∈ r.places, q.fresh r.base)
    (hd : r.places.Pairwise Place.disjoint) :
    (r.encode val wide).isSome = match rexInfo val ⟨rexUsed r.base, r.base.noRex⟩ r.places with
      | some i => !(i.need && i.forbid) | none => false := by
  have h := foldl_apply val wide r.places r.base hf hd
  rw [Row.encode_isSome]
  revert h
  cases r.places.foldlM (Place.apply val wide) r.base <;> cases rexInfo val ⟨rexUsed r.base, r.base.noRex⟩ r.places <;>
    simp only [imp_self, false_implies]
  rintro ⟨h1, h2⟩; rw [h1, h2]

theorem regNum_needsRex {w} (r : Reg w) : r.needsRex = (decide (8 ≤ (regNum r).1) || (regNum r).2.1) := by
  cases r with
  | low r w => cases w <;> cases r <;> decide
  | _ => decide

theorem regNum_isHigh {w} (r : Reg w) : r.isHigh = (regNum r).2.2 := by
  cases r with
  | low r w => cases w <;> rfl
  | _ => rfl

@[simp] theorem Place.info_ofReg {w} (val : Val) (r : Reg w) : (Place.ofReg r).info val = some ⟨r.needsRex, r.isHigh⟩ := by
  simp [Place.ofReg, Place.info, regNum_needsRex, regNum_isHigh]

@[simp] theorem Place.info_ofRm {w} (val : Val) (o : RegOrMem w) :
    (Place.ofRm o).info val = if o.inScope && o.ok val then some ⟨o.needsRex, o.isHigh⟩ else none := by
  cases o <;> simp [Place.ofRm, Place.info, regNum_needsRex, regNum_isHigh, RegOrMem.inScope, RegOrMem.ok,
    RegOrMem.needsRex, RegOrMem.isHigh]

@[simp] theorem Place.info_digit (val : Val) (n : Nat) : (Place.digit n).info val = some ⟨false, false⟩ := rfl
@[simp] theorem Place.info_imm (val : Val) (bs : List UInt8) : (Place.imm bs).info val = some ⟨false, false⟩ :=
  rfl

@[simp] theorem Place.usesR_ofReg {w} (r : Reg w) : (Place.ofReg r).usesR = true := rfl
@[simp] theorem Place.usesB_ofReg {w} (r : Reg w) : (Place.ofReg r).usesB = false := rfl
@[simp] theorem Place.usesR_ofRm {w} (o : RegOrMem w) : (Place.ofRm o).usesR = false := by cases o <;> rfl
@[simp] theorem Place.usesB_ofRm {w} (o : RegOrMem w) : (Place.ofRm o).usesB = true := by cases o <;> rfl

@[simp] theorem Place.usesR_digits (f : FormName) : ∀ p ∈ f.digits, p.usesR = false := by
  simp only [FormName.digits]; split <;> simp [Place.usesR]
@[simp] theorem Place.usesB_digits (f : FormName) : ∀ p ∈ f.digits, p.usesB = false := by
  simp only [FormName.digits]; split <;> simp [Place.usesB]

theorem rexInfo_digits (val : Val) (a : RexInfo) (f : FormName) (ps : List Place) :
    rexInfo val a (f.digits ++ ps) = rexInfo val a ps := by
  simp only [FormName.digits]; split <;> simp [rexInfo, RexInfo.add, Place.info]

/-- A form's row encodes exactly when its operands fit and the REX rule holds. -/
theorem formRow_encode_isSome (val : Val) (form : FormName) (osz rexW : Bool) (ps : List Place)
    (hd : ps.Pairwise Place.disjoint) :
    ((formRow form osz rexW ps).encode val false).isSome =
      match rexInfo val ⟨rexW, false⟩ ps with | some i => !(i.need && i.forbid) | none => false := by
  have hd' : (form.digits ++ ps).Pairwise Place.disjoint := by
    refine List.pairwise_append.mpr ⟨?_, hd, fun p hp q _ => ?_⟩
    · simp only [FormName.digits]; split <;> simp
    · simp [Place.disjoint, Place.usesR_digits form p hp, Place.usesB_digits form p hp]
  rw [Row.encode_isSome' _ _ _ (fun q _ => ⟨fun _ => rfl, fun _ => ⟨rfl, rfl⟩⟩) hd']
  simp only [formRow, rexInfo_digits]
  cases rexW <;> rfl

/-- A row built by `row` encodes exactly when its operands fit and the REX rule holds. -/
theorem row_encode_isSome (val : Val) (w : Width) (form : FormName) (ps : List Place)
    (hd : ps.Pairwise Place.disjoint) :
    ((row w form ps).encode val false).isSome =
      match rexInfo val ⟨w == .W64, false⟩ ps with | some i => !(i.need && i.forbid) | none => false :=
  formRow_encode_isSome val form _ _ ps hd

/-- The same for `row64` and `row0`, which never set `REX.W`. -/
theorem row64_encode_isSome (val : Val) (w : Width) (form : FormName) (ps : List Place)
    (hd : ps.Pairwise Place.disjoint) :
    ((row64 w form ps).encode val false).isSome =
      match rexInfo val ⟨false, false⟩ ps with | some i => !(i.need && i.forbid) | none => false :=
  formRow_encode_isSome val form _ _ ps hd

theorem row0_encode_isSome (val : Val) (form : FormName) (ps : List Place) (hd : ps.Pairwise Place.disjoint) :
    ((row0 form ps).encode val false).isSome =
      match rexInfo val ⟨false, false⟩ ps with | some i => !(i.need && i.forbid) | none => false :=
  formRow_encode_isSome val form _ _ ps hd

/-- `encodings` is non-empty exactly when some row encodes, with the shortest displacement. -/
theorem encodings_isEmpty (i : Instr) (val : Val) :
    (encodings i val).isEmpty = !((rows i val).any fun r => (r.encode val false).isSome) := by
  simp only [encodings]
  induction rows i val with
  | nil => rfl
  | cons r rs ih =>
    have happ : ∀ (a b : List Enc), (a ++ b).isEmpty = (a.isEmpty && b.isEmpty) := by
      intro a b; cases a <;> simp
    rw [List.flatMap_cons, happ, ih, List.any_cons]
    have hw := Row.encode_isSome_wide val r
    simp only [Row.encodings]
    cases h0 : r.encode val false <;> cases h1 : r.encode val true <;> simp_all <;> split <;> simp

/-- The REX decision of a row whose operands are `[digit or nothing] ++ [reg?] ++ [rm] ++ [imm?]`,
in Kraken's terms. -/
theorem rexInfo_ofRm {w} (val : Val) (a : RexInfo) (o : RegOrMem w) :
    rexInfo val a [.ofRm o] = if o.inScope && o.ok val then some ⟨a.need || o.needsRex, a.forbid || o.isHigh⟩ else none := by
  simp only [rexInfo, List.foldlM, RexInfo.add, Place.info_ofRm]
  cases o.inScope && o.ok val <;> rfl

theorem rexInfo_cons_digit (val : Val) (a : RexInfo) (n : Nat) (ps : List Place) :
    rexInfo val a (.digit n :: ps) = rexInfo val ⟨a.need, a.forbid⟩ ps := by
  simp [rexInfo, List.foldlM, RexInfo.add, Place.info_digit]

theorem rexInfo_cons_reg {w} (val : Val) (a : RexInfo) (r : Reg w) (ps : List Place) :
    rexInfo val a (.ofReg r :: ps) = rexInfo val ⟨a.need || r.needsRex, a.forbid || r.isHigh⟩ ps := by
  simp [rexInfo, List.foldlM, RexInfo.add, Place.info_ofReg]

theorem rexInfo_imm (val : Val) (a : RexInfo) (bs : List UInt8) : rexInfo val a [.imm bs] = some a := by
  simp [rexInfo, List.foldlM, RexInfo.add, Place.info_imm]

theorem rexInfo_append (val : Val) (a : RexInfo) (ps qs : List Place) :
    rexInfo val a (ps ++ qs) = (rexInfo val a ps).bind fun b => rexInfo val b qs := by
  simp [rexInfo, List.foldlM_append]

theorem rexInfo_ofRm_imm {w} (val : Val) (a : RexInfo) (o : RegOrMem w) (bs : List UInt8) :
    rexInfo val a [.ofRm o, .imm bs] =
      if o.inScope && o.ok val then some ⟨a.need || o.needsRex, a.forbid || o.isHigh⟩ else none := by
  rw [show [Place.ofRm o, .imm bs] = [.ofRm o] ++ [.imm bs] from rfl, rexInfo_append, rexInfo_ofRm]
  cases o.inScope && o.ok val <;> simp [rexInfo_imm]

theorem mul_encodable (w : Width) (src : RegOrMem w) (val : Val) :
    (encodings (.regular .W64 w (.mul src)) val).isEmpty =
      !((Instr.regular .W64 w (.mul src)).inScope && (Instr.regular .W64 w (.mul src)).isEncodable val) := by
  rw [encodings_isEmpty]
  simp only [rows, mulRows, List.any_cons, List.any_nil, Bool.or_false]
  rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]),
    rexInfo_ofRm]
  simp only [Instr.inScope, Instr.isEncodable, rexOk]
  cases src.inScope <;> cases src.ok val <;> cases src.isHigh <;> cases src.needsRex <;> cases w <;> rfl

/-- `inc`, `dec`, `neg` and `not`: a `/digit` and `ModRM.r/m`, like `mul`. -/
theorem un_encodable (op : UnOp) (w : Width) (src : RegOrMem w) (val : Val)
    (mk : RegOrMem w → Operation w) (hrows : ∀ v, rows (.regular .W64 w (mk src)) v = unRows op w src)
    (hscope : (Instr.regular .W64 w (mk src)).inScope = src.inScope)
    (henc : (Instr.regular .W64 w (mk src)).isEncodable val = (src.ok val && rexOk w src.needsRex src.isHigh)) :
    (encodings (.regular .W64 w (mk src)) val).isEmpty =
      !((Instr.regular .W64 w (mk src)).inScope && (Instr.regular .W64 w (mk src)).isEncodable val) := by
  rw [encodings_isEmpty, hrows, hscope, henc]
  simp only [unRows, List.any_cons, List.any_nil, Bool.or_false]
  rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]),
    rexInfo_ofRm]
  simp only [rexOk]
  cases src.inScope <;> cases src.ok val <;> cases src.isHigh <;> cases src.needsRex <;> cases w <;> rfl

theorem rexInfo_reg_rm {w w'} (val : Val) (a : RexInfo) (r : Reg w) (o : RegOrMem w') :
    rexInfo val a [.ofReg r, .ofRm o] = if o.inScope && o.ok val then
      some ⟨a.need || r.needsRex || o.needsRex, a.forbid || r.isHigh || o.isHigh⟩ else none := by
  rw [rexInfo_cons_reg, rexInfo_ofRm]

theorem rexInfo_reg_mem {w} (val : Val) (a : RexInfo) (r : Reg w) (m : AddrExpr) :
    rexInfo val a [.ofReg r, .rmMem m] = if m.inScope && m.ok val then
      some ⟨a.need || r.needsRex || m.needsRex, a.forbid || r.isHigh⟩ else none := by
  rw [rexInfo_cons_reg, show Place.rmMem m = Place.ofRm (w := .W64) (.mem m) from rfl, rexInfo_ofRm]
  simp [RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh]

theorem immFields_isSome (w : Width) (v : Int64) : (immFields w v).isSome = immOk w (some v) := by
  simp only [immFields, immOk]
  by_cases h : w == .W64 <;> simp only [h, ite_true, ite_false, Bool.false_eq_true]
  · by_cases hc : fitsSigned 32 v.toInt = true <;> simp [guard, Option.bind, failure, hc]
  · by_cases hc : -(2 ^ (w.bits - 1) : Int) ≤ v.toInt ∧ v.toInt < 2 ^ w.bits <;>
      simp [guard, Option.bind, failure, hc] <;> simp_all

/-- The two-operand ALU operations, which `aluRows` encodes. -/
def AluInstr (w : Width) (mk : Dst w → Operand w → Operation w) (op : AluOp) : Prop :=
  ∀ dst src val, rows (.regular .W64 w (mk dst src)) val = aluRows op val w dst src ∧
    (Instr.regular .W64 w (mk dst src)).inScope =
      (dst.inScope && (match src with | .regOrMem s => s.inScope | .imm _ => true)) ∧
    (∀ s, (Instr.regular .W64 w (mk dst (.regOrMem s))).isEncodable val =
      (!(isMem dst && isMem s) && dst.ok val && s.ok val &&
        rexOk w (dst.needsRex || s.needsRex) (dst.isHigh || s.isHigh))) ∧
    (∀ c, (Instr.regular .W64 w (mk dst (.imm c))).isEncodable val =
      (immOk w (val c) && dst.ok val && rexOk w dst.needsRex dst.isHigh))

theorem AluInstr.add (w : Width) : AluInstr w .add .add := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem AluInstr.sub (w : Width) : AluInstr w .sub .sub := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem AluInstr.adc (w : Width) : AluInstr w .adc .adc := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem AluInstr.sbb (w : Width) : AluInstr w .sbb .sbb := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem AluInstr.and (w : Width) : AluInstr w .and .and := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem AluInstr.or (w : Width) : AluInstr w .or .or := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem AluInstr.xor (w : Width) : AluInstr w .xor .xor := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩
theorem AluInstr.cmp (w : Width) : AluInstr w .cmp .cmp := fun _ _ _ => ⟨rfl, rfl, fun _ => rfl, fun _ => rfl⟩

theorem alu_imm_encodable (w : Width) (mk : Dst w → Operand w → Operation w) (op : AluOp) (hop : AluInstr w mk op)
    (dst : Dst w) (c : ConstExpr) (val : Val) :
    (encodings (.regular .W64 w (mk dst (.imm c))) val).isEmpty =
      !((Instr.regular .W64 w (mk dst (.imm c))).inScope &&
        (Instr.regular .W64 w (mk dst (.imm c))).isEncodable val) := by
  obtain ⟨hrows, hscope, -, henc⟩ := hop dst (.imm c) val
  rw [hscope, henc]
  rw [encodings_isEmpty]
  have hdi : ∀ {w} (o : RegOrMem w) (bs : List UInt8), [Place.ofRm o, .imm bs].Pairwise Place.disjoint := by
    intros; simp [Place.disjoint, Place.usesR, Place.usesB]
  have hri : ∀ a o bs, rexInfo val a [Place.ofRm (w := w) o, .imm bs] =
      if o.inScope && o.ok val then some ⟨a.need || o.needsRex, a.forbid || o.isHigh⟩ else none := by
    intros; rw [rexInfo_ofRm_imm]
  simp only [hrows, aluRows]
  cases hc : val c with
  | none => simp [immOk]
  | some v =>
  simp only [Option.bind_some]
  have hi := immFields_isSome w v
  cases hf : immFields w v with
  | none =>
    rw [hf] at hi
    simp [← hi]
  | some sf =>
    obtain ⟨short, full⟩ := sf
    rw [hf] at hi
    simp only [Option.isSome_some] at hi
    -- Every row puts `dst` in r/m (or uses the accumulator form, which has the same REX decision
    -- as `rax`), so any row encodes exactly when the generic one does.
    have hgen : ∀ form bs,
        ((row w form [.ofRm dst, .imm bs]).encode val false).isSome =
          (dst.inScope && dst.ok val && rexOk w dst.needsRex dst.isHigh) := by
      intro form bs
      rw [row_encode_isSome _ _ _ _ (hdi _ _), hri]
      simp only [rexOk]
      cases dst.inScope <;> cases dst.ok val <;> cases dst.needsRex <;> cases dst.isHigh <;> cases w <;> rfl
    have hacc : ∀ form bs,
        ((row w form [.imm bs]).encode val false).isSome = true := by
      intro form bs
      rw [row_encode_isSome _ _ _ _ (by simp), rexInfo_imm]; cases w <;> rfl
    simp only [← hi, Bool.true_and]
    have hrax : ∀ (w : Width), ((RegOrMem.reg (Reg.low .rax w)).inScope && (RegOrMem.reg (Reg.low .rax w)).ok val &&
        rexOk w (RegOrMem.reg (Reg.low .rax w)).needsRex (RegOrMem.reg (Reg.low .rax w)).isHigh) = true := by
      intro w; cases w <;> rfl
    by_cases hb : w == .W8 <;>
      simp only [hb, ite_true, ite_false, Bool.false_eq_true, List.any_append, List.any_cons, List.any_nil,
        Bool.or_false] <;>
      (try cases short) <;>
      simp only [Option.toList, List.map_nil, List.map_cons, List.any_nil, List.any_cons, Bool.false_or,
        Bool.or_false, hgen, Bool.or_self] <;>
      split <;> simp only [List.any_cons, List.any_nil, Bool.or_false, hacc, hrax,
        Bool.or_true, Bool.and_true] <;>
      simp [Bool.and_assoc] <;>
      (have := hrax w; simp only [Bool.and_eq_true] at this; exact ⟨this.1.1, this.1.2, this.2⟩)

theorem alu_encodable (w : Width) (mk : Dst w → Operand w → Operation w) (op : AluOp) (hop : AluInstr w mk op)
    (dst : Dst w) (src : Operand w) (val : Val) :
    (encodings (.regular .W64 w (mk dst src)) val).isEmpty =
      !((Instr.regular .W64 w (mk dst src)).inScope && (Instr.regular .W64 w (mk dst src)).isEncodable val) := by
  have hd2 : ∀ {w w'} (r : Reg w) (o : RegOrMem w'), [Place.ofReg r, .ofRm o].Pairwise Place.disjoint := by
    intros; simp [Place.disjoint]
  have hdm : ∀ {w} (r : Reg w) (m : AddrExpr), [Place.ofReg r, .rmMem m].Pairwise Place.disjoint := by
    intros; simp [Place.disjoint, Place.usesR, Place.usesB, Place.ofReg]
  rcases src with s | c
  case imm => exact alu_imm_encodable w mk op hop _ c val
  obtain ⟨hrows, hscope, henc, -⟩ := hop dst (.regOrMem s) val
  rw [encodings_isEmpty, hrows, hscope, henc s]
  rcases dst with d | md <;> rcases s with s | ms
  · simp only [aluRows, List.any_cons, List.any_nil, Bool.or_false]
    rw [row_encode_isSome _ _ _ _ (hd2 _ _), row_encode_isSome _ _ _ _ (hd2 _ _), rexInfo_reg_rm, rexInfo_reg_rm]
    simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex,
      RegOrMem.isHigh, isMem]
    cases d.needsRex <;> cases s.needsRex <;> cases d.isHigh <;> cases s.isHigh <;> cases w <;> rfl
  · -- reg ← mem
    simp only [aluRows, List.any_cons, List.any_nil, Bool.or_false]
    rw [row_encode_isSome _ _ _ _ (hdm _ _), rexInfo_reg_mem]
    simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex,
      RegOrMem.isHigh, isMem]
    cases ms.inScope <;> cases ms.ok val <;> cases ms.needsRex <;> cases d.needsRex <;> cases d.isHigh <;>
      cases w <;> rfl
  · -- mem ← reg
    simp only [aluRows, List.any_cons, List.any_nil, Bool.or_false]
    rw [row_encode_isSome _ _ _ _ (hdm _ _), rexInfo_reg_mem]
    simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex,
      RegOrMem.isHigh, isMem]
    cases md.inScope <;> cases md.ok val <;> cases md.needsRex <;> cases s.needsRex <;> cases s.isHigh <;>
      cases w <;> rfl
  · -- mem ← mem
    simp [aluRows, isMem]

@[simp] theorem Place.usesR_imm (bs : List UInt8) : (Place.imm bs).usesR = false := rfl
@[simp] theorem Place.usesB_imm (bs : List UInt8) : (Place.imm bs).usesB = false := rfl

theorem shld_encodable (w : Width) (dst : Dst w) (src : Reg w) (count : ShiftCountExpr) (val : Val) :
    (encodings (.regular .W64 w (.shld dst src count)) val).isEmpty =
      !((Instr.regular .W64 w (.shld dst src count)).inScope &&
        (Instr.regular .W64 w (.shld dst src count)).isEncodable val) := by
  rw [encodings_isEmpty]
  have hd2 : [Place.ofReg src, .ofRm dst].Pairwise Place.disjoint := by simp [Place.disjoint]
  have hd3 : ∀ bs, [Place.ofReg src, .ofRm dst, .imm bs].Pairwise Place.disjoint := by
    intro bs; simp [Place.disjoint]
  have hfin : ∀ (inS ok : Bool), (match (if inS && ok then
        some (⟨(w == .W64) || src.needsRex || dst.needsRex, false || src.isHigh || dst.isHigh⟩ : RexInfo)
        else none) with | some i => !(i.need && i.forbid) | none => false) =
      (inS && ok && rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh)) := by
    intro inS ok
    cases inS <;> cases ok <;> simp only [Bool.and_false, Bool.false_and, Bool.and_self, ite_true,
      Bool.false_eq_true, ite_false, rexOk] <;>
      cases dst.needsRex <;> cases src.needsRex <;> cases dst.isHigh <;> cases src.isHigh <;> cases w <;> rfl
  simp only [rows, shldRows, Instr.inScope, Instr.isEncodable]
  by_cases hb : w = .W8
  · subst hb; simp [show (Width.W8 == Width.W8) = true from rfl, bne]
  · have hb' : (w == .W8) = false := by cases w <;> first | rfl | exact absurd rfl hb
    simp only [hb', ite_false, Bool.false_eq_true, bne, Bool.not_false, Bool.true_and]
    rcases count with _ | c
    · simp only [List.any_cons, List.any_nil, Bool.or_false]
      rw [row_encode_isSome _ _ _ _ hd2, rexInfo_reg_rm, hfin]
      cases dst.inScope <;> simp
    · cases hc : val c with
      | none => simp [hc]
      | some v =>
      simp only [hc]
      by_cases hv : -128 ≤ v.toInt ∧ v.toInt < 256
      · simp only [hv, and_self, ite_true, decide_true, List.any_cons, List.any_nil, Bool.or_false]
        rw [row_encode_isSome _ _ _ _ (hd3 _), rexInfo_cons_reg, rexInfo_ofRm_imm]
        simp only [Bool.or_assoc] at hfin ⊢
        rw [hfin]
        cases dst.inScope <;> simp
      · simp only [hv, ite_false, decide_false, List.any_nil, Bool.and_false, Bool.not_false]

/-- The generated form table has both `jcc` forms for every condition. -/
theorem jcc_forms (cc : CondCode) :
    (FormName.ofName? s!"{cc.formStem}_RELBRb_0").isSome ∧ (FormName.ofName? s!"{cc.formStem}_RELBRd_0").isSome := by
  cases cc <;> exact ⟨rfl, rfl⟩

theorem jcc_encodable (w : Width) (cc : CondCode) (l : Label) (val : Val) :
    (encodings (.regular .W64 w (.jcc cc l)) val).isEmpty =
      !((Instr.regular .W64 w (.jcc cc l)).inScope && (Instr.regular .W64 w (.jcc cc l)).isEncodable val) := by
  rw [encodings_isEmpty]
  have hrow : ∀ form (bs : List UInt8), ((row0 form [.imm bs]).encode val false).isSome = true := by
    intro form bs
    rw [row0_encode_isSome _ _ _ (by simp), rexInfo_imm]; rfl
  obtain ⟨hb, hd⟩ := jcc_forms cc
  obtain ⟨fb, hfb⟩ := Option.isSome_iff_exists.mp hb
  obtain ⟨fd, hfd⟩ := Option.isSome_iff_exists.mp hd
  simp only [rows, jccRows, Instr.inScope, Instr.isEncodable, Bool.true_and, hfb, hfd]
  cases val (relTo l) with
  | none => rfl
  | some rel =>
  have h8 : fitsSigned 8 rel.toInt = true → fitsSigned 32 rel.toInt = true := by
    simp only [fitsSigned, decide_eq_true_eq]; omega
  by_cases hs : fitsSigned 8 rel.toInt = true <;> by_cases hn : fitsSigned 32 rel.toInt = true <;>
    simp [hs, hn, hrow] at * <;> simp_all

theorem paddd_encodable (aw : AvxWidth) (dst : AvxDst aw) (src : AvxRegOrMem aw) (val : Val) :
    (encodings (.avx .W64 aw (.paddd dst src)) val).isEmpty =
      !((Instr.avx .W64 aw (.paddd dst src)).inScope && (Instr.avx .W64 aw (.paddd dst src)).isEncodable val) := by
  rw [encodings_isEmpty]
  have hrow := row0_encode_isSome val
  rcases dst with (d | d | d) | md
  · cases src with
    | avx r =>
      cases r with
      | xmm s =>
        simp only [rows, padddRows, Instr.inScope, Instr.isEncodable, AvxRegOrMem.inScope, Bool.true_and]
        by_cases hd : d.num < 16 <;> by_cases hs : s.num < 16 <;>
          simp only [hd, hs, decide_true, decide_false, ite_true, ite_false,
            Option.toList, List.map_nil, List.map_cons, List.any_nil, List.any_cons, Bool.or_false,
            Bool.and_true, Bool.and_false]
        rw [hrow _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
        simp [rexInfo, List.foldlM, RexInfo.add, Place.info]
    | mem m =>
      simp only [rows, padddRows, Instr.inScope, Instr.isEncodable, AvxRegOrMem.inScope, Bool.true_and]
      by_cases hd : d.num < 16 <;>
        simp only [hd, decide_true, decide_false, ite_true, ite_false,
          Option.toList, List.map_nil, List.map_cons, List.any_nil, List.any_cons, Bool.or_false,
          Bool.and_false, Bool.true_and, Bool.false_and]
      rw [hrow _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB])]
      simp only [rexInfo, List.foldlM, RexInfo.add, Place.info]
      cases m.inScope <;> cases m.ok val <;> simp
  · simp [rows, padddRows, Instr.inScope, Instr.isEncodable]
  · simp [rows, padddRows, Instr.inScope, Instr.isEncodable]
  · simp [rows, padddRows, Instr.inScope, Instr.isEncodable]

theorem test_encodable (w : Width) (a : RegOrMem w) (b : Operand w) (val : Val) :
    (encodings (.regular .W64 w (.test a b)) val).isEmpty =
      !((Instr.regular .W64 w (.test a b)).inScope && (Instr.regular .W64 w (.test a b)).isEncodable val) := by
  rw [encodings_isEmpty]
  have hd2 : ∀ {w w'} (r : Reg w) (o : RegOrMem w'), [Place.ofReg r, .ofRm o].Pairwise Place.disjoint := by
    intros; simp [Place.disjoint]
  rcases b with (s | ms) | c
  · simp only [rows, testRows, List.any_cons, List.any_nil, Bool.or_false, Instr.inScope, Instr.isEncodable]
    rw [row_encode_isSome _ _ _ _ (hd2 _ _), rexInfo_reg_rm]
    rcases a with r | m
    · simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh, isMem]
      cases r.needsRex <;> cases r.isHigh <;> cases s.needsRex <;> cases s.isHigh <;> cases w <;> rfl
    · simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh, isMem]
      by_cases h1 : m.inScope <;> by_cases h2 : m.ok val <;> simp [h1, h2] <;>
        cases m.needsRex <;> cases s.needsRex <;> cases s.isHigh <;> cases w <;> simp
  · rcases a with r | ma
    · simp only [rows, testRows, List.any_cons, List.any_nil, Bool.or_false, Instr.inScope, Instr.isEncodable]
      rw [row_encode_isSome _ _ _ _ (hd2 _ _), rexInfo_reg_rm]
      simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh, isMem]
      by_cases h1 : ms.inScope <;> by_cases h2 : ms.ok val <;> simp [h1, h2] <;>
        cases ms.needsRex <;> cases r.needsRex <;> cases r.isHigh <;> cases w <;> simp
    · simp [rows, testRows, isMem, Instr.inScope, Instr.isEncodable]
  · simp only [rows, testRows, Instr.inScope, Instr.isEncodable]
    cases hc : val c with
    | none => simp [immOk]
    | some v =>
    simp only [Option.bind_some]
    have hi := immFields_isSome w v
    cases hf : immFields w v with
    | none => rw [hf] at hi; simp [← hi]
    | some sf =>
      obtain ⟨short, full⟩ := sf
      rw [hf] at hi
      simp only [Option.isSome_some] at hi
      have hgen : ∀ form, ((row w form [.ofRm a, .imm full]).encode val false).isSome =
          (a.inScope && a.ok val && rexOk w a.needsRex a.isHigh) := by
        intro form
        rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]), rexInfo_ofRm_imm]
        simp only [rexOk]
        cases a.inScope <;> cases a.ok val <;> cases a.needsRex <;> cases a.isHigh <;> cases w <;> rfl
      have hacc : ∀ form bs, ((row w form [.imm bs]).encode val false).isSome = true := by
        intro form bs
        rw [row_encode_isSome _ _ _ _ (by simp), rexInfo_imm]; cases w <;> rfl
      simp only [List.any_append, List.any_cons, List.any_nil, Bool.or_false, hgen, ← hi, Bool.true_and]
      split
      · simp only [List.any_cons, List.any_nil, hacc, Bool.or_true, Bool.or_false]
        cases w <;> rfl
      · simp [Bool.and_assoc]

theorem rexInfo_opReg {w} (val : Val) (a : RexInfo) (r : Reg w) (ps : List Place) :
    rexInfo val a (.ofOpReg r :: ps) = rexInfo val ⟨a.need || r.needsRex, a.forbid || r.isHigh⟩ ps := by
  simp [rexInfo, List.foldlM, RexInfo.add, Place.ofOpReg, Place.info, regNum_needsRex, regNum_isHigh]

@[simp] theorem Place.usesR_ofOpReg {w} (r : Reg w) : (Place.ofOpReg r).usesR = false := rfl
@[simp] theorem Place.usesB_ofOpReg {w} (r : Reg w) : (Place.ofOpReg r).usesB = true := rfl

/-- Two-operand moves to or from a register or memory, as in `alu_encodable`. -/
theorem rr_rows_encodable {w w'} (val : Val) (d : Reg w) (s : RegOrMem w') (form : FormName) :
    ((row w form [.ofReg d, .ofRm s]).encode val false).isSome =
      (s.inScope && s.ok val && rexOk w (d.needsRex || s.needsRex) (d.isHigh || s.isHigh)) := by
  rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint]), rexInfo_reg_rm]
  simp only [rexOk]
  cases s.inScope <;> cases s.ok val <;> cases d.needsRex <;> cases s.needsRex <;> cases d.isHigh <;>
    cases s.isHigh <;> cases w <;> rfl

theorem movx_encodable (sx : Bool) (w w' : Width) (dst : Dst w) (src : RegOrMem w') (val : Val)
    (mk : Dst w → RegOrMem w' → Operation w) (hrows : ∀ v, rows (.regular .W64 w (mk dst src)) v = movxRows sx w w' dst src)
    (hscope : (Instr.regular .W64 w (mk dst src)).inScope = (dst.inScope && src.inScope))
    (henc : (Instr.regular .W64 w (mk dst src)).isEncodable val =
      (!isMem dst && (w'.bits < w.bits && (w' != .W32 || (sx && w == .W64)) ||
          ((w' == .W16 && w == .W16 || sx && w' == .W32 && w == .W32) && !isMem src)) && src.ok val &&
        rexOk w (dst.needsRex || src.needsRex) (dst.isHigh || src.isHigh))) :
    (encodings (.regular .W64 w (mk dst src)) val).isEmpty =
      !((Instr.regular .W64 w (mk dst src)).inScope && (Instr.regular .W64 w (mk dst src)).isEncodable val) := by
  rw [encodings_isEmpty, hrows, hscope, henc]
  rcases dst with d | m
  · have h := fun form => rr_rows_encodable val d src form
    cases sx <;> cases w <;> cases w' <;> rcases src with s | s <;>
      simp only [movxRows, isMem, Option.toList, List.map_cons, List.map_nil, List.any_cons, List.any_nil,
        Bool.or_false, h] <;>
      simp [Width.bits, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh,
        show (Width.W8 != Width.W32) = true from rfl, show (Width.W16 != Width.W32) = true from rfl,
        show (Width.W32 != Width.W32) = false from rfl, show (Width.W64 != Width.W32) = true from rfl, Bool.or_assoc, show (Width.W64 == Width.W64) = true from rfl, show (Width.W8 == Width.W32) = false from rfl, show (Width.W16 == Width.W32) = false from rfl, show (Width.W32 == Width.W32) = true from rfl, show (Width.W64 == Width.W32) = false from rfl, show (Width.W8 == Width.W16) = false from rfl, show (Width.W8 == Width.W64) = false from rfl, show (Width.W16 == Width.W16) = true from rfl, show (Width.W16 == Width.W64) = false from rfl, show (Width.W32 == Width.W16) = false from rfl, show (Width.W32 == Width.W64) = false from rfl, show (Width.W64 == Width.W16) = false from rfl]
  · simp [movxRows, isMem, RegOrMem.inScope]


theorem lea_encodable (w : Width) (d : Reg w) (m : AddrExpr) (val : Val) :
    (encodings (.regular .W64 w (.lea d m)) val).isEmpty =
      !((Instr.regular .W64 w (.lea d m)).inScope && (Instr.regular .W64 w (.lea d m)).isEncodable val) := by
  rw [encodings_isEmpty]
  simp only [rows, leaRows, Instr.inScope, Instr.isEncodable]
  cases w <;> simp only [show (Width.W8 == Width.W8) = true from rfl, show (Width.W16 == Width.W8) = false from rfl,
      show (Width.W32 == Width.W8) = false from rfl, show (Width.W64 == Width.W8) = false from rfl,
      ite_true, ite_false, Bool.false_eq_true, List.any_nil, List.any_cons, Bool.or_false]
  · simp [show (Width.W8 != Width.W8) = false from rfl]
  all_goals
    rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB, Place.ofReg]), rexInfo_reg_mem]
    simp only [rexOk]
    cases m.inScope <;> cases m.ok val <;> cases d.needsRex <;> cases m.needsRex <;> cases d.isHigh <;> rfl

/-- The generated form table has the `cmovcc` and `setcc` forms for every condition. -/
theorem cc_forms (cc : CondCode) (mem : Bool) :
    (FormName.ofName? s!"CMOV{cc.stem}_GPRv_{if mem then "MEMv" else "GPRv"}").isSome ∧
      (FormName.ofName? s!"SET{cc.stem}_{if mem then "MEMb" else "GPR8"}").isSome := by
  cases cc <;> cases mem <;> exact ⟨rfl, rfl⟩

theorem cmov_encodable (w : Width) (cc : CondCode) (d : Reg w) (src : RegOrMem w) (val : Val) :
    (encodings (.regular .W64 w (.cmovcc cc d src)) val).isEmpty =
      !((Instr.regular .W64 w (.cmovcc cc d src)).inScope &&
        (Instr.regular .W64 w (.cmovcc cc d src)).isEncodable val) := by
  rw [encodings_isEmpty]
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (cc_forms cc (isMem src)).1
  simp only [rows, cmovRows, Instr.inScope, Instr.isEncodable, hf, Option.toList, List.map_cons, List.map_nil]
  cases w <;> simp only [show (Width.W8 == Width.W8) = true from rfl, show (Width.W16 == Width.W8) = false from rfl,
      show (Width.W32 == Width.W8) = false from rfl, show (Width.W64 == Width.W8) = false from rfl,
      show (Width.W8 != Width.W8) = false from rfl, show (Width.W16 != Width.W8) = true from rfl,
      show (Width.W32 != Width.W8) = true from rfl, show (Width.W64 != Width.W8) = true from rfl,
      ite_true, ite_false, Bool.false_eq_true, List.any_nil, List.any_cons, Bool.or_false, Bool.false_and,
      Bool.true_and, Bool.and_false, Bool.not_false]
  all_goals rw [rr_rows_encodable, Bool.and_assoc]

theorem set_encodable (w : Width) (cc : CondCode) (d : Dst w) (val : Val) :
    (encodings (.regular .W64 w (.setcc cc d)) val).isEmpty =
      !((Instr.regular .W64 w (.setcc cc d)).inScope && (Instr.regular .W64 w (.setcc cc d)).isEncodable val) := by
  rw [encodings_isEmpty]
  obtain ⟨f, hf⟩ := Option.isSome_iff_exists.mp (cc_forms cc (isMem d)).2
  simp only [rows, setRows, Instr.inScope, Instr.isEncodable, hf, Option.toList, List.map_cons, List.map_nil]
  cases w <;> simp only [show (Width.W8 == Width.W8) = true from rfl, show (Width.W16 == Width.W8) = false from rfl,
      show (Width.W32 == Width.W8) = false from rfl, show (Width.W64 == Width.W8) = false from rfl,
      show (Width.W8 != Width.W8) = false from rfl, show (Width.W16 != Width.W8) = true from rfl,
      show (Width.W32 != Width.W8) = true from rfl, show (Width.W64 != Width.W8) = true from rfl,
      ite_true, ite_false, Bool.false_eq_true, List.any_nil, List.any_cons, Bool.or_false, Bool.false_and,
      Bool.true_and, Bool.and_false, Bool.not_false]
  rw [row0_encode_isSome _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]), rexInfo_cons_digit,
    rexInfo_ofRm]
  simp only [rexOk]
  cases d.inScope <;> cases d.ok val <;> cases d.needsRex <;> cases d.isHigh <;> rfl

theorem bswap_encodable (w : Width) (d : Reg w) (val : Val) :
    (encodings (.regular .W64 w (.bswap d)) val).isEmpty =
      !((Instr.regular .W64 w (.bswap d)).inScope && (Instr.regular .W64 w (.bswap d)).isEncodable val) := by
  rw [encodings_isEmpty]
  simp only [rows, bswapRows, Instr.inScope, Instr.isEncodable]
  cases w <;> simp only [show (Width.W8 == Width.W32 || Width.W8 == Width.W64) = false from rfl,
    show (Width.W16 == Width.W32 || Width.W16 == Width.W64) = false from rfl,
    show (Width.W32 == Width.W32 || Width.W32 == Width.W64) = true from rfl,
    show (Width.W64 == Width.W32 || Width.W64 == Width.W64) = true from rfl, ite_true, ite_false,
    Bool.false_eq_true, List.any_nil, List.any_cons, Bool.or_false, Bool.true_and, Bool.false_and]
  all_goals try rfl
  all_goals
    rw [row_encode_isSome _ _ _ _ (by simp), rexInfo_opReg]
    simp only [rexInfo, List.foldlM, rexOk]
    cases d.needsRex <;> cases d.isHigh <;> rfl

theorem flag_encodable (w : Width) (op : Operation w) (hop : op = .cld ∨ op = .std) (val : Val) :
    (encodings (.regular .W64 w op) val).isEmpty =
      !((Instr.regular .W64 w op).inScope && (Instr.regular .W64 w op).isEncodable val) := by
  rcases hop with rfl | rfl <;> rw [encodings_isEmpty] <;>
    simp only [rows, List.any_cons, List.any_nil, Bool.or_false, Instr.inScope, Instr.isEncodable] <;>
    rw [row0_encode_isSome _ _ _ (by simp)] <;> rfl

theorem mov_encodable (w : Width) (dst : Dst w) (src : Operand w) (val : Val) :
    (encodings (.regular .W64 w (.mov dst src)) val).isEmpty =
      !((Instr.regular .W64 w (.mov dst src)).inScope && (Instr.regular .W64 w (.mov dst src)).isEncodable val) := by
  rw [encodings_isEmpty]
  have hd2 : ∀ {w w'} (r : Reg w) (o : RegOrMem w'), [Place.ofReg r, .ofRm o].Pairwise Place.disjoint := by
    intros; simp [Place.disjoint]
  have hdm : ∀ {w} (r : Reg w) (m : AddrExpr), [Place.ofReg r, .rmMem m].Pairwise Place.disjoint := by
    intros; simp [Place.disjoint, Place.usesR, Place.usesB, Place.ofReg]
  rcases src with s | c
  · simp only [Instr.inScope, Instr.isEncodable]
    rcases dst with d | md <;> rcases s with s | ms
    · simp only [rows, movRows, List.any_cons, List.any_nil, Bool.or_false]
      rw [row_encode_isSome _ _ _ _ (hd2 _ _), row_encode_isSome _ _ _ _ (hd2 _ _), rexInfo_reg_rm, rexInfo_reg_rm]
      simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh, isMem]
      cases d.needsRex <;> cases s.needsRex <;> cases d.isHigh <;> cases s.isHigh <;> cases w <;> rfl
    · simp only [rows, movRows, List.any_cons, List.any_nil, Bool.or_false]
      rw [row_encode_isSome _ _ _ _ (hdm _ _), rexInfo_reg_mem]
      simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh, isMem]
      cases ms.inScope <;> cases ms.ok val <;> cases ms.needsRex <;> cases d.needsRex <;> cases d.isHigh <;>
        cases w <;> rfl
    · simp only [rows, movRows, List.any_cons, List.any_nil, Bool.or_false]
      rw [row_encode_isSome _ _ _ _ (hdm _ _), rexInfo_reg_mem]
      simp only [rexOk, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex, RegOrMem.isHigh, isMem]
      cases md.inScope <;> cases md.ok val <;> cases md.needsRex <;> cases s.needsRex <;> cases s.isHigh <;>
        cases w <;> rfl
    · simp [rows, movRows, isMem]
  · simp only [rows, movRows, Instr.inScope, Instr.isEncodable]
    have hgen : ∀ form bs,
        ((row w form [.ofRm dst, .imm bs]).encode val false).isSome =
          (dst.inScope && dst.ok val && rexOk w dst.needsRex dst.isHigh) := by
      intro form bs
      rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]), rexInfo_ofRm_imm]
      simp only [rexOk]
      cases dst.inScope <;> cases dst.ok val <;> cases dst.needsRex <;> cases dst.isHigh <;> cases w <;> rfl
    cases hc : val c with
    | none => simp [immOk]
    | some v =>
    simp only [Option.isSome_some]
    have hi := immFields_isSome w v
    rcases dst with d | m
    · have hop : ∀ form bs,
          ((row w form [.ofOpReg d, .imm bs]).encode val false).isSome =
            rexOk w d.needsRex d.isHigh := by
        intro form bs
        rw [row_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]), rexInfo_opReg,
          rexInfo_imm]
        simp only [rexOk]
        cases d.needsRex <;> cases d.isHigh <;> cases w <;> rfl
      cases hf : immFields w v with
      | none =>
        rw [hf] at hi
        cases w <;> simp_all (config := {decide := true}) [isMem, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex,
          RegOrMem.isHigh, Option.toList]
      | some sf =>
        rw [hf] at hi
        cases w <;> simp_all (config := {decide := true}) [isMem, RegOrMem.inScope, RegOrMem.ok, RegOrMem.needsRex,
          RegOrMem.isHigh, Option.toList]
    · cases hf : immFields w v with
      | none =>
        rw [hf] at hi
        cases w <;> simp_all (config := {decide := true}) [isMem]
      | some sf =>
        rw [hf] at hi
        cases w <;> simp_all (config := {decide := true}) [isMem, Bool.or_assoc]

/-- A register of 16 or 64 bits is never `ah`..`dh`. -/
theorem Reg.isHigh_wide {w} (r : Reg w) (hw : (w == .W64 || w == .W16) = true) : r.isHigh = false := by
  cases r with
  | low => rfl
  | _ => exact absurd hw (by decide)

/-- `push` and `pop` from or to a register or memory, at 16 or 64 bits. -/
theorem stack_rm_encodable {w} (val : Val) (hw : (w == .W64 || w == .W16) = true) (o : RegOrMem w)
    (fr fm form : FormName) :
    ((match o with
      | .reg r => [row64 w fr [.ofOpReg r], row64 w form [.ofRm (.reg r)]]
      | .mem m => [row64 w fm [.rmMem m]]).any fun r => (r.encode val false).isSome) =
      (o.inScope && o.ok val) := by
  rcases o with r | m
  · simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [row64_encode_isSome _ _ _ _ (by simp),
      row64_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesB]),
      rexInfo_opReg, rexInfo_ofRm]
    simp [rexInfo, RegOrMem.inScope, RegOrMem.ok, RegOrMem.isHigh, Reg.isHigh_wide r hw]
  · simp only [List.any_cons, List.any_nil, Bool.or_false]
    rw [row64_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]),
      show (Place.rmMem m) = Place.ofRm (.mem m : RegOrMem w) from rfl, rexInfo_ofRm]
    simp only [RegOrMem.inScope, RegOrMem.ok, RegOrMem.isHigh]
    by_cases h1 : m.inScope = true <;> by_cases h2 : m.ok val = true <;> simp [h1, h2]

theorem push_encodable (w : Width) (src : Operand w) (val : Val) :
    (encodings (.regular .W64 w (.push src)) val).isEmpty =
      !((Instr.regular .W64 w (.push src)).inScope && (Instr.regular .W64 w (.push src)).isEncodable val) := by
  rw [encodings_isEmpty]
  by_cases hw : (w == .W64 || w == .W16) = true
  · have hacc : ∀ form bs, ((row64 w form [.imm bs]).encode val false).isSome = true := by
      intro form bs
      rw [row64_encode_isSome _ _ _ _ (by simp), rexInfo_imm]; rfl
    rcases src with o | c
    · have h := stack_rm_encodable val hw o .PUSH_GPRv_50_0 .PUSH_MEMv .PUSH_GPRv_FFr6
      rcases o with r | m <;> simp only [rows, pushRows, hw, Bool.not_true, Bool.false_eq_true, ite_false,
        Instr.inScope, Instr.isEncodable, Bool.true_and] at h ⊢ <;> rw [h]
    · simp only [rows, pushRows, hw, Bool.not_true, Bool.false_eq_true, ite_false, Instr.inScope,
        Instr.isEncodable, Bool.true_and]
      cases hc : val c with
      | none => simp [immOk]
      | some v =>
        have hi := immFields_isSome w v
        simp only [Option.bind_some]
        cases hf : immFields w v with
        | none => rw [hf] at hi; simp [← hi]
        | some sf =>
          obtain ⟨short, full⟩ := sf
          rw [hf] at hi
          simp only [Option.isSome_some] at hi
          rw [← hi]
          cases short <;> simp [Option.toList, hacc]
  · simp only [Bool.not_eq_true] at hw
    rcases src with o | c <;> simp [rows, pushRows, Instr.isEncodable, hw]

theorem pop_encodable (w : Width) (dst : Dst w) (val : Val) :
    (encodings (.regular .W64 w (.pop dst)) val).isEmpty =
      !((Instr.regular .W64 w (.pop dst)).inScope && (Instr.regular .W64 w (.pop dst)).isEncodable val) := by
  rw [encodings_isEmpty]
  by_cases hw : (w == .W64 || w == .W16) = true
  · have h := stack_rm_encodable val hw dst .POP_GPRv_58_0 .POP_MEMv .POP_GPRv_8F
    rcases dst with r | m <;> simp only [rows, popRows, hw, Bool.not_true, Bool.false_eq_true, ite_false,
      Instr.inScope, Instr.isEncodable, Bool.true_and] at h ⊢ <;> rw [h]
  · simp only [Bool.not_eq_true] at hw
    simp [rows, popRows, Instr.isEncodable, hw]

theorem branch_encodable (w : Width) (call : Bool) (t : RelRegOrMem) (val : Val) (mk : RelRegOrMem → Operation w)
    (hrows : rows (.regular .W64 w (mk t)) val = branchRows val call t)
    (hscope : (Instr.regular .W64 w (mk t)).inScope = t.inScope)
    (henc : (Instr.regular .W64 w (mk t)).isEncodable val = t.ok val) :
    (encodings (.regular .W64 w (mk t)) val).isEmpty =
      !((Instr.regular .W64 w (mk t)).inScope && (Instr.regular .W64 w (mk t)).isEncodable val) := by
  rw [encodings_isEmpty, hrows, hscope, henc]
  have hrow : ∀ form (bs : List UInt8), ((row0 form [.imm bs]).encode val false).isSome = true := by
    intro form bs
    rw [row0_encode_isSome _ _ _ (by simp), rexInfo_imm]; rfl
  rcases t with c | r | m
  · simp only [branchRows, RelRegOrMem.inScope, RelRegOrMem.ok, Bool.true_and]
    cases val c with
    | none => rfl
    | some rel =>
      simp only
      by_cases h32 : fitsSigned 32 rel.toInt = true
      · split <;> simp [h32, hrow]
      · have h8 : fitsSigned 8 rel.toInt = false := by
          revert h32; simp only [fitsSigned, decide_eq_true_eq, decide_eq_false_iff_not]; omega
        simp [h32, h8]
  · simp only [branchRows, List.any_cons, List.any_nil, Bool.or_false, RelRegOrMem.inScope, RelRegOrMem.ok]
    rw [row64_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesB]), rexInfo_ofRm]
    simp [RegOrMem.inScope, RegOrMem.ok, RegOrMem.isHigh, Reg.isHigh_wide r rfl]
  · simp only [branchRows, List.any_cons, List.any_nil, Bool.or_false, RelRegOrMem.inScope, RelRegOrMem.ok]
    rw [row64_encode_isSome _ _ _ _ (by simp [Place.disjoint, Place.usesR, Place.usesB]),
      show (Place.rmMem m) = Place.ofRm (.mem m : RegOrMem .W64) from rfl, rexInfo_ofRm]
    simp only [RegOrMem.inScope, RegOrMem.ok, RegOrMem.isHigh]
    by_cases h1 : m.inScope = true <;> by_cases h2 : m.ok val = true <;> simp [h1, h2]

/-- The encoder produces an encoding of `i` exactly when `i` is in scope and an assembler accepts
it. -/
theorem encodings_isEmpty_iff (i : Instr) (val : Val) :
    (encodings i val).isEmpty = !(i.inScope && i.isEncodable val) := by
  rcases i with ⟨aw, w, op⟩ | ⟨aw, w, op⟩
  · cases aw
    all_goals try rfl
    cases op
    case add => exact alu_encodable _ _ _ (AluInstr.add _) _ _ _
    case sub => exact alu_encodable _ _ _ (AluInstr.sub _) _ _ _
    case adc => exact alu_encodable _ _ _ (AluInstr.adc _) _ _ _
    case sbb => exact alu_encodable _ _ _ (AluInstr.sbb _) _ _ _
    case and => exact alu_encodable _ _ _ (AluInstr.and _) _ _ _
    case or => exact alu_encodable _ _ _ (AluInstr.or _) _ _ _
    case xor => exact alu_encodable _ _ _ (AluInstr.xor _) _ _ _
    case cmp => exact alu_encodable _ _ _ (AluInstr.cmp _) _ _ _
    case mul => exact mul_encodable _ _ _
    case inc => exact un_encodable .inc _ _ _ _ (fun _ => rfl) rfl rfl
    case dec => exact un_encodable .dec _ _ _ _ (fun _ => rfl) rfl rfl
    case neg => exact un_encodable .neg _ _ _ _ (fun _ => rfl) rfl rfl
    case not => exact un_encodable .not _ _ _ _ (fun _ => rfl) rfl rfl
    case test => exact test_encodable _ _ _ _
    case shld => exact shld_encodable _ _ _ _ _
    case jcc => exact jcc_encodable _ _ _ _
    case mov => exact mov_encodable _ _ _ _
    case movsx => exact movx_encodable true _ _ _ _ _ _ (fun _ => rfl) rfl (by simp [Instr.isEncodable])
    case movzx => exact movx_encodable false _ _ _ _ _ _ (fun _ => rfl) rfl (by simp [Instr.isEncodable])
    case lea => exact lea_encodable _ _ _ _
    case cmovcc => exact cmov_encodable _ _ _ _ _
    case setcc => exact set_encodable _ _ _ _
    case bswap => exact bswap_encodable _ _ _
    case push => exact push_encodable _ _ _
    case pop => exact pop_encodable _ _ _
    case jmp => exact branch_encodable _ false _ _ _ rfl rfl rfl
    case call => exact branch_encodable _ true _ _ _ rfl rfl rfl
    case ret =>
      rw [encodings_isEmpty]
      simp only [rows, List.any_cons, List.any_nil, Bool.or_false, Instr.inScope, Instr.isEncodable]
      rw [row64_encode_isSome _ _ _ _ (by simp)]; rfl
    case cld => exact flag_encodable _ _ (.inl rfl) _
    case std => exact flag_encodable _ _ (.inr rfl) _
    all_goals rfl
  · cases aw
    all_goals try rfl
    cases op
    all_goals first
      | rfl
      | exact paddd_encodable _ _ _ _

theorem encodings_ne_nil_iff (i : Instr) (val : Val) :
    encodings i val ≠ [] ↔ (i.inScope && i.isEncodable val) = true := by
  have := encodings_isEmpty_iff i val
  rw [← List.isEmpty_eq_false_iff]
  rw [this]; simp

end KrakenSDM.Spec
