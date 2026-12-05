module

public import KrakenSDM.Proofs.Mul
public import KrakenSDM.Proofs.Encodable

/-!
# The proved theorems are not vacuous

`Placeable i` (in `Statement.lean`) for each instruction with a `MatchesSDM` theorem, and for
`jcc`, whose constant depends on the instruction's length.
-/

@[expose] public section

namespace KrakenSDM.Spec

theorem encode_of_mem {i : Instr} {val : Val} {e : Enc} (h : e ∈ encodings i val) :
    ∃ choice, encode i choice val = some e := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem h
  exact ⟨k, by simp [encode, Nat.mod_eq_of_lt hk, List.getElem?_eq_getElem hk]⟩

/-- An instruction whose encodings do not depend on where it is, or on the labels (its constants,
if any, are literals), is placeable. -/
theorem placeable_of_fixed (i : Instr) (v₀ : Val)
    (h : ∀ (_ : Labels) (p : Std.Rco Int64), encodings i (·.value p) = encodings i v₀) : Placeable i := by
  refine ⟨((encodings i v₀).head?.map (·.bytes.length)).getD 0, ?_⟩
  intro _ lower hp
  have hne := (encodings_ne_nil_iff i _).mpr hp
  rw [h] at hne
  obtain ⟨e, es, he⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨c, hc⟩ := encode_of_mem (show e ∈ encodings i v₀ by simp [he])
  refine ⟨c, e, ?_, by simp [he]⟩
  simp only [encode] at hc ⊢
  rw [h]; exact hc

/-- The value of literals. -/
def literals : Val | .int64 x => some x | _ => none

/-- Values that fit everything: each constant is 0. -/
def zeros : Val := fun _ => some 0

/-- Two places that differ at most in the values of their immediate bytes. -/
def Place.Like (p q : Place) : Prop := p = q ∨ ∃ a b, p = .imm a ∧ q = .imm b ∧ a.length = b.length

/-- Two lists of places, pairwise `Place.Like`. -/
inductive Places.Like : List Place → List Place → Prop
  | nil : Places.Like [] []
  | cons {p q ps qs} : p.Like q → Places.Like ps qs → Places.Like (p :: ps) (q :: qs)

theorem Places.Like.refl : ∀ ps : List Place, Places.Like ps ps
  | [] => .nil
  | _ :: ps => .cons (.inl rfl) (Places.Like.refl ps)

theorem Places.Like.append_left {ps qs : List Place} (h : Places.Like ps qs) :
    ∀ as : List Place, Places.Like (as ++ ps) (as ++ qs)
  | [] => h
  | _ :: as => .cons (.inl rfl) (h.append_left as)

/-- Two sets of fields that differ at most in the values of their SIB/displacement and immediate bytes. -/
structure Fields.Like (f g : Fields) : Prop where
  eq : { f with tail := [], imm := [] } = { g with tail := [], imm := [] }
  tail : f.tail.length = g.tail.length
  imm : f.imm.length = g.imm.length

/-- Two rows that differ at most in the values of their immediate bytes. -/
structure Row.Like (r s : Row) : Prop where
  base : r.base = s.base
  form : r.form = s.form
  operandSize : r.operandSize = s.operandSize
  places : Places.Like r.places s.places

/-- With a 32-bit displacement, a memory operand's fields do not depend on the displacement's value. -/
theorem memFields_zeros (val : Val) (m : AddrExpr) (md rm b x : Nat) (t : List UInt8)
    (h : memFields val true m = some (md, rm, b, x, t)) :
    ∃ t', memFields zeros true m = some (md, rm, b, x, t') ∧ t'.length = t.length := by
  obtain ⟨base, idx, disp⟩ := m
  simp only [memFields] at h ⊢
  cases hv : val disp with
  | none => simp [hv] at h
  | some d =>
  simp only [hv] at h
  by_cases hf : fitsSigned 32 d.toInt = true <;> simp [hf, guard, failure] at h
  have hz : fitsSigned 32 (0 : Int64).toInt = true := by decide
  have hz' : fitsSigned 32 0 = true := by decide
  rcases base with _ | bb | _
  · simp at h
  · rcases idx with _ | ⟨i, sc⟩
    · by_cases h4 : bb.num % 8 = 4 <;>
        simp [h4, dispFields] at h <;> obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h <;>
        simp [zeros, hz', guard, h4, dispFields, leBytes]
    · by_cases hi : (i != Reg64.rsp) = true
      · simp [hi, dispFields] at h
        obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
        simp [zeros, hz', guard, hi, dispFields, leBytes]
      · simp [hi] at h
  · rcases idx with _ | _ <;> simp at h
    obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h
    simp [zeros, hz', guard, leBytes]

theorem Fields.Like.fields {f g : Fields} (h : f.Like g) :
    f.osz = g.osz ∧ f.rexW = g.rexW ∧ f.rexR = g.rexR ∧ f.rexX = g.rexX ∧ f.rexB = g.rexB ∧
      f.needRex = g.needRex ∧ f.noRex = g.noRex ∧ f.opcode = g.opcode ∧ f.modrm = g.modrm := by
  have e := h.eq
  cases f; cases g
  simp only [Fields.mk.injEq] at e
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, -, -⟩ := e
  exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩

theorem Place.apply_like (val : Val) (p q : Place) (hpq : p.Like q) (f g : Fields) (hfg : f.Like g) (f' : Fields)
    (h : p.apply val true f = some f') : ∃ g', q.apply zeros true g = some g' ∧ f'.Like g' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hfg.fields
  have ht := hfg.tail; have hi := hfg.imm
  cases f; cases g
  simp only at h1 h2 h3 h4 h5 h6 h7 h8 h9 ht hi
  subst h1 h2 h3 h4 h5 h6 h7 h8 h9
  rcases hpq with rfl | ⟨a, b, rfl, rfl, hab⟩
  · cases p with
    | rmMem m =>
      simp only [Place.apply, Option.bind_eq_bind] at h
      cases hm : memFields val true m with
      | none => simp [hm] at h
      | some v =>
      obtain ⟨md, rm, b, x, t⟩ := v
      obtain ⟨t', hm', hlen⟩ := memFields_zeros val m md rm b x t hm
      simp only [hm, Option.bind_some] at h
      cases h
      simp only [Place.apply, hm', Option.bind_eq_bind, Option.bind_some]
      exact ⟨_, rfl, rfl, hlen.symm, hi⟩
    | _ =>
      simp only [Place.apply, Option.some.injEq] at h
      subst h
      first | exact ⟨_, rfl, rfl, ht, hi⟩ | exact ⟨_, rfl, rfl, ht, rfl⟩
  · simp only [Place.apply, Option.some.injEq] at h
    subst h
    exact ⟨_, rfl, rfl, ht, hab⟩

theorem foldl_like (val : Val) (ps qs : List Place) (hpq : Places.Like ps qs) (f g : Fields)
    (hfg : f.Like g) (f' : Fields) (h : ps.foldlM (Place.apply val true) f = some f') :
    ∃ g', qs.foldlM (Place.apply zeros true) g = some g' ∧ f'.Like g' := by
  induction hpq generalizing f g with
  | nil => cases h; exact ⟨g, rfl, hfg⟩
  | @cons p q ps qs hpq _ ih =>
    rw [List.foldlM_cons] at h
    cases ha : p.apply val true f with
    | none => simp [ha] at h
    | some f₁ =>
    rw [ha] at h
    obtain ⟨g₁, hg₁, hl⟩ := Place.apply_like val p q hpq f g hfg f₁ ha
    obtain ⟨g', hg', hl'⟩ := ih f₁ g₁ hl h
    exact ⟨g', by rw [List.foldlM_cons, hg₁]; exact hg', hl'⟩

theorem finish_like (f g : Fields) (hfg : f.Like g) (form : FormName) (n : Int) (e : Enc)
    (h : f.finish form n = some e) : ∃ e', g.finish form n = some e' ∧ e'.bytes.length = e.bytes.length := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hfg.fields
  have ht := hfg.tail; have hi := hfg.imm
  have hr : f.rex? = g.rex? := by simp only [Fields.rex?, h2, h3, h4, h5, h6, h7]
  simp only [Fields.finish, hr] at h ⊢
  cases hx : g.rex? with
  | none => simp [hx] at h
  | some x =>
    simp only [hx] at h ⊢
    cases h
    refine ⟨_, rfl, ?_⟩
    simp [h1, h8, h9, ht, hi]

theorem Row.encode_like (val : Val) (r s : Row) (hrs : r.Like s) (e : Enc) (h : r.encode val true = some e) :
    ∃ e', s.encode zeros true = some e' ∧ e'.bytes.length = e.bytes.length := by
  simp only [Row.encode, Option.bind_eq_bind] at h ⊢
  cases hf : r.places.foldlM (Place.apply val true) r.base with
  | none => simp [hf] at h
  | some f =>
  simp only [hf, Option.bind_some] at h
  obtain ⟨g, hg, hl⟩ := foldl_like val r.places s.places hrs.places r.base s.base (by rw [hrs.base]; exact ⟨rfl, rfl, rfl⟩) f hf
  rw [hg, Option.bind_some, ← hrs.form, ← hrs.operandSize]
  exact finish_like f g hl _ _ e h

/-- The encoding of row `r` with a 32-bit displacement (`wide`) is one of `i`'s. -/
theorem mem_encodings_of_row (i : Instr) (val : Val) (r : Row) (hr : r ∈ rows i val) (e : Enc)
    (he : r.encode val true = some e) : ∃ e' ∈ encodings i val, e'.bytes = e.bytes := by
  have hsub : ∀ x ∈ r.encodings val, x ∈ encodings i val := by
    intro x hx; simp only [encodings, List.mem_flatMap]; exact ⟨r, hr, hx⟩
  unfold Row.encodings at hsub
  rw [he] at hsub
  cases hfa : r.encode val false with
  | none => rw [hfa] at hsub; exact ⟨e, hsub e (by simp), rfl⟩
  | some a =>
    rw [hfa] at hsub
    by_cases hab : a.bytes = e.bytes
    · exact ⟨a, hsub a (by simp only [hab, beq_self_eq_true, ite_true]; simp), hab⟩
    · exact ⟨e, hsub e (by simp [hab]), rfl⟩

/-- An instruction is placeable if, whenever it is encodable, one of its rows encodes and is like
`r₀`: its encoding with a 32-bit displacement then has the length of `r₀`'s, whatever the values
of its constants (labels included). -/
theorem placeable_of_row (i : Instr) (r₀ : Row)
    (h : ∀ val : Val, (i.inScope && i.isEncodable val) = true →
      ∃ r ∈ rows i val, r.Like r₀ ∧ (r.encode val false).isSome) : Placeable i := by
  refine ⟨((r₀.encode zeros true).map (·.bytes.length)).getD 0, ?_⟩
  intro _ lower hp
  obtain ⟨r, hr, hlike, hs⟩ := h _ hp
  rw [← Row.encode_isSome_wide] at hs
  obtain ⟨e, he⟩ := Option.isSome_iff_exists.mp hs
  obtain ⟨e₀, he₀, hlen⟩ := Row.encode_like _ r r₀ hlike e he
  obtain ⟨e', hmem, hb⟩ := mem_encodings_of_row i _ r hr e he
  obtain ⟨c, hc⟩ := encode_of_mem hmem
  refine ⟨c, e', hc, ?_⟩
  rw [he₀, hb, ← hlen]; rfl

/-- Some row of an encodable instruction encodes. -/
theorem exists_row (i : Instr) (val : Val) (h : (i.inScope && i.isEncodable val) = true) :
    ∃ r ∈ rows i val, (r.encode val false).isSome := by
  obtain ⟨e, he⟩ := List.exists_mem_of_ne_nil _ ((encodings_ne_nil_iff i val).mpr h)
  obtain ⟨r, hr, wide, hw⟩ := mem_encodings he
  refine ⟨r, hr, ?_⟩
  cases wide
  · rw [hw]; rfl
  · rw [← Row.encode_isSome_wide, hw]; rfl

/-- An instruction with one row, which does not depend on the values of its constants, is placeable. -/
theorem placeable_of_one_row (i : Instr) (r₀ : Row) (hrows : ∀ val, rows i val = [r₀]) : Placeable i :=
  placeable_of_row i r₀ fun val hp => by
    obtain ⟨r, hr, hs⟩ := exists_row i val hp
    rw [hrows, List.mem_singleton] at hr
    subst hr
    exact ⟨r, by rw [hrows]; simp, ⟨rfl, rfl, rfl, Places.Like.refl _⟩, hs⟩

theorem alu_mr_placeable (A : Alu) (w : Width) (m : AddrExpr) (s : Reg w) :
    Placeable (.regular .W64 w (A.kop (.mem m) (.regOrMem (.reg s)))) :=
  placeable_of_one_row _ _ fun val => ((A.encoder w) (.mem m) (.regOrMem (.reg s)) val).1

theorem alu_rm_placeable (A : Alu) (w : Width) (d : Reg w) (m : AddrExpr) :
    Placeable (.regular .W64 w (A.kop (.reg d) (.regOrMem (.mem m)))) :=
  placeable_of_one_row _ _ fun val => ((A.encoder w) (.reg d) (.regOrMem (.mem m)) val).1

theorem alu_rr_placeable (A : Alu) (w : Width) (d s : Reg w) :
    Placeable (.regular .W64 w (A.kop (.reg d) (.regOrMem (.reg s)))) :=
  placeable_of_fixed _ literals fun _ p => by
    obtain ⟨h0, h2, h1, h3, -⟩ := A.encoding
    cases w <;> simp only [encodings, ((A.encoder _) _ _ _).1, aluRows, row, formRow, FormName.digits, Width.beq_eq,
      reduceCtorEq, decide_true, decide_false, ite_true, ite_false, h0, h1, h2, h3, aluEnc, List.nil_append] <;> rfl

theorem mul_r64_placeable (s : Reg64) : Placeable (.regular .W64 .W64 (.mul (.reg (.low s .W64)))) :=
  placeable_of_fixed _ literals fun _ _ => rfl

/-- `jcc` to any label is placeable with its `rel32` form, 6 bytes: wherever the label is within
32 bits of the end of a 6-byte instruction. -/
theorem jcc_placeable (w : Width) (cc : CondCode) (l : Label) : Placeable (.regular .W64 w (.jcc cc l)) := by
  refine ⟨6, ?_⟩
  intro _ lower hp
  generalize hv : (fun c : ConstExpr => c.value ⟨lower, lower + Int64.ofNat 6⟩) = val at hp ⊢
  simp only [Instr.inScope, Instr.isEncodable, Bool.true_and] at hp
  cases hr : val (relTo l) with
  | none => simp [hr] at hp
  | some rel =>
    simp only [hr] at hp
    obtain ⟨fd, hfd⟩ := Option.isSome_iff_exists.mp (jcc_forms cc).2
    let r : Row := row0 fd [.imm (leBytes 4 (rel.toInt % 2 ^ 32).toNat)]
    have hrow : r ∈ rows (.regular .W64 w (.jcc cc l)) val := by
      simp [rows, jccRows, hr, hp, hfd, r]
    obtain ⟨e, he, he', hlen⟩ :
        ∃ e, r.encode val false = some e ∧ r.encode val true = some e ∧ e.bytes.length = 6 := by
      cases cc <;> (have h := hfd.symm; simp only [CondCode.formStem] at h; cases h) <;>
        exact ⟨_, rfl, rfl, by simp [r, leBytes, row0, formRow, FormName.opcodeBytes, FormName.digits,
          FormEncoding.sizeFor, FormName.encoding, escOf]⟩
    have hmem : e ∈ encodings (.regular .W64 w (.jcc cc l)) val := by
      simp only [encodings, List.mem_flatMap]
      exact ⟨r, hrow, by simp [Row.encodings, he, he']⟩
    obtain ⟨c, hc⟩ := encode_of_mem hmem
    exact ⟨c, e, hc, hlen⟩

end KrakenSDM.Spec
