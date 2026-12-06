import WeakCore.TermRun
import Scc.Lower.Obj

/-!
# The self-identifying header: why the header test separates headers from trace words

`Scc.Obj.isHeader` (`Scc/LAYOUT.md` §2, "The header test") calls a word a header when its low
three bits are `111` and it is at least `2^8`.  This file checks the two facts the test rests on:

* **every header passes it** (`header0_tag`, `header0_ge`, `isHeader_alloc`): `header0`'s tag bits
  are all ones, and a header with `n + m ≥ 1` (or a nonzero length) is at least `2^8`;
* **no niche-encoded word passes it** (`encodeArm_slot_le`, `encodeArm_num`): stated over
  WeakCore's own `encodeArm`, `armsOf` and `info`, so a WeakCore change that breaks it breaks this
  build.  A pointer arm of a niche sum carries the slot `#pointer arms before it`, at most 6
  because a niche sum has at most seven pointer arms (`tagSlots = 8`, one slot reserved); a
  payload-free arm is the number `j`, its arm index, which the lowering keeps below 256
  (`Scc.Obj.nicheArmsMax`, `Scc.Lower.layoutErr`).
-/

open CoreLang TermRun

namespace Scc.Obj.HeaderTag

/-! ## Every header passes the test -/

theorem default_fields : ({} : ObjLayout).tagBits = 3 ∧ ({} : ObjLayout).kindBits = 2 ∧
    ({} : ObjLayout).gcBits = 3 ∧ ({} : ObjLayout).nBits = 14 ∧ ({} : ObjLayout).mBits = 14 ∧
    ({} : ObjLayout).lenBits = 28 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem header0_eq {k : HeaderKind} {n m h : Nat} (hh : header0 {} k n m = some h) :
    h = 7 + k.code * 8 + n * 2 ^ 8 + m * 2 ^ 22 ∧ k.code < 4 ∧ n < 2 ^ 14 ∧ m < 2 ^ 14 ∧
      (k = .array → 0 < n + m) := by
  unfold header0 at hh
  split at hh
  · rename_i hc
    cases hh
    exact ⟨rfl, hc.1, hc.2.1, hc.2.2.1, hc.2.2.2⟩
  · cases hh

/-- **(a) The tag**: a header word of every kind has low bits `111`. -/
theorem header0_tag {k : HeaderKind} {n m h : Nat} (hh : header0 {} k n m = some h) : h % 8 = 7 := by
  obtain ⟨rfl, -⟩ := header0_eq hh
  omega

/-- **(a) The floor**: a header word with `n + m ≥ 1` is at least `2^8`. -/
theorem header0_ge {k : HeaderKind} {n m h : Nat} (hh : header0 {} k n m = some h)
    (hnm : 1 ≤ n + m) : 2 ^ 8 ≤ h := by
  obtain ⟨rfl, -⟩ := header0_eq hh
  rcases Nat.eq_zero_or_pos n with hn | hn
  · subst hn
    have : 1 ≤ m := by omega
    have : 2 ^ 8 ≤ m * 2 ^ 22 := by
      calc 2 ^ 8 ≤ 1 * 2 ^ 22 := by decide
        _ ≤ m * 2 ^ 22 := Nat.mul_le_mul_right _ this
    omega
  · have : 2 ^ 8 ≤ n * 2 ^ 8 := by
      calc 2 ^ 8 = 1 * 2 ^ 8 := by decide
        _ ≤ n * 2 ^ 8 := Nat.mul_le_mul_right _ hn
    omega

/-- The header the allocator stores, `h | len << 36` (`h + len·2^36`: `h < 2^36`), passes the
test whenever the object has a word or an element: `n + m ≥ 1` or `len ≥ 1`. -/
theorem isHeader_alloc {k : HeaderKind} {n m h : Nat} (hh : header0 {} k n m = some h) (len : Nat)
    (hne : 1 ≤ n + m ∨ 1 ≤ len) : isHeader {} (h + len * 2 ^ lenShift {}) = true := by
  have ht := header0_tag hh
  have hl : lenShift ({} : ObjLayout) = 36 := rfl
  have hn : nShift ({} : ObjLayout) = 8 := rfl
  have hg : headerTag ({} : ObjLayout) = 7 := rfl
  simp only [isHeader, hl, hn, hg, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  constructor
  · have : len * 2 ^ 36 = 8 * (len * 2 ^ 33) := by rw [Nat.mul_comm 8, Nat.mul_assoc]
    omega
  · rcases hne with hne | hne
    · have := header0_ge hh hne; omega
    · have : 2 ^ 8 ≤ len * 2 ^ 36 := by
        calc 2 ^ 8 ≤ 1 * 2 ^ 36 := by decide
          _ ≤ len * 2 ^ 36 := Nat.mul_le_mul_right _ hne
      omega

/-- An 8-aligned word plus a slot of at most 6 (a niche-tagged reference) fails the test, and
so does a number below 256 (a payload-free niche arm). -/
theorem not_isHeader_slot (b g : Nat) (hg : g ≤ 6) : isHeader {} (8 * b + g) = false := by
  have hn : nShift ({} : ObjLayout) = 8 := rfl
  have hg' : headerTag ({} : ObjLayout) = 7 := rfl
  simp only [isHeader, hn, hg', Bool.and_eq_false_iff, beq_eq_false_iff_ne]
  left; omega

theorem not_isHeader_small (j : Nat) (hj : j < 2 ^ 8) : isHeader {} j = false := by
  have hn : nShift ({} : ObjLayout) = 8 := rfl
  simp only [isHeader, hn, Bool.and_eq_false_iff, decide_eq_false_iff_not]
  right; omega

/-! ## No niche-encoded word passes the test (over WeakCore's definitions) -/

theorem leaf_ptrs (w : Option Idx) : (Arms.leaf w).ptrs = 0 := by
  unfold Arms.leaf; split <;> rfl

/-- The pointer-arm count of a type does not depend on the context (only type variables read
it, and a variable is never a pointer arm). -/
theorem ptrs_ctx : ∀ (t : Ty) (ρ ρ' : Ctx), (info ρ t).arms.ptrs = (info ρ' t).arms.ptrs := by
  intro t
  induction t with
  | sum a b iha ihb =>
      intro ρ ρ'
      have e : ∀ ρ : Ctx, (info ρ (.sum a b)).arms.ptrs = (info ρ a).arms.ptrs + (info ρ b).arms.ptrs := by
        intro ρ
        simp only [info]
        split
        · rfl
        · split <;> rfl
      rw [e, e, iha ρ ρ', ihb ρ ρ']
  | mu t ih => intro ρ ρ'; exact ih _ _
  | tex _ t ih => intro ρ ρ'; exact ih _ _
  | iall t ih => intro ρ ρ'; exact ih _ _
  | iex t ih => intro ρ ρ'; exact ih _ _
  | refine t _ ih => intro ρ ρ'; exact ih _ _
  | _ => intro ρ ρ'; simp only [info, Info.leaf, leaf_ptrs]

theorem sum_ptrs (a b : Ty) :
    (info Ty.top (.sum a b)).arms.ptrs = (info Ty.top a).arms.ptrs + (info Ty.top b).arms.ptrs := by
  simp only [info]
  split
  · rfl
  · split <;> rfl

/-- A pointer-ish arm (`Ptr`, `Ptr?`, `Loc`) spends one pointer slot. -/
theorem ptrish_ptrs {t : Ty} (h : isPtrish t = true) : (info Ty.top t).arms.ptrs = 1 := by
  unfold isPtrish armK at h
  by_cases h1 : (info Ty.top t).arms = Arms.ptrArm
  · rw [h1]; rfl
  · by_cases h2 : (info Ty.top t).arms = Arms.optArm
    · rw [h2]; rfl
    · simp only [h1, h2, ite_false] at h
      split at h <;> simp at h

theorem leaf_le (t : Ty) : (([t] : List Ty).filter isPtrish).length ≤ (info Ty.top t).arms.ptrs := by
  cases h : isPtrish t
  · simp [List.filter, h]
  · simp [List.filter, h, ptrish_ptrs h]

/-- **The pointer arms of a flattened sum are at most its pointer slots.** -/
theorem ptrish_count_le : ∀ t : Ty, ((armsOf t).filter isPtrish).length ≤ (info Ty.top t).arms.ptrs := by
  intro t
  induction t with
  | sum a b iha ihb =>
      simp only [armsOf, List.filter_append, List.length_append, sum_ptrs]
      omega
  | mu t ih => simp only [armsOf, info]; rw [ptrs_ctx t _ Ty.top]; exact ih
  | tex _ t ih => simp only [armsOf, info]; rw [ptrs_ctx t _ Ty.top]; exact ih
  | iall t ih => simp only [armsOf, info]; rw [ptrs_ctx t _ Ty.top]; exact ih
  | iex t ih => simp only [armsOf, info]; rw [ptrs_ctx t _ Ty.top]; exact ih
  | refine t _ ih => simp only [armsOf, info]; exact ih
  | void => simp [armsOf]
  | _ => exact leaf_le _

/-- A niche sum has at most seven pointer arms (WeakCore's `tagSlots = 8`, one slot reserved for
the payload-free arms). -/
theorem niche_ptrish_le {t : Ty} (ht : t.tier = .niche) : ((armsOf t).filter isPtrish).length ≤ 7 := by
  have h := ptrish_count_le t
  simp only [Ty.tier, Arms.tier] at ht
  split at ht
  · rename_i hn
    have : (info Ty.top t).arms.ptrs + 1 ≤ 8 := hn.2
    omega
  · split at ht <;> cases ht

theorem take_ptrish_lt {as : List Ty} {j : Nat} {a : Ty} (ha : as[j]? = some a) (hp : isPtrish a = true) :
    ((as.take j).filter isPtrish).length + 1 ≤ (as.filter isPtrish).length := by
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp ha
  have e := List.take_append_drop j as
  rw [List.drop_eq_getElem_cons hj] at e
  have : (as.filter isPtrish).length =
      ((as.take j).filter isPtrish).length + 1 + ((as.drop (j + 1)).filter isPtrish).length := by
    conv => lhs; rw [← e]
    simp only [List.filter_append, List.filter_cons, hp, ite_true, List.length_append,
      List.length_cons]
    omega
  omega

/-- **(b) The slot of a niche-encoded reference is at most 6**: every word WeakCore's `encodeArm`
writes for a niche sum that is a reference `loc a g` has `g ≤ 6`, so its runtime word
`base + g` (an 8-aligned base) has low bits other than `111` (`not_isHeader_slot`). -/
theorem encodeArm_slot_le {t : Ty} (ht : t.tier = .niche) {j : Nat} {p q : List Word}
    (he : encodeArm t.tier (armsOf t) j p = some q) {w : Word} (hw : w ∈ q)
    {a : WeakMem.Address} {g : Nat} (hv : w.val = .loc a g) : g ≤ 6 := by
  have h7 := niche_ptrish_le ht
  rw [ht] at he
  simp only [encodeArm] at he
  cases harm : (armsOf t)[j]? with
  | none => simp [harm] at he
  | some arm =>
      simp only [harm, Option.bind_eq_bind, Option.bind_some] at he
      have hlt := fun hp => take_ptrish_lt harm hp
      repeat' split at he
      all_goals (try cases he)
      all_goals
        simp only [List.mem_singleton] at hw
        subst hw
        simp [cst, Promises.TVal.mk0] at hv
      all_goals
        obtain ⟨-, rfl⟩ := hv
        have hp : isPtrish arm = true := by unfold isPtrish; simp_all
        have := hlt hp
        omega

/-- **(b) A payload-free niche arm is its index**: every number word `encodeArm` writes for a niche
sum is the arm index `j`, below the number of arms (which the lowering keeps below 256:
`not_isHeader_small`). -/
theorem encodeArm_num {t : Ty} (ht : t.tier = .niche) {j : Nat} {p q : List Word}
    (he : encodeArm t.tier (armsOf t) j p = some q) {w : Word} (hw : w ∈ q)
    {i : Nat} (hv : w.val = .num i) : i = j ∧ j < (armsOf t).length := by
  rw [ht] at he
  simp only [encodeArm] at he
  cases harm : (armsOf t)[j]? with
  | none => simp [harm] at he
  | some arm =>
      have hj : j < (armsOf t).length := (List.getElem?_eq_some_iff.mp harm).1
      simp only [harm, Option.bind_eq_bind, Option.bind_some] at he
      repeat' split at he
      all_goals (try cases he)
      all_goals
        simp only [List.mem_singleton] at hw
        subst hw
        simp [cst, Promises.TVal.mk0] at hv
      all_goals exact ⟨hv.symm, hj⟩

/-- `Scc.Obj.sumArms` counts WeakCore's flattened arms. -/
theorem sumArms_eq : ∀ t : Ty, sumArms t = (armsOf t).length := by
  intro t
  induction t with
  | sum a b iha ihb => simp only [sumArms, armsOf, List.length_append, iha, ihb]
  | mu t ih => simpa only [sumArms, armsOf] using ih
  | tex _ t ih => simpa only [sumArms, armsOf] using ih
  | iall t ih => simpa only [sumArms, armsOf] using ih
  | iex t ih => simpa only [sumArms, armsOf] using ih
  | refine t _ ih => simpa only [sumArms, armsOf] using ih
  | _ => rfl

/-- An array header passes the test at every length: the lowering refuses zero-width elements
(`header0`). -/
theorem header0_array_ge {n m h : Nat} (hh : header0 {} .array n m = some h) : 2 ^ 8 ≤ h :=
  header0_ge hh (by have := (header0_eq hh).2.2.2.2 rfl; omega)

/-- **No niche word passes the header test**: for a niche sum the lowering accepts
(`sumArms t ≤ nicheArmsMax`), every word `encodeArm` writes is a reference `loc a g`, whose
runtime word `8·b + g` (an 8-aligned base) fails the test, or a number that fails it. -/
theorem encodeArm_not_isHeader {t : Ty} (ht : t.tier = .niche) (hk : sumArms t ≤ nicheArmsMax)
    {j : Nat} {p q : List Word} (he : encodeArm t.tier (armsOf t) j p = some q) {w : Word}
    (hw : w ∈ q) :
    (∀ a g, w.val = .loc a g → ∀ b, isHeader {} (8 * b + g) = false) ∧
    (∀ i, w.val = .num i → isHeader {} i = false) := by
  refine ⟨fun a g hv b => not_isHeader_slot b g (encodeArm_slot_le ht he hw hv), fun i hv => ?_⟩
  obtain ⟨rfl, hj⟩ := encodeArm_num ht he hw hv
  rw [← sumArms_eq] at hj
  exact not_isHeader_small _ (by simp only [nicheArmsMax] at hk; omega)

end Scc.Obj.HeaderTag
