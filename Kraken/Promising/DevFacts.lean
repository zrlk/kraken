/-
Facts about the device-access rule (`devSuccs`, `Thread.lean`): its closed
form, and what it leaves unchanged.
-/
import Kraken.Promising.Thread

namespace Kraken.Promising

local macro "omega_t" : tactic => `(tactic| ((try simp only [Time, View] at *); omega))

theorem Loc.compare_eq_eq_iff {a b : Loc} : compare a b = .eq ↔ a = b := by
  show (compare a.addr.toNat b.addr.toNat).then (compare a.bytes b.bytes) = .eq ↔ _
  rw [Ordering.then_eq_eq, Nat.compare_eq_eq, Nat.compare_eq_eq]
  constructor
  · rintro ⟨h1, h2⟩
    cases a; cases b
    simp only at h1 h2
    rw [BitVec.eq_of_toNat_eq h1, h2]
  · rintro rfl; exact ⟨rfl, rfl⟩

namespace Views

theorem find?_setSorted {β} (xs : List (Loc × β)) (l l' : Loc) (b : β) :
    (setSorted xs l b).find? (·.1 == l') = if l' = l then some (l, b) else xs.find? (·.1 == l') := by
  induction xs with
  | nil =>
    by_cases h : l' = l
    · subst h; simp [setSorted]
    · simp [setSorted, h, Ne.symm h]
  | cons p rest ih =>
    obtain ⟨l₀, b₀⟩ := p
    simp only [setSorted]
    split
    · by_cases h : l' = l
      · subst h; simp
      · simp [h, Ne.symm h]
    · next hc =>
      have : l = l₀ := Loc.compare_eq_eq_iff.mp hc
      subst this
      by_cases h : l' = l
      · subst h; simp
      · simp [h, Ne.symm h]
    · next hc =>
      have hne : l ≠ l₀ := fun h => by
        subst h; rw [Loc.compare_eq_eq_iff.mpr rfl] at hc; cases hc
      by_cases h0 : l₀ = l'
      · subst h0; simp [Ne.symm hne]
      · simp [h0, ih]

theorem getCoh_setCoh (v : Views) (l l' : Loc) (t : View) :
    (v.setCoh l t).getCoh l' = if l' = l then max (v.getCoh l) t else v.getCoh l' := by
  simp only [getCoh, setCoh, find?_setSorted]
  split <;> simp

/-- `==` on peripheral addresses is equality, through `decide`: the generic
`beq_iff_eq`/`beq_self_eq_true` route for `BitVec` goes through its `Ord`
lawfulness instances (`BitVec.instLawfulEqOrd`, `BitVec.instTransOrd`), which
use `Classical.choice`. -/
theorem pbeq_iff {a b : BitVec 64} : (a == b) = true ↔ a = b := decide_eq_true_iff

theorem find?_setSortedP {β} (xs : List (BitVec 64 × β)) (p p' : BitVec 64) (b : β) :
    (setSortedP xs p b).find? (·.1 == p') = if p' = p then some (p, b) else xs.find? (·.1 == p') := by
  have hne {a c : BitVec 64} (h : a ≠ c) : (a == c) = false :=
    Bool.eq_false_iff.mpr fun e => h (pbeq_iff.mp e)
  have hself (a : BitVec 64) : (a == a) = true := pbeq_iff.mpr rfl
  induction xs with
  | nil =>
    by_cases h : p' = p
    · subst h; simp only [setSortedP, List.find?_cons, hself, List.find?_nil, ite_true]
    · simp only [setSortedP, List.find?_cons, hne (Ne.symm h), List.find?_nil, h, ite_false]
  | cons q rest ih =>
    obtain ⟨p₀, b₀⟩ := q
    simp only [setSortedP]
    split
    · by_cases h : p' = p
      · subst h; simp only [List.find?_cons, hself, ite_true]
      · simp only [List.find?_cons, hne (Ne.symm h), h, ite_false]
    · next hc =>
      have : p = p₀ := BitVec.eq_of_toNat_eq (Nat.compare_eq_eq.mp hc)
      subst this
      by_cases h : p' = p
      · subst h; simp only [List.find?_cons, hself, ite_true]
      · simp only [List.find?_cons, hne (Ne.symm h), h, ite_false]
    · next hc =>
      have hne' : p ≠ p₀ := fun h => by
        subst h; rw [Nat.compare_eq_eq.mpr rfl] at hc; cases hc
      by_cases h0 : p₀ = p'
      · subst h0; simp only [List.find?_cons, hself, Ne.symm hne', ite_false]
      · simp only [List.find?_cons, hne h0, ih]

theorem getPcoh_setPcoh (v : Views) (p p' : BitVec 64) (t : View) :
    (v.setPcoh p t).getPcoh p' = if p' = p then max (v.getPcoh p) t else v.getPcoh p' := by
  simp only [getPcoh, setPcoh, find?_setSortedP]
  split <;> simp

theorem getPcoh_le_setPcoh (v : Views) (p p' : BitVec 64) (t : View) :
    v.getPcoh p' ≤ (v.setPcoh p t).getPcoh p' := by
  rw [getPcoh_setPcoh]; split
  · next h => subst h; exact Nat.le_max_left _ _
  · exact Nat.le_refl _

theorem le_getPcoh_setPcoh (v : Views) (p : BitVec 64) (t : View) : t ≤ (v.setPcoh p t).getPcoh p := by
  rw [getPcoh_setPcoh, ite_eq_left rfl]; exact Nat.le_max_right _ _

@[simp] theorem getCoh_setPcoh (v : Views) (p : BitVec 64) (t : View) (l : Loc) :
    (v.setPcoh p t).getCoh l = v.getCoh l := rfl

/-- A promise above its dead bound is above `coh` of its location. -/
theorem getCoh_le_deadBound (v : Views) (w : Msg) : v.getCoh w.loc ≤ v.deadBound w :=
  Nat.le_max_left _ _

/-- The dead bound of an untagged message. -/
theorem deadBound_of_none (v : Views) {w : Msg} (h : w.dev = none) :
    v.deadBound w = max (v.getCoh w.loc) (max v.vwNew v.vCAP) := by
  simp only [deadBound, h]

/-- `deadBound` grows with the views it reads. -/
theorem deadBound_mono {a b : Views} (hc : ∀ l, a.getCoh l ≤ b.getCoh l) (hp : ∀ p, a.getPcoh p ≤ b.getPcoh p)
    (h1 : a.vrNew ≤ b.vrNew) (h2 : a.vwNew ≤ b.vwNew) (h3 : a.vCAP ≤ b.vCAP) (w : Msg) :
    a.deadBound w ≤ b.deadBound w := by
  obtain ⟨l, _, _, d⟩ := w
  have := hc l
  rcases d with _ | ⟨p, _ | _⟩
  · simp only [deadBound]; omega_t
  · have := hp p; simp only [deadBound]; omega_t
  · have := hp p; simp only [deadBound]; omega_t

end Views

section Rules

variable (A : Arch) (tid : Nat) (iv : InstrViews)

/-- **The device-access rule in closed form**: the value is one of `vals`; the
arrival fulfils an outstanding promise `t` of the same message above the bound,
or arrives now at `|M| + 1` (above the bound); either way the context after is
`afterDev`. -/
theorem mem_devSuccs_iff {c : Ctx} {op : DevOp} {pr : BitVec 64} {dl : Loc} {vals : List Val}
    {v : Val} {c' : Ctx} :
    (v, c') ∈ devSuccs A tid iv c op pr dl vals ↔ v ∈ vals ∧
      ((∃ t ∈ c.prom, c.mem.get? t = some (devMsg tid (op.prof A) pr dl v) ∧
          devBound iv c (op.prof A) pr dl < t ∧ c' = afterDev iv c (op.prof A) pr dl v t true) ∨
       (devBound iv c (op.prof A) pr dl < c.mem.last + 1 ∧
          c' = afterDev iv (devNowCtx tid iv c (op.prof A) pr dl v) (op.prof A) pr dl v
            (c.mem.last + 1) false)) := by
  simp only [devSuccs, List.mem_flatMap, List.mem_append, List.mem_filterMap, List.mem_ite_nil_right,
    List.mem_singleton, Prod.mk.injEq]
  constructor
  · rintro ⟨v0, hv0, (⟨t, ht, h⟩ | ⟨hb, rfl, rfl⟩)⟩
    · split at h
      · next hc =>
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        exact ⟨hv0, .inl ⟨t, ht, hc.1, hc.2, rfl⟩⟩
      · cases h
    · exact ⟨hv0, .inr ⟨hb, rfl⟩⟩
  · rintro ⟨hv, (⟨t, ht, hg, hb, rfl⟩ | ⟨hb, rfl⟩)⟩
    · exact ⟨v, hv, .inl ⟨t, ht, by rw [ite_eq_left ⟨hg, hb⟩]⟩⟩
    · exact ⟨v, hv, .inr ⟨hb, rfl, rfl⟩⟩

@[simp] theorem afterDev_mem (c : Ctx) (op : DevOp) (pr : BitVec 64) (dl : Loc) (v : Val) (t : Time)
    (ful : Bool) : (afterDev iv c op pr dl v t ful).mem = c.mem := rfl

@[simp] theorem afterDev_promisedNow (c : Ctx) (op : DevOp) (pr : BitVec 64) (dl : Loc) (v : Val)
    (t : Time) (ful : Bool) : (afterDev iv c op pr dl v t ful).promisedNow = c.promisedNow := rfl

@[simp] theorem afterDev_prom (c : Ctx) (op : DevOp) (pr : BitVec 64) (dl : Loc) (v : Val)
    (t : Time) (ful : Bool) : (afterDev iv c op pr dl v t ful).prom = c.prom.erase t := rfl

@[simp] theorem devNowCtx_mem (c : Ctx) (op : DevOp) (pr : BitVec 64) (dl : Loc) (v : Val) :
    (devNowCtx tid iv c op pr dl v).mem = (c.mem.append (devMsg tid op pr dl v)).1 := rfl

@[simp] theorem devNowCtx_prom (c : Ctx) (op : DevOp) (pr : BitVec 64) (dl : Loc) (v : Val) :
    (devNowCtx tid iv c op pr dl v).prom = c.prom ++ [c.mem.last + 1] := rfl

@[simp] theorem devNowCtx_views (c : Ctx) (op : DevOp) (pr : BitVec 64) (dl : Loc) (v : Val) :
    (devNowCtx tid iv c op pr dl v).views = c.views := rfl

/-- The views a device access grows: every `coh` and `pcoh` grows, the register's
`coh` and the peripheral's `pcoh` reach the arrival, and `vrNew`, `vwNew`, `vCAP`
grow. -/
theorem afterDev_grow (c : Ctx) (op : DevOp) (pr : BitVec 64) (dl : Loc) (v : Val) (t : Time) (ful : Bool) :
    (∀ l, c.views.getCoh l ≤ (afterDev iv c op pr dl v t ful).views.getCoh l) ∧
    (∀ p, c.views.getPcoh p ≤ (afterDev iv c op pr dl v t ful).views.getPcoh p) ∧
    t ≤ (afterDev iv c op pr dl v t ful).views.getCoh dl ∧
    t ≤ (afterDev iv c op pr dl v t ful).views.getPcoh pr ∧
    c.views.vrNew ≤ (afterDev iv c op pr dl v t ful).views.vrNew ∧
    c.views.vwNew ≤ (afterDev iv c op pr dl v t ful).views.vwNew ∧
    c.views.vCAP ≤ (afterDev iv c op pr dl v t ful).views.vCAP := by
  have hc : ∀ (vs : Views) l, vs.getCoh l ≤ ((vs.setPcoh pr t).setCoh dl t).getCoh l := fun vs l => by
    rw [Views.getCoh_setCoh, Views.getCoh_setPcoh]; split
    · next h => subst h; exact Nat.le_max_left _ _
    · exact Nat.le_refl _
  have hc' : ∀ (vs : Views), t ≤ ((vs.setPcoh pr t).setCoh dl t).getCoh dl := fun vs => by
    rw [Views.getCoh_setCoh, ite_eq_left rfl]; exact Nat.le_max_right _ _
  have hp : ∀ (vs : Views) p, ((vs.setPcoh pr t).setCoh dl t).getPcoh p = (vs.setPcoh pr t).getPcoh p :=
    fun _ _ => rfl
  cases op with
  | rd k =>
    refine ⟨hc _, fun p => (hp _ p).symm ▸ Views.getPcoh_le_setPcoh _ _ _ _, hc' _,
      (hp _ pr).symm ▸ Views.le_getPcoh_setPcoh _ _ _, ?_, ?_, ?_⟩ <;>
      simp only [afterDev] <;> (try split) <;> omega_t
  | wr k =>
    refine ⟨hc _, fun p => (hp _ p).symm ▸ Views.getPcoh_le_setPcoh _ _ _ _, hc' _,
      (hp _ pr).symm ▸ Views.le_getPcoh_setPcoh _ _ _, ?_, ?_, ?_⟩ <;>
      simp only [afterDev, Views.setCoh, Views.setPcoh] <;> omega_t

/-- `deadBound` grows across a device access. -/
theorem afterDev_deadBound (c : Ctx) (op : DevOp) (pr : BitVec 64) (dl : Loc) (v : Val) (t : Time) (ful : Bool)
    (w : Msg) : c.views.deadBound w ≤ (afterDev iv c op pr dl v t ful).views.deadBound w := by
  obtain ⟨h1, h2, -, -, h3, h4, h5⟩ := afterDev_grow iv c op pr dl v t ful
  exact Views.deadBound_mono h1 h2 h3 h4 h5 w

/-- The arrival message does not depend on the profile. -/
@[simp] theorem devMsg_prof (op : DevOp) (pr : BitVec 64) (dl : Loc) (v : Val) :
    devMsg tid (op.prof A) pr dl v = devMsg tid op pr dl v := by
  cases op <;> rfl

/-- An arrival's own dead bound is below its access's bound. -/
theorem deadBound_devMsg_le (c : Ctx) (op : DevOp) (pr : BitVec 64) (dl : Loc) (v : Val) :
    c.views.deadBound (devMsg tid op pr dl v) ≤ devBound iv c op pr dl := by
  cases op <;> simp only [devMsg, DevOp.dir, Views.deadBound, devBound] <;> (try split) <;> omega_t

/-- A device access grows `coh`, `pcoh`, `vrNew`, `vwNew` and `vCAP`. -/
theorem devSuccs_grow_views {c : Ctx} {op : DevOp} {pr : BitVec 64} {dl : Loc} {vals : List Val}
    {v : Val} {c' : Ctx} (h : (v, c') ∈ devSuccs A tid iv c op pr dl vals) :
    (∀ l, c.views.getCoh l ≤ c'.views.getCoh l) ∧ (∀ p, c.views.getPcoh p ≤ c'.views.getPcoh p) ∧
    c.views.vrNew ≤ c'.views.vrNew ∧ c.views.vwNew ≤ c'.views.vwNew ∧ c.views.vCAP ≤ c'.views.vCAP := by
  rcases ((mem_devSuccs_iff A tid iv).mp h).2 with ⟨t, _, _, _, rfl⟩ | ⟨_, rfl⟩
  · obtain ⟨h1, h2, -, -, h3, h4, h5⟩ := afterDev_grow iv c (op.prof A) pr dl v t true
    exact ⟨h1, h2, h3, h4, h5⟩
  · obtain ⟨h1, h2, -, -, h3, h4, h5⟩ :=
      afterDev_grow iv (devNowCtx tid iv c (op.prof A) pr dl v) (op.prof A) pr dl v (c.mem.last + 1) false
    exact ⟨h1, h2, h3, h4, h5⟩

/-- A device access changes the memory only by appending its arrival. -/
theorem devSuccs_mem {c : Ctx} {op : DevOp} {pr : BitVec 64} {dl : Loc} {vals : List Val}
    {v : Val} {c' : Ctx} (h : (v, c') ∈ devSuccs A tid iv c op pr dl vals) :
    c'.mem = c.mem ∨ c'.mem = (c.mem.append (devMsg tid (op.prof A) pr dl v)).1 := by
  rcases ((mem_devSuccs_iff A tid iv).mp h).2 with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩
  · exact .inl (afterDev_mem iv _ _ _ _ _ _ _)
  · exact .inr (by rw [afterDev_mem, devNowCtx_mem])

end Rules

end Kraken.Promising
