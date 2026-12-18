import Binman.DevL

/-! # The third device model: the safety invariant -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design} {Y : DLCfg}

/-- Thread `t` holds buffer `a` in some place (slot, token, or leaf). -/
def FHo (o : Pos → Option (Nat × Nat)) (t a : Nat) : Prop := ∃ p g, p.thr = t ∧ o p = some (a, g)

/-- A leaf in flight of thread `t` loaded cycle `c`. -/
def LkCo (lk : Nat → LK) (t c : Nat) : Prop :=
  (∃ lst n, lk t = .lend c lst n) ∨ (∃ j, lk t = .take c j)

/-- The invariant of the third device model. -/
structure DLInv (C : Cfg) (Y : DLCfg) (s : LSt) : Prop where
  live : ∀ a, s.dlive a ↔ s.bs a ≠ BL.dead
  hold : ∀ p a g, s.own p = some (a, g) → g = s.gen a
  uniq : ∀ p q a g g', s.own p = some (a, g) → s.own q = some (a, g') → p = q
  thr : ∀ p a g, s.own p = some (a, g) → p.thr < C.nt
  bsl : ∀ t i a g, s.own (.sl t i) = some (a, g) → s.bs a = BL.free
  bst : ∀ t n a g, s.own (.tk t n) = some (a, g) → s.bs a = BL.lent
  lkI : ∀ t, s.lk t = LK.idle ↔ s.own (.lf t) = none
  lkL : ∀ t c lst n a g, s.lk t = .lend c lst n → s.own (.lf t) = some (a, g) → s.bs a = BL.free
  lkT : ∀ t c j a g, s.lk t = .take c j → s.own (.lf t) = some (a, g) → s.bs a = BL.lent
  cy : ∀ t c, LkCo s.lk t c →
    c = cyc s.h.ep ∨ (c + 1 = cyc s.h.ep ∧ s.h.seen t < s.h.ep ∧ isMark s.h.ep)
  mkd : isMark s.h.ep → ∀ t a, t < C.nt → s.h.seen t = s.h.ep → FHo s.own t a → s.dmark a
  post : postMark s.h → ∀ t a, FHo s.own t a → s.dmark a ∨ s.stamp a = cyc s.h.ep
  stle : ∀ a, s.stamp a ≤ cyc s.h.ep
  map : ∀ a, s.mapped a →
    s.bs a = BL.lent ∨ s.bs a = BL.quar ∨ (s.bs a = BL.free ∧ Y.vouched a = true)
  poolm : ∀ a, s.bs a = BL.pool ↔ a ∈ s.pool
  nodup : s.pool.Nodup
  plen : s.pool.length ≤ Y.K
  qv : ∀ a, s.bs a = BL.quar → Y.vouched a = true

theorem DLInv.ofInit : DLInv C Y linit := by
  refine ⟨fun a => by simp [linit], fun _ _ _ h => by simp [linit] at h,
    fun _ _ _ _ _ h => by simp [linit] at h, fun _ _ _ h => by simp [linit] at h,
    fun _ _ _ _ h => by simp [linit] at h, fun _ _ _ _ h => by simp [linit] at h,
    fun _ => by simp [linit], fun _ _ _ _ _ _ _ h => by simp [linit] at h,
    fun _ _ _ _ _ _ h => by simp [linit] at h, fun _ _ h => ?_, fun _ _ _ _ _ h => ?_,
    fun _ _ _ h => ?_, fun _ => by simp [linit], fun _ h => by simp [linit] at h,
    fun _ => by simp [linit], by simp [linit], by simp [linit], fun _ h => by simp [linit] at h⟩
  · rcases h with ⟨_, _, h⟩ | ⟨_, h⟩ <;> simp [linit] at h
  · obtain ⟨_, _, _, h⟩ := h; simp [linit] at h
  · obtain ⟨_, _, _, h⟩ := h; simp [linit] at h

namespace DLInv

variable {s : LSt}

/-- A held buffer is free or lent. -/
theorem held_bs (J : DLInv C Y s) {p : Pos} {a g : Nat} (h : s.own p = some (a, g)) :
    s.bs a = BL.free ∨ s.bs a = BL.lent := by
  cases p with
  | sl t i => exact .inl (J.bsl t i a g h)
  | tk t n => exact .inr (J.bst t n a g h)
  | lf t =>
    cases hk : s.lk t with
    | idle => rw [(J.lkI t).mp hk] at h; cases h
    | lend c lst n => exact .inl (J.lkL t c lst n a g hk h)
    | take c j => exact .inr (J.lkT t c j a g hk h)

/-- An eligible buffer has no holder. -/
theorem unheld (J : DLInv C Y s) {a : Nat} (he : Elig s a) : ∀ p g, s.own p ≠ some (a, g) := by
  intro p g h
  obtain ⟨hin, _, hm, hs⟩ := he
  have hp : postMark s.h := by rcases hin with h | h | h | h <;> simp [postMark, h]
  rcases J.post hp p.thr a ⟨p, g, rfl, h⟩ with h1 | h1
  · exact hm h1
  · omega

/-- Steps that only move holders within a thread, or drop them, and change the leaves. -/
theorem ownStep (J : DLInv C Y s) {o : Pos → Option (Nat × Nat)} {lk : Nat → LK}
    (ho : ∀ p x, o p = some x → ∃ q, q.thr = p.thr ∧ s.own q = some x)
    (hu : ∀ p q a g g', o p = some (a, g) → o q = some (a, g') → p = q)
    (hsl : ∀ t i a g, o (.sl t i) = some (a, g) → s.bs a = BL.free)
    (htk : ∀ t n a g, o (.tk t n) = some (a, g) → s.bs a = BL.lent)
    (hI : ∀ t, lk t = LK.idle ↔ o (.lf t) = none)
    (hL : ∀ t c lst n a g, lk t = .lend c lst n → o (.lf t) = some (a, g) → s.bs a = BL.free)
    (hT : ∀ t c j a g, lk t = .take c j → o (.lf t) = some (a, g) → s.bs a = BL.lent)
    (hc : ∀ t c, LkCo lk t c →
      c = cyc s.h.ep ∨ (c + 1 = cyc s.h.ep ∧ s.h.seen t < s.h.ep ∧ isMark s.h.ep)) :
    DLInv C Y { s with own := o, lk := lk } := by
  have hfh : ∀ t a, FHo o t a → FHo s.own t a := by
    rintro t a ⟨p, g, rfl, h⟩
    obtain ⟨q, hq, h'⟩ := ho p _ h
    exact ⟨q, g, hq, h'⟩
  refine ⟨J.live, fun p a g h => ?_, hu, fun p a g h => ?_, hsl, htk, hI, hL, hT, hc,
    fun hm t a ht hse h => J.mkd hm t a ht hse (hfh t a h),
    fun hp t a h => J.post hp t a (hfh t a h), J.stle, J.map, J.poolm, J.nodup, J.plen, J.qv⟩
  · obtain ⟨q, _, h'⟩ := ho p _ h; exact J.hold q a g h'
  · obtain ⟨q, hq, h'⟩ := ho p _ h; rw [← hq]; exact J.thr q a g h'

end DLInv

end Binman
