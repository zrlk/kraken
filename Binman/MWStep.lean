import Binman.MW

/-! # Several tracing workers: the base steps commute with the scan state

A base step that keeps the scan state (`Plain`) neither reads nor writes `sc`, `sd`, `cr`
(only `tr`, the scan steps, `rE5` and `rE0` do), so it is also a step from every worker's view,
to that worker's view of the result. -/

namespace Binman

open Classical

noncomputable section

variable {C : Cfg} {D : Design}

section setW
variable (s : St) (k : WScan)

theorem ldSt_setW (t : Nat) (h : Bool) (a f j : Nat) (sr : Ref) :
    ldSt (s.setW k) t h a f j sr = (ldSt s t h a f j sr).setW k := by
  unfold ldSt St.setW; dsimp only; split <;> rfl

theorem ackSt_setW (c : Nat) : ackSt C (s.setW k) c = (ackSt C s c).setW k := by
  unfold ackSt St.setW; dsimp only; split <;> rfl

theorem ckSt_setW (t : Nat) (Dp : Nat → Prop) : ckSt C (s.setW k) t Dp = (ckSt C s t Dp).setW k := by
  unfold ckSt; rw [ackSt_setW]; rfl

theorem resSt_setW (t c : Nat) (Dp : Nat → Prop) :
    (let s1 := { s.setW k with parked := upd (s.setW k).parked t False, cpu := upd (s.setW k).cpu t c }
     if (s.setW k).seen t < (s.setW k).ep then ckSt C s1 t Dp else ackSt C s1 c) =
    (let s1 := { s with parked := upd s.parked t False, cpu := upd s.cpu t c }
     if s.seen t < s.ep then ckSt C s1 t Dp else ackSt C s1 c).setW k := by
  have e : ({ s.setW k with parked := upd (s.setW k).parked t False, cpu := upd (s.setW k).cpu t c } : St) =
      ({ s with parked := upd s.parked t False, cpu := upd s.cpu t c } : St).setW k := rfl
  show (if s.seen t < s.ep then _ else _) = _
  rw [e]
  by_cases hc : s.seen t < s.ep
  · simp only [hc, ↓reduceIte, ckSt_setW]
  · simp only [hc, ↓reduceIte, ackSt_setW]

end setW

/-- **commute**: a plain base step from a state with no scan open is also a step from the
state with any scan state put in. -/
theorem Step.setW {s s' : St} {l : Lbl} (hst : Step C D s l s') (hP : Plain s s')
    (hfs : D.fs = true) (hsc : s.sc = none) (hstg : s.rstage ≠ 0 → s.cp = .trace) (k : WScan) :
    Step C D (s.setW k) l (s'.setW k) := by
  cases hst with
  | ld t h i f j a e o hc hi hj hs =>
    have h' := Step.ld (C := C) (D := D) (s.setW k) t h i f j a e o hc hi hj hs
    rw [ldSt_setW] at h'; exact h'
  | sl t h a f j sr x e o hp => exact .sl _ t h a f j sr x e o hp
  | hl t h a f j sr v w hp => exact .hl _ t h a f j sr v w hp
  | st t h i f j a e o hc hi hj hs hf => exact .st _ t h i f j a e o hc hi hj hs hf
  | mv t h i j hc hi hj => exact .mv _ t h i j hc hi hj
  | nul t h j hc hj => exact .nul _ t h j hc hj
  | al t j b hc hj hav ht => exact .al _ t j b hc hj hav ht
  | rc t k' j hc hj => exact .rc _ t k' j hc hj
  | rb t k' i j hc hi hj => exact .rb _ t k' i j hc hi hj
  | frT t i hc hd => exact .frT _ t i hc hd
  | frC t i ht hd => exact .frC _ t i ht hd
  | ck t Dp ht hp hcpu h0 h1 hlt hd hid =>
    have h' := Step.ck (C := C) (D := D) (s.setW k) t Dp ht hp hcpu h0 h1 hlt hd hid
    rw [ckSt_setW] at h'; exact h'
  | cAck c hc hid =>
    have h' := Step.cAck (C := C) (D := D) (s.setW k) c hc hid
    rw [ackSt_setW] at h'; exact h'
  | pk t hc => exact .pk _ t hc
  | res t c Dp ht hp hsv hex hc hid hd =>
    have h' := Step.res (C := C) (D := D) (s.setW k) t c Dp ht hp hsv hex hc hid hd
    rw [resSt_setW] at h'; exact h'
  | sp t u c j A arg hc hu hpu hes hcn hdj hav hA => exact .sp _ t u c j A arg hc hu hpu hes hcn hdj hav hA
  | ex t hc hd => exact .ex _ t hc hd
  | pkP t k' e o hc hd hn hk => exact .pkP _ t k' e o hc hd hn hk
  | wk t w k' e o ht hp hsv hr hdk hk => exact .wk _ t w k' e o ht hp hsv hr hdk hk
  | mg t c hc hcn hse hid => exact .mg _ t c hc hcn hse hid
  | scP t ht hp hlt hd => exact .scP _ t ht hp hlt hd
  | h1 hcp hhs hco => exact .h1 _ hcp hhs hco
  | h1c hcp hhs => exact .h1c _ hcp hhs
  | fl c hc => exact .fl _ c hc
  | tr x _ _ hf _ => rw [hfs] at hf; cases hf
  | trM x _ hcp hq _ =>
    by_cases hm : s.mark x
    · simp only [hm, ↓reduceIte] at hP
      have h2 : upd s.q x False x := (hP.tr hcp).2 x hq
      simp at h2
    · simp only [hm, ↓reduceIte] at hP
      have h2 : some x = s.sc := hP.sc
      rw [hsc] at h2; cases h2
  | trR x f _ hs => rw [hsc] at hs; cases hs
  | trC x f v _ hs => rw [hsc] at hs; cases hs
  | trE x _ hs => rw [hsc] at hs; cases hs
  | rS hcp h0 => exact absurd ⟨h0, rfl⟩ hP.nrs
  | rX => exact .rX _
  | rB5 c h5 h1 hc hb => exact .rB5 _ c h5 h1 hc hb
  | rQ5 h5 h1 hrb hq hst => exact .rQ5 _ h5 h1 hrb hq hst
  | rA5 t h5 h2 ht hpi => exact .rA5 _ t h5 h2 ht hpi
  | rE5 _ h2 =>
    have := (hP.tr (hstg (by omega))).1; cases this
  | rA0 t h5 h1 ht hpi => exact .rA0 _ t h5 h1 ht hpi
  | rB0 c h5 h1 hc => exact .rB0 _ c h5 h1 hc
  | rQ0 h5 h1 hra hrb hq hst => exact .rQ0 _ h5 h1 hra hrb hq hst
  | rE0 _ h2 =>
    have := (hP.tr (hstg (by omega))).1; cases this
  | ch E hcp hy ht => exact .ch _ E hcp hy ht
  | h3 hcp hhs => exact .h3 _ hcp hhs
  | h3c hcp hhs => exact .h3c _ hcp hhs
  | cpy x b hcp hev hm hrs hco hav ht => exact .cpy _ x b hcp hev hm hrs hco hav ht
  | ins x b hco =>
    have h' := Step.ins (C := C) (D := D) (s.setW k) x b hco
    by_cases hr : s.rs x = .untouched
    · have hr' : (s.setW k).rs x = .untouched := hr
      simp only [hr', hr, ↓reduceIte] at h' ⊢; exact h'
    · have hr' : ¬ (s.setW k).rs x = .untouched := hr
      simp only [hr', hr, ↓reduceIte] at h' ⊢; exact h'
  | rd hcp hall hco => exact .rd _ hcp hall hco

end

end Binman
