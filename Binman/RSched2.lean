import Binman.RSched

/-! # Group 2: the healing scheduling steps, instantiated -/

namespace Binman

open Classical

variable {C : Cfg} {s : St}

theorem EpInv.m2 (E : EpInv C s) (h2 : s.rstage = 2) : isMark s.ep :=
  E.parity.1 (.inr (.inl (E.stage (by omega))))

theorem EpInv.cs_fin (E : EpInv C s) {c : Nat} (hc : c < C.nc)
    (hcp : s.cp = .ended ∨ s.cp = .chosen) : s.cseen c = s.ep :=
  (E.hs (by rcases hcp with h | h <;> simp [h])).2 c hc

theorem ackSt_fwdA (c a : Nat) : (ackSt C s c).fwdA a = s.fwdA a := by
  unfold ackSt; split
  · exact (htb_ps (C := C) (s := s) (fun r => ∃ k, s.cl c k = r) c).fwd a
  · rfl

/-- A thread parked has no load in flight. -/
theorem EpInv.idle_of_parked (E : EpInv C s) {t : Nat} (hp : s.parked t) (h : Bool) :
    s.pc t h = .idle := by
  by_cases hh : s.pc t h = .idle
  · exact hh
  · exact absurd hp (E.pend t h hh).2.1

namespace RInv

theorem cAck (E : EpInv C s) (I : RInv C s) {c : Nat} (hc : c < C.nc) :
    RInv C (ackSt C s c) :=
  I.ackAny hc (E.cs_fin hc) E.m2

theorem ck (E : EpInv C s) (I : RInv C s) {t : Nat} {Dp : Nat → Prop} (ht : t < C.nt)
    (hcn : s.cpu t < C.nc) (hi0 : s.pc t false = .idle) (hi1 : s.pc t true = .idle)
    (hlt : s.seen t < s.ep) : RInv C (ckSt C s t Dp) := by
  have I1 := I.cAck E hcn
  exact I1.ckSlots s (ackSt_slot _ _) (ackSt_seen _ _) (ackSt_deep _ _) (ackSt_ep _ _)
    (ackSt_fwdA _) ht hcn (fun h => by rw [ackSt_pc]; cases h; exact hi0; exact hi1)
    (fun hcp => by rw [ackSt_cp] at hcp; have := (E.flipped hcp t ht).1; omega)
    (fun h2 => by rw [ackSt_rstage] at h2; rw [ackSt_ep]; exact E.m2 h2)

theorem res (E : EpInv C s) (I : RInv C s) {t c : Nat} {Dp : Nat → Prop} (ht : t < C.nt)
    (hp : s.parked t) (hc : c < C.nc) :
    RInv C (let s1 := { s with parked := upd s.parked t False, cpu := upd s.cpu t c }
            if s.seen t < s.ep then ckSt C s1 t Dp else ackSt C s1 c) := by
  have I1 : RInv C { s with parked := upd s.parked t False, cpu := upd s.cpu t c } := by
    rcopy I
  dsimp only
  split
  · rename_i hlt
    have hcn : (upd s.cpu t c) t < C.nc := by simp [upd, hc]
    have I2 := I1.ackAny (c := (upd s.cpu t c) t) hcn (E.cs_fin hcn) E.m2
    exact I2.ckSlots _ (ackSt_slot _ _) (ackSt_seen _ _) (ackSt_deep _ _) (ackSt_ep _ _)
      (ackSt_fwdA _) ht hcn (fun h => by rw [ackSt_pc]; exact E.idle_of_parked hp h)
      (fun hcp => by rw [ackSt_cp] at hcp; have := (E.flipped hcp t ht).1; omega)
      (fun h2 => by rw [ackSt_rstage] at h2; rw [ackSt_ep]; exact E.m2 h2)
  · exact I1.ackAny hc (E.cs_fin hc) E.m2

theorem rb (E : EpInv C s) (I : RInv C s) {t k i j : Nat} (hc : s.ctxOK C t false) :
    RInv C (let c := s.cpu t
            let s1 := healToBuf C s (fun r => r = s.slot t i ∨ r = s.cl c k) c
            { s1 with
              cl := upd s.cl c (upd (s.cl c) k (s.healR (s.slot t i)))
              slot := upd s.slot t (upd (s.slot t) j (s.healR (s.cl c k))) }) := by
  have hcn : s.cpu t < C.nc := hc.1.2.2.1
  have ht : t < C.nt := hc.1.1
  exact RInv.heal (R := fun r => r = s.slot t i ∨ r = s.cl (s.cpu t) k) I
    (fun r hr => by
      rcases hr with rfl | rfl
      · exact .inl ⟨t, i, ht, rfl⟩
      · exact .inr (.inl ⟨_, k, hcn, rfl⟩))
    (fun hcp hm a e o hr => by
      have h0 := I.fin hcp
      refine I.rch_marked hm h0.1 h0.2 (E.flipped hcp) (fun c' hc' => E.cs_fin hc' hcp) _ ?_
      rcases hr with hr | hr
      · exact Rch.ofRoot (.inl ⟨t, i, ht, hr.symm⟩) rfl
      · exact Rch.ofRoot (.inr (.inl ⟨_, k, hcn, hr.symm⟩)) rfl)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (htb_ps (s := s) (fun r => r = s.slot t i ∨ r = s.cl (s.cpu t) k) (s.cpu t))
    (htb_pin (C := C) (s := s) (fun r => r = s.slot t i ∨ r = s.cl (s.cpu t) k) (s.cpu t))
    (htb_ent (s := s) (fun r => r = s.slot t i ∨ r = s.cl (s.cpu t) k) (s.cpu t) hcn)
    (fun u k' => by
      show upd s.slot t (upd (s.slot t) j (s.healR (s.cl (s.cpu t) k))) u k' = s.slot u k' ∨
        ∃ r, (r = s.slot t i ∨ r = s.cl (s.cpu t) k) ∧
          upd s.slot t (upd (s.slot t) j (s.healR (s.cl (s.cpu t) k))) u k' = s.healR r
      rw [upd2_eq]; split
      · exact .inr ⟨_, .inr rfl, rfl⟩
      · exact .inl rfl)
    (fun c' k' => by
      show upd s.cl (s.cpu t) (upd (s.cl (s.cpu t)) k (s.healR (s.slot t i))) c' k' = s.cl c' k' ∨
        ∃ r, (r = s.slot t i ∨ r = s.cl (s.cpu t) k) ∧
          upd s.cl (s.cpu t) (upd (s.cl (s.cpu t)) k (s.healR (s.slot t i))) c' k' = s.healR r
      rw [upd2_eq]; split
      · exact .inr ⟨_, .inl rfl, rfl⟩
      · exact .inl rfl)
    (fun u hne => absurd rfl hne)
    (fun u k' hd => by
      show EpGe (s.seen u) (upd s.slot t (upd (s.slot t) j (s.healR (s.cl (s.cpu t) k))) u k')
      rw [upd2_eq]; split
      · exact EpGe_healR (E.seen_le u) _
      · exact I.fslot u k' hd)
    (fun c' k' => by
      show EpGe (s.cseen c') (upd s.cl (s.cpu t) (upd (s.cl (s.cpu t)) k
        (s.healR (s.slot t i))) c' k')
      rw [upd2_eq]; split
      · exact EpGe_healR (E.cseen_le c') _
      · exact I.fcl c' k')
    (htb_r1 (fun r => r = s.slot t i ∨ r = s.cl (s.cpu t) k) _ hcn I)
    (htb_rm (fun r => r = s.slot t i ∨ r = s.cl (s.cpu t) k) (s.cpu t) I)
    (htb_r2 (fun r => r = s.slot t i ∨ r = s.cl (s.cpu t) k) _ hcn I E.m2)

theorem frT (E : EpInv C s) (I : RInv C s) {t i : Nat} (hc : s.ctxOK C t false)
    (hd : s.deep t i) :
    RInv C (let s1 := healToBuf C s (fun r => r = s.slot t i) (s.cpu t)
            { s1 with
              slot := upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i)))
              deep := upd s.deep t (upd (s.deep t) i False) }) := by
  have hcn : s.cpu t < C.nc := hc.1.2.2.1
  have ht : t < C.nt := hc.1.1
  exact RInv.heal (R := fun r => r = s.slot t i) I
    (fun r hr => .inl ⟨t, i, ht, hr.symm⟩)
    (fun hcp => absurd hd ((E.flipped hcp t ht).2 i))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (htb_ps (s := s) (fun r => r = s.slot t i) (s.cpu t))
    (htb_pin (C := C) (s := s) (fun r => r = s.slot t i) (s.cpu t))
    (htb_ent (s := s) (fun r => r = s.slot t i) (s.cpu t) hcn)
    (fun u k => by
      show upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i))) u k = s.slot u k ∨
        ∃ r, r = s.slot t i ∧ upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i))) u k = s.healR r
      rw [upd2_eq]; split
      · exact .inr ⟨_, rfl, rfl⟩
      · exact .inl rfl)
    (fun c k => .inl rfl)
    (fun u hne => absurd rfl hne)
    (fun u k hd' => by
      have hd' : ¬ upd s.deep t (upd (s.deep t) i False) u k := hd'
      show EpGe (s.seen u) (upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i))) u k)
      rw [upd2_eq] at hd' ⊢; split
      · exact EpGe_healR (E.seen_le u) _
      · rename_i hh; rw [ite_eq_right hh] at hd'; exact I.fslot u k hd')
    (fun c k => I.fcl c k)
    (htb_r1 (fun r => r = s.slot t i) _ hcn I)
    (htb_rm (fun r => r = s.slot t i) (s.cpu t) I)
    (htb_r2 (fun r => r = s.slot t i) _ hcn I E.m2)

theorem frC (E : EpInv C s) (I : RInv C s) {t i : Nat} (ht : t < C.nt) (hd : s.deep t i) :
    RInv C (let s1 := healToQ C s (fun r => r = s.slot t i)
            { s1 with
              slot := upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i)))
              deep := upd s.deep t (upd (s.deep t) i False) }) := by
  exact RInv.heal (R := fun r => r = s.slot t i) I
    (fun r hr => .inl ⟨t, i, ht, hr.symm⟩)
    (fun hcp => absurd hd ((E.flipped hcp t ht).2 i))
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (htq_ps (s := s) (fun r => r = s.slot t i))
    (htq_pin (C := C) (s := s) (fun r => r = s.slot t i))
    (htq_ent (s := s) (fun r => r = s.slot t i))
    (fun u k => by
      show upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i))) u k = s.slot u k ∨
        ∃ r, r = s.slot t i ∧ upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i))) u k = s.healR r
      rw [upd2_eq]; split
      · exact .inr ⟨_, rfl, rfl⟩
      · exact .inl rfl)
    (fun c k => .inl rfl)
    (fun u hne => absurd rfl hne)
    (fun u k hd' => by
      have hd' : ¬ upd s.deep t (upd (s.deep t) i False) u k := hd'
      show EpGe (s.seen u) (upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i))) u k)
      rw [upd2_eq] at hd' ⊢; split
      · exact EpGe_healR (E.seen_le u) _
      · rename_i hh; rw [ite_eq_right hh] at hd'; exact I.fslot u k hd')
    (fun c k => I.fcl c k)
    I.r1
    (htq_rm (fun r => r = s.slot t i) I)
    (htq_r2 (fun r => r = s.slot t i) I E.m2)

theorem scP (E : EpInv C s) (I : RInv C s) {t : Nat} (ht : t < C.nt) (hp : s.parked t)
    (hlt : s.seen t < s.ep) :
    RInv C (let s1 := healToQ C s (fun r => ∃ i, s.slot t i = r)
            { s1 with
              slot := upd s.slot t (fun i => s.healR (s.slot t i))
              seen := upd s.seen t s.ep }) := by
  exact RInv.heal (R := fun r => ∃ i, s.slot t i = r) I
    (fun r ⟨i, hi⟩ => .inl ⟨t, i, ht, hi⟩)
    (fun hcp => by have := (E.flipped hcp t ht).1; omega)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
    (htq_ps (s := s) (fun r => ∃ i, s.slot t i = r))
    (htq_pin (C := C) (s := s) (fun r => ∃ i, s.slot t i = r))
    (htq_ent (s := s) (fun r => ∃ i, s.slot t i = r))
    (fun u k => by
      show upd s.slot t (fun i => s.healR (s.slot t i)) u k = _ ∨ _
      by_cases hu : u = t
      · subst hu; simp only [upd_same]; exact .inr ⟨_, ⟨k, rfl⟩, rfl⟩
      · left; simp [upd, hu])
    (fun c k => .inl rfl)
    (fun u hne h => by
      by_cases hu : u = t
      · subst hu; exact E.idle_of_parked hp h
      · exact absurd (by show upd s.seen t s.ep u = s.seen u; simp [upd, hu]) hne)
    (fun u k hd => by
      show EpGe (upd s.seen t s.ep u) (upd s.slot t (fun i => s.healR (s.slot t i)) u k)
      by_cases hu : u = t
      · subst hu; simp only [upd_same]; exact EpGe_healR (Nat.le_refl _) _
      · simp only [upd, hu, ite_false]; exact I.fslot u k hd)
    (fun c k => I.fcl c k)
    I.r1
    (htq_rm (fun r => ∃ i, s.slot t i = r) I)
    (htq_r2 (fun r => ∃ i, s.slot t i = r) I E.m2)

end RInv

end Binman
