import Binman.Theorems

/-! # Ragged counter reads in the final round

The step `rE5` reads every push counter in one atomic step. An implementation reads them one
at a time, at different moments, while the mutators keep running. This file proves that the
ragged reading is enough: if, after the wave, each CPU's counter is found unchanged at some
moment of its own, and the collector's own counter is unchanged at the end, then at the end
everything reachable is marked, no context is between a load and its push, and every grey
entry is marked (the conclusion of T4).

The argument: the counters only grow and the round's start values stay fixed, so every
counter was unchanged at the moment `s0` before the first read; T4 applies at `s0`; and
the clean state (grey entries marked, no load between its read and its push) is stable at
stage 2. -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design}

/-- A run segment along which the final round stays at stage 2. -/
inductive Seg2 (C : Cfg) (D : Design) : St → St → Prop
  | refl (s : St) : Seg2 C D s s
  | step {s s1 s2 : St} {l : Lbl} : Seg2 C D s s1 → Step C D s1 l s2 → s2.rstage = 2 →
      Seg2 C D s s2

/-! ## Counters only grow -/

theorem le_upd_succ (f : Nat → Nat) (c d : Nat) : f d ≤ upd f c (f c + 1) d := by
  unfold upd; split
  · subst d; omega
  · omega

theorem hb_cnt (s : St) {R : Ref → Prop} (c d : Nat) : s.cnt d ≤ (healToBuf C s R c).cnt d := by
  simp only [healToBuf]; split
  · exact le_upd_succ _ _ _
  · exact Nat.le_refl _

theorem ack_cnt (s : St) (c d : Nat) : s.cnt d ≤ (ackSt C s c).cnt d := by
  unfold ackSt; split
  · dsimp only; exact hb_cnt (C := C) s c d
  · exact Nat.le_refl _

theorem ck_cnt (s : St) (t : Nat) (Dp : Nat → Prop) (d : Nat) :
    s.cnt d ≤ (ckSt C s t Dp).cnt d := by
  unfold ckSt; dsimp only
  exact Nat.le_trans (ack_cnt (C := C) s (s.cpu t) d) (hb_cnt (C := C) _ _ d)

theorem hb_ccnt (s : St) (R : Ref → Prop) (c : Nat) : (healToBuf C s R c).ccnt = s.ccnt := rfl

theorem hq_ccnt (s : St) {R : Ref → Prop} : s.ccnt ≤ (healToQ C s R).ccnt := by
  simp only [healToQ]; split <;> omega

theorem ck_ccnt (s : St) (t : Nat) (Dp : Nat → Prop) : (ckSt C s t Dp).ccnt = s.ccnt := by
  simp

/-- What a step at stage 2 that stays at stage 2 does to the round's bookkeeping. -/
def RoundMono (s s' : St) : Prop :=
  (∀ c, s.cnt c ≤ s'.cnt c) ∧ s.ccnt ≤ s'.ccnt ∧ s'.r0 = s.r0 ∧ s'.rc0 = s.rc0 ∧
    (∀ t, s.rack t → s'.rack t)

theorem RoundMono.refl (s : St) : RoundMono s s :=
  ⟨fun _ => Nat.le_refl _, Nat.le_refl _, rfl, rfl, fun _ h => h⟩

theorem RoundMono.trans {s1 s2 s3 : St} (h1 : RoundMono s1 s2) (h2 : RoundMono s2 s3) :
    RoundMono s1 s3 :=
  ⟨fun c => Nat.le_trans (h1.1 c) (h2.1 c), Nat.le_trans h1.2.1 h2.2.1,
    h2.2.2.1.trans h1.2.2.1, h2.2.2.2.1.trans h1.2.2.2.1, fun t h => h2.2.2.2.2 t (h1.2.2.2.2 t h)⟩

theorem al_mono {s : St} (t j b : Nat) : RoundMono s (alSt C D s t j b) := by
  refine ⟨fun d => ?_, Nat.le_refl _, rfl, rfl, fun _ h => h⟩
  simp only [alSt]; split
  · exact le_upd_succ _ _ _
  · exact Nat.le_refl _

theorem step_mono {s s' : St} {l : Lbl} (h2 : s.rstage = 2) (hst : Step C D s l s')
    (h2' : s'.rstage = 2) : RoundMono s s' := by
  cases hst with
  | ld t h i f j a e o =>
    unfold ldSt; dsimp only; split <;> exact RoundMono.refl _
  | sl t h a f j sr x e o =>
    refine ⟨fun d => ?_, Nat.le_refl _, rfl, rfl, fun _ h => h⟩
    simp only [slSt]; split
    · exact le_upd_succ _ _ _
    · exact Nat.le_refl _
  | hl => exact RoundMono.refl _
  | st => exact RoundMono.refl _
  | mv => exact RoundMono.refl _
  | nul => exact RoundMono.refl _
  | al t j b => exact al_mono (C := C) (D := D) t j b
  | rc => exact RoundMono.refl _
  | rb t k i j => exact ⟨fun d => by dsimp only; exact hb_cnt (C := C) _ _ d, Nat.le_refl _, rfl, rfl, fun _ h => h⟩
  | frT t i => exact ⟨fun d => by dsimp only; exact hb_cnt (C := C) _ _ d, Nat.le_refl _, rfl, rfl, fun _ h => h⟩
  | frC t i => exact ⟨fun _ => Nat.le_refl _, by dsimp only; exact hq_ccnt (C := C) _, rfl, rfl, fun _ h => h⟩
  | ck t Dp =>
    exact ⟨fun d => ck_cnt (C := C) _ _ _ d, by simp, by simp, by simp,
      fun _ h => by simpa using h⟩
  | cAck c =>
    exact ⟨fun d => ack_cnt (C := C) _ _ d, by simp, by simp, by simp, fun _ h => by simpa using h⟩
  | pk => exact RoundMono.refl _
  | res t c Dp =>
    dsimp only; split
    · exact ⟨fun d => ck_cnt (C := C) { s with parked := upd s.parked t False, cpu := upd s.cpu t c } t Dp d, by simp, by simp, by simp,
        fun _ h => by simpa using h⟩
    · exact ⟨fun d => ack_cnt (C := C) { s with parked := upd s.parked t False, cpu := upd s.cpu t c } c d, by simp, by simp,
        by simp, fun _ h => by simpa using h⟩
  | mg => exact RoundMono.refl _
  | sp t u c j => exact al_mono (C := C) (D := D) t j (C.tid u)
  | ex => exact RoundMono.refl _
  | pkP => exact RoundMono.refl _
  | wk t => exact ⟨fun _ => Nat.le_refl _, by dsimp only [wkSt]; exact hq_ccnt (C := C) _, rfl, rfl,
      fun _ h => h⟩
  | scP t => exact ⟨fun _ => Nat.le_refl _, by dsimp only; exact hq_ccnt (C := C) _, rfl, rfl, fun _ h => h⟩
  | h1 => exact absurd h2' (by simp)
  | h1c => exact RoundMono.refl _
  | fl => exact RoundMono.refl _
  | tr x =>
    refine ⟨fun _ => ?_, ?_, ?_, ?_, fun _ h => ?_⟩ <;> simp only [trSt] <;> split <;>
      first | exact Nat.le_refl _ | rfl | exact h | (dsimp only; split <;> omega)
  | rS _ h0 => omega
  | rX => exact absurd h2' (by simp)
  | rB5 => exact RoundMono.refl _
  | rQ5 => exact RoundMono.refl _
  | rA5 t =>
    refine ⟨fun _ => Nat.le_refl _, Nat.le_refl _, rfl, rfl, fun u hu => ?_⟩
    show upd _ t True u; unfold upd; split
    · trivial
    · exact hu
  | rE5 => exact absurd h2' (by simp)
  | rA0 t =>
    refine ⟨fun _ => Nat.le_refl _, Nat.le_refl _, rfl, rfl, fun u hu => ?_⟩
    show upd _ t True u; unfold upd; split
    · trivial
    · exact hu
  | rB0 => exact RoundMono.refl _
  | rQ0 => exact RoundMono.refl _
  | rE0 => exact absurd h2' (by simp)
  | ch => exact RoundMono.refl _
  | h3 => exact RoundMono.refl _
  | h3c => exact RoundMono.refl _
  | cpy => exact RoundMono.refl _
  | ins => split <;> exact RoundMono.refl _
  | rd => exact RoundMono.refl _
  | trM => split <;> exact RoundMono.refl _
  | trR => exact RoundMono.refl _
  | trC =>
    unfold scC; split
    · exact ⟨fun _ => Nat.le_refl _, Nat.le_succ _, rfl, rfl, fun _ h => h⟩
    · exact RoundMono.refl _
  | trE => exact RoundMono.refl _

theorem Seg2.rstage {s0 s1 : St} (h : Seg2 C D s0 s1) (h2 : s0.rstage = 2) : s1.rstage = 2 := by
  cases h with
  | refl => exact h2
  | step _ _ h => exact h

theorem Seg2.mono {s0 s1 : St} (h : Seg2 C D s0 s1) (h2 : s0.rstage = 2) : RoundMono s0 s1 := by
  induction h with
  | refl => exact RoundMono.refl _
  | step hs hst h2' ih => exact ih.trans (step_mono (hs.rstage h2) hst h2')

theorem Seg2.reach {s0 s1 : St} (h : Seg2 C D s0 s1) (hR : Reach C D s0) : Reach C D s1 := by
  induction h with
  | refl => exact hR
  | step _ hst _ ih => exact .step ih hst

/-! ## The clean state is stable at stage 2 -/

theorem good_of {m : Nat} {r : Ref} (h1 : EpLe m r) (h2 : EpGe m r) : r.good m = true := by
  cases r with
  | null => rfl
  | ptr a e o =>
    simp only [EpLe, EpGe] at h1 h2
    have : e = m := by omega
    subst this; simp [Ref.good]

theorem clean_of {s s' : St} (hq : ∀ x, Entry C s' x → Entry C s x)
    (hm : ∀ x, s.mark x → s'.mark x) (hp : s'.pc = s.pc) (hent : entMarked C s) (hns : noSlow s) :
    entMarked C s' ∧ noSlow s' :=
  ⟨fun x h => hm x (hent x (hq x h)), fun t h a f j sr v => by rw [hp]; exact hns t h a f j sr v⟩

theorem ack_id {s : St} {c : Nat} (h : s.cseen c = s.ep) : ackSt C s c = s := by
  unfold ackSt; rw [ite_eq_right (by omega)]

theorem ack_clean {s : St} {c : Nat} (h : s.cseen c = s.ep) (hent : entMarked C s)
    (hns : noSlow s) : entMarked C (ackSt C s c) ∧ noSlow (ackSt C s c) := by
  rw [ack_id h]; exact ⟨hent, hns⟩

/-- One step at stage 2 that stays at stage 2 keeps the grey entries marked and starts no
slow path, once that holds: every reachable object is then marked and holds only current
references, so every load passes the fast path, and every push is of a marked object. -/
theorem al_clean {s : St} {t j b : Nat} (htr : s.cp = .trace) (hent : entMarked C s)
    (hns : noSlow s) : entMarked C (alSt C D s t j b) ∧ noSlow (alSt C D s t j b) := by
  have hg : ¬ (isMark s.ep ∧ D.f4 = true ∧ s.cp = .h1wait) := fun h => by
    rw [htr] at h; exact absurd h.2.2 (by simp)
  refine clean_of (s := s) (fun x hx => ?_) (fun x hx => ?_) rfl hent hns
  · simp only [Entry, alSt, hg, ite_false] at hx ⊢; exact hx
  · simp only [alSt]; split
    · unfold upd; split
      · trivial
      · exact hx
    · exact hx

theorem clean_step_inv (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (I0 : Inv C s) (S : ScanInv C s) (h2 : s.rstage = 2) (hent : entMarked C s) (hns : noSlow s)
    (hst : Step C D s l s') (h2' : s'.rstage = 2) : entMarked C s' ∧ noSlow s' := by
  obtain ⟨E, I⟩ := I0
  have htr : s.cp = .trace := E.stage (by omega)
  have hm : isMark s.ep := E.parity.1 (.inr (.inl htr))
  have hth := E.st2 h2
  have hcs : ∀ c, c < C.nc → s.cseen c = s.ep := (E.hs (.inl htr)).2
  have hrch := I.rch_marked hm hent hns hth hcs
  cases hst with
  | ld t h i f j a e o hc hi _ hs =>
    unfold ldSt; dsimp only; split
    · exact clean_of (s := s) (fun x h => h) (fun x h => h) rfl hent hns
    · rename_i hng
      exfalso; apply hng
      have ht := hc.1.1
      have hse := (hth t ht).1
      have h1 := I.le.2.1 t i; have h2 := I.ok.2.1 t i; have h3 := I.fslot t i hi
      rw [hs] at h1 h2 h3; rw [hse] at h3
      have he : e = s.ep := by simp only [EpLe, EpGe] at h1 h3; omega
      have hc' := tgt_cur h2 rfl he
      have hra : Rch C s a := by
        have := Rch.ofRoot (C := C) (.inl ⟨t, i, ht, rfl⟩) hs
        rwa [hc'.2.1] at this
      have hb := I.black hm a hra (hrch a hra) f
      rw [hse]; exact good_of (I.le.1 a f) hb
  | sl t h a f j sr x e o hp => exact absurd hp (hns t h a f j sr _)
  | hl t h a f j sr v w hp =>
    refine ⟨fun x hx => hent x hx, ?_⟩
    intro u k a' f' j' sr' v' hu
    by_cases hut : u = t
    · subst hut
      by_cases hk : k = h
      · subst hk; simp [hlSt] at hu
      · simp [hlSt, upd, hk] at hu; exact hns _ _ _ _ _ _ _ hu
    · simp [hlSt, upd, hut] at hu; exact hns _ _ _ _ _ _ _ hu
  | st => exact clean_of (s := s) (fun _ h => h) (fun _ h => h) rfl hent hns
  | mv => exact clean_of (s := s) (fun _ h => h) (fun _ h => h) rfl hent hns
  | nul => exact clean_of (s := s) (fun _ h => h) (fun _ h => h) rfl hent hns
  | al t j b _ _ _ _ => exact al_clean htr hent hns
  | rc => exact clean_of (s := s) (fun _ h => h) (fun _ h => h) rfl hent hns
  | rb t k i j hc _ _ =>
    refine ⟨fun x hx => ?_, fun u k' a f j' sr v hu => hns u k' a f j' sr v hu⟩
    show s.mark x
    rcases hx with hq | ⟨c', hc', hb⟩
    · exact hent x (.inl hq)
    · dsimp only [healToBuf] at hb
      rw [if_pos hm] at hb
      unfold upd at hb; split at hb
      · rename_i hcc; subst hcc
        rcases hb with hb | ⟨_, a, e, o, ⟨hR', _⟩, hx⟩
        · exact hent x (.inr ⟨_, hc', hb⟩)
        · subst hx
          rcases hR' with h | h
          · exact hrch _ (Rch.ofRoot (.inl ⟨t, i, hc.1.1, rfl⟩) h.symm)
          · exact hrch _ (Rch.ofRoot (.inr (.inl ⟨s.cpu t, k, hc.1.2.2.1, rfl⟩)) h.symm)
      · exact hent x (.inr ⟨c', hc', hb⟩)
  | frT t i hc hd => exact absurd hd ((hth t hc.1.1).2 i)
  | frC t i ht hd => exact absurd hd ((hth t ht).2 i)
  | ck t Dp ht _ _ _ _ hlt _ _ => have := (hth t ht).1; omega
  | cAck c hc _ => exact ack_clean (hcs c hc) hent hns
  | pk => exact clean_of (s := s) (fun _ h => h) (fun _ h => h) rfl hent hns
  | res t c Dp ht _ _ _ hc _ _ =>
    have hse := (hth t ht).1
    dsimp only; rw [ite_eq_right (by omega)]
    exact ack_clean (hcs c hc) hent hns
  | mg => exact clean_of (s := s) (fun _ h => h) (fun _ h => h) rfl hent hns
  | sp t u c j =>
    have h := al_clean (D := D) (t := t) (j := j) (b := C.tid u) htr hent hns
    exact clean_of (s := alSt C D s t j (C.tid u)) (fun _ h => h) (fun _ h => h) rfl h.1 h.2
  | ex => exact clean_of (s := s) (fun _ h => h) (fun _ h => h) rfl hent hns
  | pkP => exact clean_of (s := s) (fun _ h => h) (fun _ h => h) rfl hent hns
  | wk t w k e o _ _ _ hw hdk hk =>
    have hRa := (slot_cur E I hw hdk hk).2.2.1
    refine ⟨fun x hx => ?_, fun u k' a f j' sr v hu => hns u k' a f j' sr v hu⟩
    show s.mark x
    rcases hx with (hq | ⟨_, a, e', o', ⟨⟨i, hi⟩, _⟩, rfl⟩) | ⟨c', hc', hb⟩
    · exact hent x (.inl hq)
    · exact hrch _ (RchG.fld _ i a e' o' hRa hi)
    · exact hent x (.inr ⟨c', hc', hb⟩)
  | scP t ht _ hlt _ => have := (hth t ht).1; omega
  | h1 hcp => rw [htr] at hcp; cases hcp
  | h1c hcp => rw [htr] at hcp; cases hcp
  | fl c hc =>
    refine clean_of (s := s) (fun x hx => ?_) (fun x h => h) rfl hent hns
    unfold Entry at hx ⊢
    rcases hx with hq | ⟨c', hc', hb⟩
    · rcases hq with hq | hb
      · exact .inl hq
      · exact .inr ⟨c, hc, hb⟩
    · simp only [upd] at hb; split at hb
      · exact hb.elim
      · exact .inr ⟨c', hc', hb⟩
  | tr x hcp hq =>
    have hmx := hent x (.inl hq)
    unfold trSt; rw [ite_eq_left hmx]
    refine clean_of (s := s) (fun y hy => ?_) (fun y h => h) rfl hent hns
    unfold Entry at hy ⊢
    rcases hy with hy | hb
    · simp only [upd] at hy; split at hy
      · exact hy.elim
      · exact .inl hy
    · exact .inr hb
  | rS _ h0 => omega
  | rX => simp at h2'
  | rB5 => exact clean_of (s := s) (fun _ h => h) (fun _ h => h) rfl hent hns
  | rQ5 => exact clean_of (s := s) (fun _ h => h) (fun _ h => h) rfl hent hns
  | rA5 => exact clean_of (s := s) (fun _ h => h) (fun _ h => h) rfl hent hns
  | rE5 => simp at h2'
  | rA0 t hf => exact absurd (hf5.symm.trans hf) (by decide)
  | rB0 c hf => exact absurd (hf5.symm.trans hf) (by decide)
  | rQ0 hf => exact absurd (hf5.symm.trans hf) (by decide)
  | rE0 hf => exact absurd (hf5.symm.trans hf) (by decide)
  | ch E hcp _ _ => rw [htr] at hcp; cases hcp
  | h3 hcp => rw [htr] at hcp; cases hcp
  | h3c hcp => rw [htr] at hcp; cases hcp
  | cpy x b hcp => rw [htr] at hcp; cases hcp
  | ins x b hc => have := (I.cop x b hc).1; rw [htr] at this; cases this
  | rd hcp => rw [htr] at hcp; cases hcp
  | trM x _ _ hq _ =>
    have hmx := hent x (.inl hq)
    rw [ite_eq_left hmx]
    refine clean_of (s := s) (fun y hy => ?_) (fun y h => h) rfl hent hns
    unfold Entry at hy ⊢
    rcases hy with hy | hb
    · simp only [upd] at hy; split at hy
      · exact hy.elim
      · exact .inl hy
    · exact .inr hb
  | trR x f _ hsc =>
    have h := S.scan x hsc
    exact absurd (hent x (.inl h.2.1)) h.2.2.1
  | trC x f v _ hsc =>
    have h := S.scan x hsc
    exact absurd (hent x (.inl h.2.1)) h.2.2.1
  | trE x _ hsc _ =>
    have h := S.scan x hsc
    exact absurd (hent x (.inl h.2.1)) h.2.2.1

theorem clean_step (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s s' : St} {l : Lbl}
    (hR : Reach C D s) (h2 : s.rstage = 2) (hent : entMarked C s) (hns : noSlow s)
    (hst : Step C D s l s') (h2' : s'.rstage = 2) : entMarked C s' ∧ noSlow s' :=
  clean_step_inv hf5 (Inv.ofReach hf4 hf5 hR) (ScanInv.ofReach hf4 hf5 hR) h2 hent hns hst h2'

theorem Seg2.clean (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s0 s1 : St} (h : Seg2 C D s0 s1)
    (hR : Reach C D s0) (h2 : s0.rstage = 2) (hc : entMarked C s0 ∧ noSlow s0) :
    entMarked C s1 ∧ noSlow s1 := by
  induction h with
  | refl => exact hc
  | step hs hst h2' ih => exact clean_step hf4 hf5 (hs.reach hR) (hs.rstage h2) ih.1 ih.2 hst h2'

/-! ## The theorem -/

/-- **Ragged counter reads.** Let `s0` be a state of the final round at stage 2 after the wave
(every thread has acknowledged). Suppose each CPU `c`'s counter is read, at a state `u c` of
its own reached from `s0` with the round still at stage 2, and found equal to its value at the
round's start; and that the collector's own counter is unchanged at `s1`, reached from `s0`
likewise. Then at `s1` everything reachable is marked, no context is between a load and its
push, and every grey entry is marked. No order among the reads, and no order between them and
`s1`, is assumed. -/
theorem ragged (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s0 s1 : St} (hR : Reach C D s0)
    (h2 : s0.rstage = 2) (hra : ∀ t, t < C.nt → s0.rack t) (hs : Seg2 C D s0 s1)
    (u : Nat → St) (hu : ∀ c, c < C.nc → Seg2 C D s0 (u c))
    (hcnt : ∀ c, c < C.nc → (u c).cnt c = (u c).r0 c) (hcc : s1.ccnt = s1.rc0) :
    (∀ x, Rch C s1 x → s1.mark x) ∧ noSlow s1 ∧ entMarked C s1 := by
  obtain ⟨_, I0⟩ := Inv.ofReach hf4 hf5 hR
  have hrm := I0.rmono (by omega)
  have hc0 : ∀ c, c < C.nc → s0.cnt c = s0.r0 c := by
    intro c hc
    have m := (hu c hc).mono h2
    have h1 := m.1 c
    rw [hcnt c hc, m.2.2.1] at h1
    have h3 := hrm.1 c
    omega
  have hcc0 : s0.ccnt = s0.rc0 := by
    have m := hs.mono h2
    have h1 := m.2.1
    rw [hcc, m.2.2.2.1] at h1
    have h3 := hrm.2
    omega
  obtain ⟨_, hns0, hent0⟩ := T4 hf4 hf5 hR h2 hra hc0 hcc0
  have hcl := Seg2.clean hf4 hf5 hs hR h2 ⟨hent0, hns0⟩
  have hR1 := hs.reach hR
  have h21 := hs.rstage h2
  obtain ⟨E, I⟩ := Inv.ofReach hf4 hf5 hR1
  have htr : s1.cp = .trace := E.stage (by omega)
  exact ⟨I.rch_marked (E.parity.1 (.inr (.inl htr))) hcl.1 hcl.2 (E.st2 h21) (E.hs (.inl htr)).2,
    hcl.2, hcl.1⟩

end Binman
