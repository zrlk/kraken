import Binman.Model

/-!
# Where pins come from

A pin is a step that takes the header of an object from `untouched` to `pinned`. In the base
model (variant (a)) exactly nine steps can do that: the slow path of a load (`sl`, by a thread
or by a handler) and the eight root heals: a thread's checkpoint (`ck`), a CPU's
acknowledgement (`cAck`), a resume (`res`), a rebind (`rb`), a return across the frontier by the
thread (`frT`) or the collector (`frC`), the collector's scan of a parked thread (`scP`), and a
wake-up (`wk`). `PinBy` lists them with the shape of their effect; `pin_src` proves that every
pin is one of them, in a relocation epoch, of an object of the evacuation set, and that the step
reads or compare-and-swaps that object's header (its label names it).
-/

namespace Binman

open Classical

variable (C : Cfg) (D : Design)

/-- The steps that can pin, with the shape of their effect and the guard facts that identify
them. -/
inductive PinBy : St → Lbl → St → Prop
  | sl (s : St) (t : Nat) (h : Bool) (a f j : Nat) (sr : Ref) (x e o : Nat) :
      s.pc t h = .slow a f j sr (.ptr x e o) →
      PinBy s { hd := fun y => y = x } (slSt C s t h a f j sr x e o)
  | ck (s : St) (t : Nat) (Dp : Nat → Prop) :
      t < C.nt → ¬ s.parked t → s.seen t < s.ep →
      PinBy s { hd := addrs (fun r => (∃ i, ¬ Dp i ∧ s.slot t i = r) ∨
        (s.cseen (s.cpu t) < s.ep ∧ ∃ k, s.cl (s.cpu t) k = r)) } (ckSt C s t Dp)
  | cAck (s : St) (c : Nat) :
      c < C.nc →
      PinBy s { hd := addrs (fun r => s.cseen c < s.ep ∧ ∃ k, s.cl c k = r) } (ackSt C s c)
  | res (s : St) (t c : Nat) (Dp : Nat → Prop) :
      t < C.nt → s.parked t →
      PinBy s { hd := addrs (fun r => (s.seen t < s.ep ∧ ∃ i, ¬ Dp i ∧ s.slot t i = r) ∨
        (s.cseen c < s.ep ∧ ∃ k, s.cl c k = r)) }
        (let s1 := { s with parked := upd s.parked t False, cpu := upd s.cpu t c }
         if s.seen t < s.ep then ckSt C s1 t Dp else ackSt C s1 c)
  | rb (s : St) (t k i j : Nat) :
      s.ctxOK C t false →
      PinBy s { hd := addrs (fun r => r = s.slot t i ∨ r = s.cl (s.cpu t) k) }
        (let c := s.cpu t
         let s1 := healToBuf C s (fun r => r = s.slot t i ∨ r = s.cl c k) c
         { s1 with
           cl := upd s.cl c (upd (s.cl c) k (s.healR (s.slot t i)))
           slot := upd s.slot t (upd (s.slot t) j (s.healR (s.cl c k))) })
  | frT (s : St) (t i : Nat) :
      s.ctxOK C t false → s.deep t i →
      PinBy s { hd := addrs (fun r => r = s.slot t i) }
        (let s1 := healToBuf C s (fun r => r = s.slot t i) (s.cpu t)
         { s1 with
           slot := upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i)))
           deep := upd s.deep t (upd (s.deep t) i False) })
  | frC (s : St) (t i : Nat) :
      t < C.nt → s.deep t i →
      PinBy s { hd := addrs (fun r => r = s.slot t i) }
        (let s1 := healToQ C s (fun r => r = s.slot t i)
         { s1 with
           slot := upd s.slot t (upd (s.slot t) i (s.healR (s.slot t i)))
           deep := upd s.deep t (upd (s.deep t) i False) })
  | scP (s : St) (t : Nat) :
      t < C.nt → s.parked t → s.seen t < s.ep →
      PinBy s { hd := addrs (fun r => ∃ i, s.slot t i = r) }
        (let s1 := healToQ C s (fun r => ∃ i, s.slot t i = r)
         { s1 with
           slot := upd s.slot t (fun i => s.healR (s.slot t i))
           seen := upd s.seen t s.ep })
  | wk (s : St) (t w k e o : Nat) :
      t < C.nt → s.parked t → s.sv t → s.runs C w →
      PinBy s { mu := fun y => y = C.tid t,
                  hd := addrs (fun r => ∃ i, s.fld (C.tid t) i = r) } (wkSt C s t)

variable {C D}

theorem healToBuf_rs {s : St} {R : Ref → Prop} {c a : Nat}
    (hu : s.rs a = .untouched) (hp : (healToBuf C s R c).rs a = .pinned) : pinSet C s R a := by
  simp only [healToBuf] at hp
  by_cases h : pinSet C s R a
  · exact h
  · rw [ite_eq_right h, hu] at hp; cases hp

theorem healToQ_rs {s : St} {R : Ref → Prop} {a : Nat}
    (hu : s.rs a = .untouched) (hp : (healToQ C s R).rs a = .pinned) : pinSet C s R a := by
  simp only [healToQ] at hp
  by_cases h : pinSet C s R a
  · exact h
  · rw [ite_eq_right h, hu] at hp; cases hp

theorem ackSt_rs {s : St} {c a : Nat}
    (hu : s.rs a = .untouched) (hp : (ackSt C s c).rs a = .pinned) :
    s.cseen c < s.ep ∧ pinSet C s (fun r => ∃ k, s.cl c k = r) a := by
  unfold ackSt at hp
  by_cases h : s.cseen c < s.ep
  · rw [ite_eq_left h] at hp; exact ⟨h, healToBuf_rs (c := c) hu hp⟩
  · rw [ite_eq_right h, hu] at hp; cases hp

theorem ckSt_rs {s : St} {t a : Nat} {Dp : Nat → Prop}
    (hu : s.rs a = .untouched) (hp : (ckSt C s t Dp).rs a = .pinned) :
    (s.cseen (s.cpu t) < s.ep ∧ pinSet C s (fun r => ∃ k, s.cl (s.cpu t) k = r) a) ∨
    pinSet C s (fun r => ∃ i, ¬ Dp i ∧ s.slot t i = r) a := by
  simp only [ckSt] at hp
  have hp' : (healToBuf C (ackSt C s (s.cpu t)) (fun r => ∃ i, ¬ Dp i ∧ s.slot t i = r)
      (s.cpu t)).rs a = .pinned := hp
  by_cases ha : (ackSt C s (s.cpu t)).rs a = .untouched
  · have h := healToBuf_rs ha hp'
    refine .inr ⟨?_, ?_, hu, h.2.2.2⟩
    · have := h.1; unfold ackSt at this; split at this <;> exact this
    · have := h.2.1; unfold ackSt at this; split at this <;> exact this
  · by_cases hq : (ackSt C s (s.cpu t)).rs a = .pinned
    · exact .inl (ackSt_rs hu hq)
    · exfalso
      simp only [healToBuf] at hp'
      split at hp'
      · rename_i hps; exact ha hps.2.2.1
      · exact hq hp'

/-- **PinSrc**: every pin is made by one of the nine steps of `PinBy`, in a relocation epoch,
of an object of the evacuation set, and the step's label names the object's header. -/
theorem pin_src {s s' : St} {l : Lbl} (hst : Step C D s l s') {a : Nat}
    (hu : s.rs a = .untouched) (hp : s'.rs a = .pinned) :
    PinBy C s l s' ∧ ¬ isMark s.ep ∧ s.ev (C.reg a) ∧ l.hd a := by
  cases hst with
  | sl t h a' f j sr x e o hpc =>
    refine ⟨.sl s t h a' f j sr x e o hpc, ?_⟩
    simp only [slSt] at hp
    by_cases hx : ¬ isMark s.ep ∧ s.ev (C.reg x) ∧ s.rs x = .untouched
    · rw [ite_eq_left hx] at hp
      by_cases hax : a = x
      · subst hax; exact ⟨hx.1, hx.2.1, rfl⟩
      · rw [upd_ne _ _ hax, hu] at hp; cases hp
    · rw [ite_eq_right hx, hu] at hp; cases hp
  | ck t Dp ht hpk hcn _ _ hlt _ _ =>
    refine ⟨.ck s t Dp ht hpk hlt, ?_⟩
    rcases ckSt_rs hu hp with ⟨hc, h⟩ | h
    · exact ⟨h.1, h.2.1, h.2.2.2.elim fun e he => he.elim fun o ho => ⟨e, o, .inr ⟨hc, ho⟩⟩⟩
    · exact ⟨h.1, h.2.1, h.2.2.2.elim fun e he => he.elim fun o ho => ⟨e, o, .inl ho⟩⟩
  | cAck c hc _ =>
    refine ⟨.cAck s c hc, ?_⟩
    have h := ackSt_rs hu hp
    exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.elim fun e he => he.elim fun o ho => ⟨e, o, h.1, ho⟩⟩
  | res t c Dp ht hpk _ _ _ _ _ =>
    refine ⟨.res s t c Dp ht hpk, ?_⟩
    dsimp only at hp
    split at hp
    · rename_i hlt
      rcases ckSt_rs (s := { s with parked := upd s.parked t False, cpu := upd s.cpu t c })
        hu hp with ⟨hc, h⟩ | h
      · simp only [upd_same] at hc h
        exact ⟨h.1, h.2.1, h.2.2.2.elim fun e he => he.elim fun o ho => ⟨e, o, .inr ⟨hc, ho⟩⟩⟩
      · exact ⟨h.1, h.2.1, h.2.2.2.elim fun e he => he.elim fun o ho => ⟨e, o, .inl ⟨hlt, ho⟩⟩⟩
    · have h := ackSt_rs (s := { s with parked := upd s.parked t False, cpu := upd s.cpu t c })
        hu hp
      exact ⟨h.2.1, h.2.2.1, h.2.2.2.2.elim fun e he => he.elim fun o ho => ⟨e, o, .inr ⟨h.1, ho⟩⟩⟩
  | rb t k i j hc _ _ =>
    refine ⟨.rb s t k i j hc, ?_⟩
    have h := healToBuf_rs (c := s.cpu t) hu hp
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  | frT t i hc hd =>
    refine ⟨.frT s t i hc hd, ?_⟩
    have h := healToBuf_rs (c := s.cpu t) hu hp
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  | frC t i ht hd =>
    refine ⟨.frC s t i ht hd, ?_⟩
    have h := healToQ_rs hu hp
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  | scP t ht hpk hlt _ =>
    refine ⟨.scP s t ht hpk hlt, ?_⟩
    have h := healToQ_rs hu hp
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  | wk t w k e o ht hpk hsv hw _ _ =>
    refine ⟨.wk s t w k e o ht hpk hsv hw, ?_⟩
    have h := healToQ_rs (s := s) hu hp
    exact ⟨h.1, h.2.1, h.2.2.2⟩
  | ch E _ _ _ => simp [chSt] at hp
  | ins x b _ =>
    exfalso
    split at hp
    · by_cases hax : a = x
      · subst hax; simp at hp
      · simp only [upd_ne _ _ hax] at hp; rw [hu] at hp; cases hp
    · rw [hu] at hp; cases hp
  | ld t h i f j a' e o _ _ _ _ =>
    exfalso; simp only [ldSt] at hp; split at hp <;> (rw [hu] at hp; cases hp)
  | tr x _ _ _ _ =>
    exfalso; simp only [trSt] at hp; split at hp <;> (rw [hu] at hp; cases hp)
  | trM x _ _ _ _ =>
    exfalso; split at hp <;> (rw [hu] at hp; cases hp)
  | trC x f v _ _ _ =>
    exfalso; simp only [scC] at hp; split at hp <;> (rw [hu] at hp; cases hp)
  | sp t u c j A arg _ _ _ _ _ _ _ _ =>
    exfalso; simp only [spSt, alSt] at hp; rw [hu] at hp; cases hp
  | ex t _ _ => exfalso; simp only [exSt] at hp; rw [hu] at hp; cases hp
  | pkP t k e o _ _ _ _ => exfalso; simp only [pkPSt] at hp; rw [hu] at hp; cases hp
  | al t j b _ _ _ _ => exfalso; simp only [alSt] at hp; rw [hu] at hp; cases hp
  | hl t h a' f j sr v w _ => exfalso; simp only [hlSt] at hp; rw [hu] at hp; cases hp
  | _ => exfalso; first | (rw [hu] at hp; cases hp) | (simp only at hp; rw [hu] at hp; cases hp)

/-- Corollary: in the copy phase (after the H3 handshake completes, `cp = copy`) the
checkpoint and a CPU's acknowledgement cannot pin: every unparked thread and every CPU has
already adopted the epoch. The remaining sources are loads (thread or handler), resumes,
rebinds, frontier heals, scans of parked threads and wake-ups. -/
theorem pin_src_copy {s s' : St} {l : Lbl} (hst : Step C D s l s') {a : Nat}
    (hhs : s.hsDone C) (hu : s.rs a = .untouched) (hp : s'.rs a = .pinned) :
    (∃ t h a' f j sr e o, s.pc t h = .slow a' f j sr (.ptr a e o)) ∨
    (∃ t, t < C.nt ∧ s.parked t) ∨ (∃ t, s.ctxOK C t false) ∨ (∃ t i, s.deep t i) := by
  obtain ⟨hk, _, hev, hl⟩ := pin_src hst hu hp
  cases hk with
  | sl t h a' f j sr x e o hpc => have : a = x := hl; subst this; exact .inl ⟨t, h, a', f, j, sr, e, o, hpc⟩
  | ck t Dp ht hpk hlt => exact absurd (hhs.1 t ht hpk) (by omega)
  | cAck c hc =>
    obtain ⟨e, o, hlt, _⟩ := hl
    exact absurd (hhs.2 c hc) (by omega)
  | res t c Dp ht hpk => exact .inr (.inl ⟨t, ht, hpk⟩)
  | rb t k i j hc => exact .inr (.inr (.inl ⟨t, hc⟩))
  | frT t i hc hd => exact .inr (.inr (.inr ⟨t, i, hd⟩))
  | frC t i ht hd => exact .inr (.inr (.inr ⟨t, i, hd⟩))
  | scP t ht hpk _ => exact .inr (.inl ⟨t, ht, hpk⟩)
  | wk t w k e o ht hpk _ _ => exact .inr (.inl ⟨t, ht, hpk⟩)

end Binman
