import Binman.BackstopB

/-!
# The hypotheses of the backstop's part (b) are satisfiable (`WitnessB`)

A concrete infinite run satisfying every hypothesis of `BCtx` (F4, F5, atomic scans, one CPU,
no threads): the collector runs one cycle every 12 steps, forever (H1, the CPU's
acknowledgement, H1 complete, the final round's start, observe, wave, end, choose with an empty
evacuation set, H3, acknowledgement, H3 complete, `rd`). Every fairness condition holds: each
collector step is taken once per period, and every mutator step's enabling condition is false
(no thread, no object). So `choose_follows` and `wake_or_abort` are not vacuous
(`choose_follows_sat`, `wake_or_abort_sat`).

The witness is small on purpose: it shows the hypotheses are jointly consistent, not that they
hold for runs with mutators.
-/

namespace Binman
namespace WitnessB

open Classical

noncomputable section

def C : Cfg := { nt := 0, nc := 1, reg := id, nf := 1, tid := fun u => 100 + u }
def D : Design := { f4 := true, f5 := true }

/-- The `k`-th step of a period. -/
def nx (k : Nat) (s : St) : St :=
  match k with
  | 0 => { s with ep := s.ep + 1, cp := .h1wait, mark := fun _ => False,
                  young := fun _ => False, rstage := 0 }
  | 1 => ackSt C s 0
  | 2 => { s with cp := .trace }
  | 3 => { s with rstage := 1, r0 := s.cnt, rc0 := s.ccnt,
                  rack := fun _ => False, rbuf := fun _ => False }
  | 4 => { s with rbuf := upd s.rbuf 0 True }
  | 5 => { s with rstage := 2 }
  | 6 => { s with cp := .ended, rstage := 0 }
  | 7 => chSt C s (fun _ => False)
  | 8 => { s with ep := s.ep + 1, cp := .h3wait, q := fun _ => False,
                  buf := fun _ _ => False }
  | 9 => ackSt C s 0
  | 10 => { s with cp := .copy }
  | _ => { s with cp := .done }

/-- The run. -/
def ρ : Nat → St
  | 0 => init
  | n + 1 => nx (n % 12) (ρ n)

/-- What holds at every step. -/
structure Com (s : St) : Prop where
  live : ∀ a, ¬ s.live a
  buf : ∀ c a, ¬ s.buf c a
  q : ∀ a, ¬ s.q a
  sc : s.sc = none
  cop : ∀ a, s.cop a = none
  ev : ∀ r, ¬ s.ev r
  cl : ∀ c k, s.cl c k = .null
  pc : ∀ t h, s.pc t h = .idle
  deep : ∀ t i, ¬ s.deep t i

/-- What holds at position `k` of a period. -/
def Ph (k : Nat) (s : St) : Prop :=
  match k with
  | 0 => s.cp = .done ∧ s.rstage = 0 ∧ s.cseen 0 = s.ep
  | 1 => s.cp = .h1wait ∧ s.rstage = 0 ∧ s.cseen 0 + 1 = s.ep
  | 2 => s.cp = .h1wait ∧ s.rstage = 0 ∧ s.cseen 0 = s.ep
  | 3 => s.cp = .trace ∧ s.rstage = 0 ∧ s.cseen 0 = s.ep
  | 4 => s.cp = .trace ∧ s.rstage = 1 ∧ s.cseen 0 = s.ep ∧ s.cnt 0 = s.r0 0 ∧ s.ccnt = s.rc0
  | 5 => s.cp = .trace ∧ s.rstage = 1 ∧ s.cseen 0 = s.ep ∧ s.cnt 0 = s.r0 0 ∧
      s.ccnt = s.rc0 ∧ s.rbuf 0
  | 6 => s.cp = .trace ∧ s.rstage = 2 ∧ s.cseen 0 = s.ep ∧ s.cnt 0 = s.r0 0 ∧ s.ccnt = s.rc0
  | 7 => s.cp = .ended ∧ s.rstage = 0 ∧ s.cseen 0 = s.ep
  | 8 => s.cp = .chosen ∧ s.rstage = 0 ∧ s.cseen 0 = s.ep
  | 9 => s.cp = .h3wait ∧ s.rstage = 0 ∧ s.cseen 0 + 1 = s.ep
  | 10 => s.cp = .h3wait ∧ s.rstage = 0 ∧ s.cseen 0 = s.ep
  | _ => s.cp = .copy ∧ s.rstage = 0 ∧ s.cseen 0 = s.ep

/-- The acknowledgement of CPU 0 with null closures only sets its epoch. -/
theorem ack_f {s : St} (hcl : ∀ c k, s.cl c k = .null) (hlt : s.cseen 0 < s.ep) :
    (ackSt C s 0).cp = s.cp ∧ (ackSt C s 0).ep = s.ep ∧ (ackSt C s 0).cseen 0 = s.ep ∧
    (ackSt C s 0).live = s.live ∧ (ackSt C s 0).buf = s.buf ∧ (ackSt C s 0).q = s.q ∧
    (ackSt C s 0).sc = s.sc ∧ (ackSt C s 0).cop = s.cop ∧ (ackSt C s 0).ev = s.ev ∧
    (ackSt C s 0).cl = s.cl ∧ (ackSt C s 0).pc = s.pc ∧ (ackSt C s 0).deep = s.deep ∧
    (ackSt C s 0).rstage = s.rstage := by
  unfold ackSt
  rw [if_pos hlt]
  refine ⟨rfl, rfl, by simp [healToBuf], rfl, ?_, rfl, rfl, rfl, rfl, ?_, rfl, rfl, rfl⟩
  · funext c a
    simp only [healToBuf, pushSet, hcl]
    split
    · simp only [upd]; split
      · rename_i h; subst h; simp
      · rfl
    · rfl
  · funext c k
    simp only [upd]; split
    · rename_i h; subst h; simp [hcl, St.healR]
    · rfl

theorem com_init : Com init := by
  constructor <;> simp [init]

macro "phs" : tactic => `(tactic| simp only [Ph, Nat.reduceAdd, Nat.reduceMod] at *)

theorem inv : ∀ n, Com (ρ n) ∧ Ph (n % 12) (ρ n) := by
  intro n
  induction n with
  | zero => exact ⟨com_init, by show Ph 0 init; simp [Ph, init]⟩
  | succ n ih =>
    obtain ⟨K, P⟩ := ih
    show Com (nx (n % 12) (ρ n)) ∧ Ph ((n + 1) % 12) (nx (n % 12) (ρ n))
    rw [Nat.add_mod]
    have hk : n % 12 < 12 := Nat.mod_lt _ (by decide)
    generalize n % 12 = k at hk P ⊢
    generalize ρ n = s at K P ⊢
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
          k = 11 := by omega
    all_goals phs
    · obtain ⟨p1, p2, p3⟩ := P
      exact ⟨⟨K.live, K.buf, K.q, K.sc, K.cop, K.ev, K.cl, K.pc, K.deep⟩,
        by simp [nx, p2, p3]⟩
    · obtain ⟨p1, p2, p3⟩ := P
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
        ack_f K.cl (by omega : s.cseen 0 < s.ep)
      simp only [nx]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [h4]; exact K.live
      · rw [h5]; exact K.buf
      · rw [h6]; exact K.q
      · rw [h7]; exact K.sc
      · rw [h8]; exact K.cop
      · rw [h9]; exact K.ev
      · rw [h10]; exact K.cl
      · rw [h11]; exact K.pc
      · rw [h12]; exact K.deep
      · rw [h1, h2, h3, h13]; exact ⟨p1, p2, rfl⟩
    · obtain ⟨p1, p2, p3⟩ := P
      exact ⟨⟨K.live, K.buf, K.q, K.sc, K.cop, K.ev, K.cl, K.pc, K.deep⟩, by simp [nx, p2, p3]⟩
    · obtain ⟨p1, p2, p3⟩ := P
      exact ⟨⟨K.live, K.buf, K.q, K.sc, K.cop, K.ev, K.cl, K.pc, K.deep⟩, by simp [nx, p1, p3]⟩
    · obtain ⟨p1, p2, p3, p4, p5⟩ := P
      exact ⟨⟨K.live, K.buf, K.q, K.sc, K.cop, K.ev, K.cl, K.pc, K.deep⟩,
        by simp [nx, upd, p1, p2, p3, p4, p5]⟩
    · obtain ⟨p1, p2, p3, p4, p5, p6⟩ := P
      exact ⟨⟨K.live, K.buf, K.q, K.sc, K.cop, K.ev, K.cl, K.pc, K.deep⟩,
        by simp [nx, p1, p3, p4, p5]⟩
    · obtain ⟨p1, p2, p3, p4, p5⟩ := P
      exact ⟨⟨K.live, K.buf, K.q, K.sc, K.cop, K.ev, K.cl, K.pc, K.deep⟩, by simp [nx, p3]⟩
    · obtain ⟨p1, p2, p3⟩ := P
      exact ⟨⟨fun a h => K.live a h.1, K.buf, K.q, K.sc, K.cop, fun _ h => h, K.cl, K.pc,
        K.deep⟩, by simp [nx, chSt, p2, p3]⟩
    · obtain ⟨p1, p2, p3⟩ := P
      exact ⟨⟨K.live, fun _ _ h => h, fun _ h => h, K.sc, K.cop, K.ev, K.cl, K.pc, K.deep⟩,
        by simp [nx, p2, p3]⟩
    · obtain ⟨p1, p2, p3⟩ := P
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ :=
        ack_f K.cl (by omega : s.cseen 0 < s.ep)
      simp only [nx]
      refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
      · rw [h4]; exact K.live
      · rw [h5]; exact K.buf
      · rw [h6]; exact K.q
      · rw [h7]; exact K.sc
      · rw [h8]; exact K.cop
      · rw [h9]; exact K.ev
      · rw [h10]; exact K.cl
      · rw [h11]; exact K.pc
      · rw [h12]; exact K.deep
      · rw [h1, h2, h3, h13]; exact ⟨p1, p2, rfl⟩
    · obtain ⟨p1, p2, p3⟩ := P
      exact ⟨⟨K.live, K.buf, K.q, K.sc, K.cop, K.ev, K.cl, K.pc, K.deep⟩, by simp [nx, p2, p3]⟩
    · obtain ⟨p1, p2, p3⟩ := P
      exact ⟨⟨K.live, K.buf, K.q, K.sc, K.cop, K.ev, K.cl, K.pc, K.deep⟩, by simp [nx, p2, p3]⟩

theorem com (n : Nat) : Com (ρ n) := (inv n).1

theorem ph {n k : Nat} (h : n % 12 = k) : Ph k (ρ n) := h ▸ (inv n).2

theorem nt0 {t : Nat} (ht : t < C.nt) : False := by simp [C] at ht

theorem nc1 {c : Nat} (hc : c < C.nc) : c = 0 := by simp [C] at hc; omega

theorem hs_of {s : St} (h : s.cseen 0 = s.ep) : s.hsDone C :=
  ⟨fun _ ht => absurd ht (fun h => nt0 h), fun c hc => by rw [nc1 hc]; exact h⟩

theorem steps (n : Nat) : ∃ l, Step C D (ρ n) l (ρ (n + 1)) := by
  show ∃ l, Step C D (ρ n) l (nx (n % 12) (ρ n))
  have K := com n
  have P := (inv n).2
  have hk : n % 12 < 12 := Nat.mod_lt _ (by decide)
  generalize n % 12 = k at hk P ⊢
  generalize ρ n = s at K P ⊢
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
        k = 11 := by omega
  all_goals phs
  · exact ⟨_, Step.h1 s P.1 (hs_of P.2.2) K.cop⟩
  · exact ⟨_, Step.cAck s 0 (by decide) (fun _ hu => absurd hu (fun h => nt0 h))⟩
  · exact ⟨_, Step.h1c s P.1 (hs_of P.2.2)⟩
  · exact ⟨_, Step.rS s P.1 P.2.1⟩
  · exact ⟨_, Step.rB5 s 0 rfl P.2.1 (by decide) (K.buf 0)⟩
  · exact ⟨_, Step.rQ5 s rfl P.2.1 (fun c hc => by rw [nc1 hc]; exact P.2.2.2.2.2) K.q
      (fun _ ht => absurd ht (fun h => nt0 h))⟩
  · exact ⟨_, Step.rE5 s rfl P.2.1 (fun _ ht => absurd ht (fun h => nt0 h))
      (fun c hc => by rw [nc1 hc]; exact P.2.2.2.1) P.2.2.2.2 K.sc⟩
  · exact ⟨_, Step.ch s (fun _ => False) P.1 (fun _ h => h.elim) (fun _ h => h.elim)⟩
  · exact ⟨_, Step.h3 s P.1 (hs_of P.2.2)⟩
  · exact ⟨_, Step.cAck s 0 (by decide) (fun _ hu => absurd hu (fun h => nt0 h))⟩
  · exact ⟨_, Step.h3c s P.1 (hs_of P.2.2)⟩
  · exact ⟨_, Step.rd s P.1 (fun x hx => absurd hx (K.ev _)) K.cop⟩

theorem run : Run C D ρ := ⟨.init, steps⟩

/-- Position `k` of the period recurs; the step taken there has the effect `P`. -/
theorem io {k : Nat} (hk : k < 12) {tk : Nat → Prop} (h : ∀ n, n % 12 = k → tk n) :
    InfOft tk :=
  fun N => ⟨12 * N + k, by omega, h _ (by omega)⟩

theorem dis {en : Nat → Prop} (h : ∀ n, ¬ en n) {tk : Nat → Prop} : WFair en tk :=
  wfair_of_inf_dis fun N => ⟨N, Nat.le_refl _, h N⟩

theorem idle {n t : Nat} {h : Bool} : (ρ n).pc t h = .idle := (com n).pc t h

/-- **The hypotheses of part (b) hold on a run.** -/
theorem bctx : BCtx C D ρ := by
  refine ⟨rfl, rfl, rfl, by decide, run, ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_⟩
  -- MFair
  · intro t h a f j sr x e o; exact dis fun n hn => by rw [idle] at hn; cases hn
  · intro t h a f j sr v w; exact dis fun n hn => by rw [idle] at hn; cases hn
  · intro t i ht; exact absurd ht (fun h => nt0 h)
  · intro t ht; exact absurd ht (fun h => nt0 h)
  · intro c _ _; exact fun N => ⟨N, Nat.le_refl _, (com (N + 1)).buf c⟩
  · intro x; exact dis fun n hn => (com n).q x hn.2.1
  · intro _; exact io (k := 3) (by decide) fun n h => (ph (n := n + 1) (k := 4) (by omega)).2.1
  · intro c hc _
    rw [nc1 hc]; exact io (k := 4) (by decide) fun n h =>
      (ph (n := n + 1) (k := 5) (by omega)).2.2.2.2.2
  · intro _; exact io (k := 5) (by decide) fun n h => (ph (n := n + 1) (k := 6) (by omega)).2.1
  · intro t ht; exact absurd ht (fun h => nt0 h)
  · intro _; exact io (k := 6) (by decide) fun n h => (ph (n := n + 1) (k := 7) (by omega)).1
  · exact wfair_of_inf_dis fun N => ⟨12 * N, by omega, fun hf => by
      have := (ph (n := 12 * N) (k := 0) (by omega)).2.1; have := hf.1; omega⟩
  -- HFair
  · intro t h a f j sr x e o; exact dis fun n hn => by rw [idle] at hn; cases hn
  · intro t h a f j sr v w; exact dis fun n hn => by rw [idle] at hn; cases hn
  · intro t i ht; exact absurd ht (fun h => nt0 h)
  · intro t ht; exact absurd ht (fun h => nt0 h)
  · intro c hc _
    rw [nc1 hc]; exact io (k := 1) (by decide) fun n h =>
      (ph (n := n + 1) (k := 2) (by omega)).2.2
  · intro _; exact io (k := 2) (by decide) fun n h => (ph (n := n + 1) (k := 3) (by omega)).1
  · intro _; exact io (k := 10) (by decide) fun n h => (ph (n := n + 1) (k := 11) (by omega)).1
  -- CFair
  · intro x; exact dis fun n hn => (com n).ev _ hn.2.1.1
  · intro x b; exact dis fun n hn => by rw [(com n).cop x] at hn; cases hn
  · intro _; exact io (k := 11) (by decide) fun n h => (ph (n := n + 1) (k := 0) (by omega)).1
  -- choose, H3, H1
  · intro _; exact io (k := 7) (by decide) fun n h => (ph (n := n + 1) (k := 8) (by omega)).1
  · intro _; exact io (k := 8) (by decide) fun n h => (ph (n := n + 1) (k := 9) (by omega)).1
  · intro _; exact io (k := 0) (by decide) fun n h => (ph (n := n + 1) (k := 1) (by omega)).1
  -- FPrio
  · intro n _ c
    exact ⟨n, Nat.le_refl _, fun m _ ⟨t, _, ht, _⟩ => nt0 ht⟩
  -- Abandon
  · intro n h0 h1
    have P0 := (inv n).2
    have P1 := (inv (n + 1)).2
    rw [Nat.add_mod] at P1
    have hk : n % 12 < 12 := Nat.mod_lt _ (by decide)
    generalize n % 12 = k at hk P0 P1
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨
        k = 11 := by omega
    all_goals phs
    all_goals first
      | exact absurd P0.2.1 h0
      | exact absurd P1.2.1 h1
      | exact .inl P1.1
      | (have := P1.2.1; omega)
  -- DFin
  · intro n t; exact ⟨0, fun i _ => (com n).deep t i⟩
  -- Room
  · intro m _; exact ⟨0, ⟨(com m).live 0, (com m).ev _⟩, fun u => by show 100 + u ≠ 0; omega⟩
  -- CopyFin
  · intro n _; exact ⟨0, fun x _ => ⟨fun h => (com n).ev _ h.1, (com n).cop x⟩⟩

/-- `choose_follows` is not vacuous. -/
theorem choose_follows_sat (n : Nat) :
    ∃ h m, n ≤ h ∧ h < m ∧ isH1 (ρ h) (ρ (h + 1)) ∧ (ρ m).cp = .ended ∧
      (∀ j, h < j → j ≤ m → inWin (ρ j)) ∧ ∃ E, ρ (m + 1) = chSt C (ρ m) E :=
  choose_follows bctx n

/-- The run with the ghost of `Backstop`. -/
def σ : Nat → SHB
  | 0 => ⟨init, Rch C init⟩
  | n + 1 => ⟨ρ (n + 1), fun a => (¬ isH1 (σ n).s (ρ (n + 1)) ∧ (σ n).seen a) ∨ Rch C (ρ (n + 1)) a⟩

theorem σ_s : ∀ n, (σ n).s = ρ n
  | 0 => rfl
  | _ + 1 => rfl

theorem σ_step (n : Nat) : ∃ l, StepHB C D (σ n) l (σ (n + 1)) := by
  obtain ⟨l, h⟩ := steps n
  rw [← σ_s n] at h
  exact ⟨l, StepHB.mk (σ n) l (ρ (n + 1)) h⟩

/-- `wake_or_abort` is not vacuous. -/
theorem wake_or_abort_sat (n : Nat) :
    ∃ h m E, n ≤ h ∧ h < m ∧ isH1 (σ h).s (σ (h + 1)).s ∧ (σ (m + 1)).s = chSt C (σ m).s E ∧
      ∀ b, (σ (m + 1)).s.avail C b ∨ E (C.reg b) ∨ (σ m).s.young (C.reg b) ∨
        ∃ a, C.reg a = C.reg b ∧ ∃ j, h < j ∧ j ≤ m ∧ Rch C (σ j).s a := by
  have hK : BCtx C D (fun k => (σ k).s) := by
    have : (fun k => (σ k).s) = ρ := funext σ_s
    rw [this]; exact bctx
  exact wake_or_abort .init σ_step hK n

end

end WitnessB
end Binman
