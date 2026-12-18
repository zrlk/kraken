import Binman.TornReg

/-!
# The abandon step is a base step taken back

`abSt s t h` makes the slow path in flight of context `(t, h)` idle. This file shows that every
state reachable in the base model with the abandon step is reachable in the base model
(`ReachAB.toReach`): a slow path in flight was started by a load whose only effect was to start
it, and no step reads a slow path in flight except to finish it, so the run without that load
reaches the abandoned state. Hence the image of every reachable state of the register system of
torn reads is reachable in the base model (`ReachRG.imgReach`).
-/

namespace Binman

open Classical

noncomputable section

variable {C : Cfg} {D : Design}

section ab

variable {s : St} {t : Nat} {h : Bool}

theorem ab_idle {u : Nat} {k : Bool} (hp : s.pc u k = .idle) : (abSt s t h).pc u k = .idle := by
  rcases abSt_pc (s := s) (t := t) (h := h) u k with e | e <;> rw [e]; exact hp

theorem ab_ctx {u : Nat} {k : Bool} (hc : s.ctxOK C u k) : (abSt s t h).ctxOK C u k :=
  ⟨hc.1, ab_idle hc.2.1, fun hk => ab_idle (hc.2.2 hk)⟩

theorem ab_pc_ne {u : Nat} {k : Bool} (hne : ¬ (u = t ∧ k = h)) : (abSt s t h).pc u k = s.pc u k := by
  show upd s.pc t (upd (s.pc t) h .idle) u k = s.pc u k
  by_cases hu : u = t
  · subst hu; have hk : k ≠ h := fun e => hne ⟨rfl, e⟩; simp [upd, hk]
  · simp [upd, hu]

theorem ab_upd_ne (pc : Nat → Bool → Pc) {u : Nat} {k : Bool} (hne : ¬ (u = t ∧ k = h)) (p : Pc) :
    upd (upd pc u (upd (pc u) k p)) t (upd (upd pc u (upd (pc u) k p) t) h .idle) =
      upd (upd pc t (upd (pc t) h .idle)) u (upd (upd pc t (upd (pc t) h .idle) u) k p) := by
  funext x y
  by_cases hx : x = u <;> by_cases hx' : x = t <;> by_cases hy : y = k <;> by_cases hy' : y = h <;>
    simp_all [upd]

theorem ab_idle_cpu {c : Nat}
    (H : ∀ u, u < C.nt → s.cpu u = c → s.pc u false = .idle ∧ s.pc u true = .idle) :
    ∀ u, u < C.nt → (abSt s t h).cpu u = c →
      (abSt s t h).pc u false = .idle ∧ (abSt s t h).pc u true = .idle :=
  fun u hu hc => let H' := H u hu hc; ⟨ab_idle H'.1, ab_idle H'.2⟩

theorem ab_ack (s : St) (c : Nat) : ackSt C (abSt s t h) c = abSt (ackSt C s c) t h := by
  unfold ackSt
  split <;> split <;> first | rfl | (exfalso; simp_all [abSt])

theorem ab_ck (s : St) (u : Nat) (Dp : Nat → Prop) :
    ckSt C (abSt s t h) u Dp = abSt (ckSt C s u Dp) t h := by
  simp only [ckSt, ab_ack]; rfl

end ab

macro "aeq" : tactic => `(tactic| (
  (try simp only [St.ctxOK, St.runs] at *)
  (try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt, healToBuf, healToQ, trSt, scC, chSt, exSt,
    spSt, wkSt, pkPSt] at *)
  first
  | rfl
  | (((repeat' split) <;> (first | rfl | (exfalso; simp_all [abSt]))); done)))

/-- A base step that leaves the slow path in flight of `(t, h)` alone commutes with abandoning
it. -/
theorem comm_ab {s s' : St} {l : Lbl} {t : Nat} {h : Bool} {a f j : Nat} {sr v : Ref}
    (hst : Step C D s l s') (hp : s.pc t h = .slow a f j sr v) (hp' : s'.pc t h = s.pc t h) :
    Step C D (abSt s t h) l (abSt s' t h) := by
  cases hst with
  | ld u k i f' j' a' e o hc hi hj hs =>
    have hne : ¬ (u = t ∧ k = h) := by rintro ⟨rfl, rfl⟩; rw [hc.2.1] at hp; cases hp
    refine step_cast (Step.ld _ u k i f' j' a' e o (ab_ctx hc) hi hj hs) rfl ?_
    dsimp only [ldSt, abSt]
    by_cases hg : (s.fld a' f').good (s.seen u) = true
    · simp only [hg, ite_true]
    · simp only [hg, ite_false, Bool.false_eq_true]
      simp only [ab_upd_ne _ hne] <;> rfl
  | sl u k a' f' j' sr' x e o hq =>
    have hne : ¬ (u = t ∧ k = h) := by
      rintro ⟨rfl, rfl⟩; rw [hq] at hp; cases hp
      simp [slSt, upd, hq] at hp'
    refine step_cast (Step.sl _ u k a' f' j' sr' x e o (by rw [ab_pc_ne hne]; exact hq)) rfl ?_
    dsimp only [slSt, abSt]; simp only [ab_upd_ne _ hne] <;> rfl
  | hl u k a' f' j' sr' v' w hq =>
    have hne : ¬ (u = t ∧ k = h) := by rintro ⟨rfl, rfl⟩; rw [hq] at hp; cases hp
    refine step_cast (Step.hl _ u k a' f' j' sr' v' w (by rw [ab_pc_ne hne]; exact hq)) rfl ?_
    dsimp only [hlSt, abSt]; simp only [ab_upd_ne _ hne] <;> rfl
  | st u k i f' j' a' e o hc hi hj hs hf =>
    exact step_cast (Step.st _ u k i f' j' a' e o (ab_ctx hc) hi hj hs hf) rfl (by aeq)
  | mv u k i j' hc hi hj => exact step_cast (Step.mv _ u k i j' (ab_ctx hc) hi hj) rfl (by aeq)
  | nul u k j' hc hj => exact step_cast (Step.nul _ u k j' (ab_ctx hc) hj) rfl (by aeq)
  | al u j' b hc hj hb ht => exact step_cast (Step.al _ u j' b (ab_ctx hc) hj hb ht) rfl (by aeq)
  | rc u k j' hc hj => exact step_cast (Step.rc _ u k j' (ab_ctx hc) hj) rfl (by aeq)
  | rb u k i j' hc hi hj => exact step_cast (Step.rb _ u k i j' (ab_ctx hc) hi hj) rfl (by aeq)
  | frT u i hc hi => exact step_cast (Step.frT _ u i (ab_ctx hc) hi) rfl (by aeq)
  | frC u i ht hd => exact step_cast (Step.frC _ u i ht hd) rfl (by aeq)
  | ck u Dp ht hpk hc hp0 hp1 hse hd hidle =>
    exact step_cast (Step.ck _ u Dp ht hpk hc (ab_idle hp0) (ab_idle hp1) hse hd
      (ab_idle_cpu hidle)) rfl (ab_ck s u Dp)
  | cAck c hc hall => exact step_cast (Step.cAck _ c hc hall) rfl (ab_ack s c)
  | pk u hc => exact step_cast (Step.pk _ u (ab_ctx hc)) rfl (by aeq)
  | res u c Dp ht hpk hsv hex hc hidle hd =>
    refine step_cast (Step.res _ u c Dp ht hpk hsv hex hc (ab_idle_cpu hidle) hd) rfl ?_
    dsimp only
    split <;> split <;>
      first
      | exact ab_ck { s with parked := upd s.parked u False, cpu := upd s.cpu u c } u Dp
      | exact ab_ack { s with parked := upd s.parked u False, cpu := upd s.cpu u c } c
      | (exfalso; simp_all [abSt])
  | sp u v c j' A arg hc hv hpv hev hcn hj hav hA =>
    exact step_cast (Step.sp _ u v c j' A arg (ab_ctx hc) hv hpv hev hcn hj hav hA) rfl (by aeq)
  | ex u hc hd => exact step_cast (Step.ex _ u (ab_ctx hc) hd) rfl (by aeq)
  | pkP u k e o hc hd hnf hs =>
    exact step_cast (Step.pkP _ u k e o (ab_ctx hc) hd hnf hs) rfl (by aeq)
  | wk v w k e o ht hpk hsv hr hd hs =>
    exact step_cast (Step.wk _ v w k e o ht hpk hsv hr hd hs) rfl (by aeq)
  | mg u c hc hcn hse hidle =>
    exact step_cast (Step.mg _ u c (ab_ctx hc) hcn hse (ab_idle_cpu hidle)) rfl (by aeq)
  | scP u ht hpk hse hd => exact step_cast (Step.scP _ u ht hpk hse hd) rfl (by aeq)
  | rA5 u g0 g1 g2 g3 =>
    exact step_cast (Step.rA5 _ u g0 g1 g2 (g3.imp id (fun hh => ⟨ab_idle hh.1, ab_idle hh.2⟩)))
      rfl (by aeq)
  | rA0 u g0 g1 g2 g3 =>
    exact step_cast (Step.rA0 _ u g0 g1 g2 (g3.imp id (fun hh => ⟨ab_idle hh.1, ab_idle hh.2⟩)))
      rfl (by aeq)
  | h1 g0 g1 g2 =>
    exact step_cast (Step.h1 _ g0 g1 g2) rfl (by aeq)
  | h1c g0 g1 =>
    exact step_cast (Step.h1c _ g0 g1) rfl (by aeq)
  | fl c g0 =>
    exact step_cast (Step.fl _ c g0) rfl (by aeq)
  | tr x g0 g1 g2 g3 =>
    exact step_cast (Step.tr _ x g0 g1 g2 g3) rfl (by aeq)
  | trM x g0 g1 g2 g3 =>
    exact step_cast (Step.trM _ x g0 g1 g2 g3) rfl (by aeq)
  | trR x f g0 g1 g2 g3 g4 =>
    exact step_cast (Step.trR _ x f g0 g1 g2 g3 g4) rfl (by aeq)
  | trC x f v g0 g1 g2 =>
    exact step_cast (Step.trC _ x f v g0 g1 g2) rfl (by aeq)
  | trE x g0 g1 g2 g3 =>
    exact step_cast (Step.trE _ x g0 g1 g2 g3) rfl (by aeq)
  | rS g0 g1 =>
    exact step_cast (Step.rS _ g0 g1) rfl (by aeq)
  | rX =>
    exact step_cast (Step.rX _) rfl (by aeq)
  | rB5 c g0 g1 g2 g3 =>
    exact step_cast (Step.rB5 _ c g0 g1 g2 g3) rfl (by aeq)
  | rQ5 g0 g1 g2 g3 g4 =>
    exact step_cast (Step.rQ5 _ g0 g1 g2 g3 g4) rfl (by aeq)
  | rE5 g0 g1 g2 g3 g4 g5 =>
    exact step_cast (Step.rE5 _ g0 g1 g2 g3 g4 g5) rfl (by aeq)
  | rB0 c g0 g1 g2 =>
    exact step_cast (Step.rB0 _ c g0 g1 g2) rfl (by aeq)
  | rQ0 g0 g1 g2 g3 g4 g5 =>
    exact step_cast (Step.rQ0 _ g0 g1 g2 g3 g4 g5) rfl (by aeq)
  | rE0 g0 g1 g2 g3 g4 =>
    exact step_cast (Step.rE0 _ g0 g1 g2 g3 g4) rfl (by aeq)
  | ch E g0 g1 g2 =>
    exact step_cast (Step.ch _ E g0 g1 g2) rfl (by aeq)
  | h3 g0 g1 =>
    exact step_cast (Step.h3 _ g0 g1) rfl (by aeq)
  | h3c g0 g1 =>
    exact step_cast (Step.h3c _ g0 g1) rfl (by aeq)
  | cpy x b g0 g1 g2 g3 g4 g5 g6 =>
    exact step_cast (Step.cpy _ x b g0 g1 g2 g3 g4 g5 g6) rfl (by aeq)
  | ins x b g0 =>
    exact step_cast (Step.ins _ x b g0) rfl (by aeq)
  | rd g0 g1 g2 =>
    exact step_cast (Step.rd _ g0 g1 g2) rfl (by aeq)

/-- A step that changes the context `(t, h)` into a slow path in flight is the load that started
it, and abandoning that slow path gives back the state before the load. -/
theorem birth {s0 s : St} {l : Lbl} {t : Nat} {h : Bool} {a f j : Nat} {sr v : Ref}
    (hst : Step C D s0 l s) (hp : s.pc t h = .slow a f j sr v) (hne : s0.pc t h ≠ s.pc t h) :
    abSt s t h = s0 := by
  cases hst with
  | ld u k i f' j' a' e o hc hi hj hs =>
    by_cases hg : (s0.fld a' f').good (s0.seen u) = true
    · exfalso; apply hne; simp [ldSt, hg]
    · by_cases hut : u = t ∧ k = h
      · obtain ⟨rfl, rfl⟩ := hut
        have h0 := hc.2.1
        apply St.ext' <;> (try (simp only [abSt, ldSt, hg]; rfl))
        simp only [abSt, ldSt, hg, Bool.false_eq_true, ite_false]
        funext x y; by_cases hx : x = u <;> by_cases hy : y = k <;> simp_all [upd]
      · exfalso; apply hne
        simp only [ldSt, hg, Bool.false_eq_true, ite_false]
        by_cases hx : t = u
        · subst hx; have hy : h ≠ k := fun e => hut ⟨rfl, e.symm⟩; simp [upd, hy]
        · simp [upd, hx]
  | sl u k a' f' j' sr' x e o hq =>
    exfalso
    by_cases hut : u = t ∧ k = h
    · obtain ⟨rfl, rfl⟩ := hut; simp [slSt] at hp
    · apply hne; simp only [slSt]
      by_cases hx : t = u
      · subst hx; have hy : h ≠ k := fun e => hut ⟨rfl, e.symm⟩; simp [upd, hy]
      · simp [upd, hx]
  | hl u k a' f' j' sr' v' w hq =>
    exfalso
    by_cases hut : u = t ∧ k = h
    · obtain ⟨rfl, rfl⟩ := hut; simp [hlSt] at hp
    · apply hne; simp only [hlSt]
      by_cases hx : t = u
      · subst hx; have hy : h ≠ k := fun e => hut ⟨rfl, e.symm⟩; simp [upd, hy]
      · simp [upd, hx]
  | frC => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | ck => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | cAck => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | pk => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | res => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | sp => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | ex => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | pkP => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | wk => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | mg => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | scP => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | rA5 => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | rA0 => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | h1 => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | h1c => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | fl => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | tr => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | trM => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | trR => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | trC => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | trE => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | rS => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | rX => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | rB5 => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | rQ5 => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | rE5 => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | rB0 => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | rQ0 => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | rE0 => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | ch => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | h3 => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | h3c => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | cpy => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | ins => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | rd => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | st => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | mv => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | nul => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | al => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | rc => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | rb => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)
  | frT => exfalso; apply hne; first | rfl | ((try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt,
      healToBuf, healToQ, trSt, scC, chSt, exSt, spSt, wkSt, pkPSt]); (repeat' split) <;> rfl)

/-- Abandoning a slow path in flight keeps a state reachable. -/
theorem Reach.ab {s : St} (hR : Reach C D s) {t : Nat} {h : Bool} {a f j : Nat} {sr v : Ref}
    (hp : s.pc t h = .slow a f j sr v) : Reach C D (abSt s t h) := by
  induction hR with
  | init =>
    have e : Binman.init.pc t h = Pc.idle := rfl
    rw [e] at hp; cases hp
  | step hR0 hst ih =>
    rename_i s0 s1 l
    by_cases e : s0.pc t h = s1.pc t h
    · exact .step (ih (e ▸ hp)) (comm_ab hst (e ▸ hp) e.symm)
    · rw [birth hst hp e]; exact hR0

/-- **Every state of the base model with the abandon step is a state of the base model.** -/
theorem ReachAB.toReach {s : St} (h : ReachAB C D s) : Reach C D s := by
  induction h with
  | init => exact .init
  | step _ hs ih => exact .step ih hs
  | ab t h a f j sr v _ hp ih => exact ih.ab hp

/-- The image of every reachable state of the register system of torn reads is reachable in the
base model. -/
theorem ReachRG.imgReach {S : SRG} (hR : ReachRG C D S) : Reach C D S.img :=
  hR.img.1.toReach

end

end Binman
