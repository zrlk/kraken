import Binman.PStepMW

/-!
# Progress with several tracing workers: marking ends

The marking argument of `Binman/Progress.lean` for the system with any number of tracing
workers, each scanning one field at a time (`fs = true`). It closes the gap that `mark_ends`
leaves for the field-by-field scan (it assumes `fs = false`), also for one worker.

The base argument carries over through `StepMW.bstep`: the measures only shrink and settle;
every thread is flipped and no slot is beyond a frontier; no context enters a slow path; the
counters stop (a worker's heal that pushes loses a field that was not good, `tr_pushF`); every
context goes idle and the buffers drain. The queue argument is new: a worker's scan ends
because an object has finitely many fields (`scan_ends`); once the counters stop and the
buffers are empty the queue only shrinks, so it settles; then no scan is open (it would end and
dequeue its object), so every worker is idle; and an idle worker claims any object left
queued. Then the next round ends.

The argument is stated for runs with hand-offs (`StepMH`, chunked scans), under the hypothesis
that, while tracing lasts, the scan of each object is handed off only finitely often
(`HFinMH`): once the queue has settled only finitely many objects are queued, so from some
point on no scan is handed off and a worker's scan ends as before. A run of the worker system is such a run with no hand-off.
-/

namespace Binman

open Classical

noncomputable section

variable {C : Cfg} {D : Design} {nw : Nat}

/-! ## Fair runs of the system with workers -/

/-- An infinite run of the system with workers from a reachable state. -/
def RunMW (C : Cfg) (D : Design) (nw : Nat) (ρ : Nat → SW) : Prop :=
  ReachMW C D nw (ρ 0) ∧ ∀ n, ∃ l, StepMW C D nw (ρ n) l (ρ (n + 1))

/-- The step from `S` to `S'` hands the scan of `x` from worker `w` to the idle worker `w'`. -/
def HandOf (nw x : Nat) (S S' : SW) : Prop :=
  ∃ w w', w < nw ∧ w' < nw ∧ w ≠ w' ∧ (S.ws w').sc = none ∧ (S.ws w).sc = some x ∧
    S' = S.hand w w'

/-- An infinite run of the system with workers and hand-offs from a reachable state. -/
def RunMH (C : Cfg) (D : Design) (nw : Nat) (ρ : Nat → SW) : Prop :=
  ReachMH C D nw (ρ 0) ∧ ∀ n, ∃ l, StepMH C D nw (ρ n) l (ρ (n + 1))

/-- Finitely many hand-offs per scan, within one marking phase: if the run stays in tracing
from `n` on, then for each object, from some point on no step hands off a scan of it. A run that
leaves tracing meets it vacuously, so hand-offs in later cycles are not restricted; nor are
hand-offs between idle workers. -/
def HFinMH (nw : Nat) (ρ : Nat → SW) (n : Nat) : Prop :=
  (∀ m, n ≤ m → (ρ m).s.cp = .trace) → ∀ x, ∃ N, ∀ m, N ≤ m → ¬ HandOf nw x (ρ m) (ρ (m + 1))

/-- The round's end with workers fails: at stage 2, after the wave, with a counter moved since
the round's start or a scan open. -/
def RFailMW (C : Cfg) (nw : Nat) (S : SW) : Prop :=
  S.s.rstage = 2 ∧ (∀ t, t < C.nt → S.s.rack t) ∧
    ¬ ((∀ c, c < C.nc → S.s.cnt c = S.s.r0 c) ∧ S.cb = S.cb0 ∧ (∀ w, w < nw → S.wc w = S.wr0 w) ∧
      ∀ w, w < nw → (S.ws w).sc = none)

/-- P22 with workers: a round is left only by its end or after it has failed. -/
def AbandonMW (C : Cfg) (nw : Nat) (ρ : Nat → SW) : Prop :=
  ∀ n, (ρ n).s.rstage ≠ 0 → (ρ (n + 1)).s.rstage = 0 → (ρ (n + 1)).s.cp = .ended ∨ RFailMW C nw (ρ n)

/-- The premises of the round's end with workers. -/
def rE5MWEn (C : Cfg) (D : Design) (nw : Nat) (S : SW) : Prop :=
  D.f5 = true ∧ S.s.rstage = 2 ∧ (∀ t, t < C.nt → S.s.rack t) ∧
    (∀ c, c < C.nc → S.s.cnt c = S.s.r0 c) ∧ S.cb = S.cb0 ∧ (∀ w, w < nw → S.wc w = S.wr0 w) ∧
    ∀ w, w < nw → (S.ws w).sc = none

/-- Weak fairness, on effects: the base actions marking needs (as `MFair`, without the atomic
trace step), the round's end and abandonment with workers, and the workers' steps. A worker
claims a queued object when every worker is idle (`wM`); a worker that scans reads an
unscanned field (`wR`), heals the field it read (`wC`), and ends a scan whose fields are all
scanned (`wE`). -/
structure MFairMW (C : Cfg) (D : Design) (nw : Nat) (ρ : Nat → SW) : Prop where
  sl : ∀ t h a f j sr x e o, WFair (fun n => (ρ n).s.pc t h = .slow a f j sr (.ptr x e o))
    (fun n => (ρ (n + 1)).s.pc t h ≠ .slow a f j sr (.ptr x e o))
  hl : ∀ t h a f j sr v w, WFair (fun n => (ρ n).s.pc t h = .heal a f j sr v w)
    (fun n => (ρ (n + 1)).s.pc t h ≠ .heal a f j sr v w)
  frC : ∀ t i, t < C.nt → WFair (fun n => (ρ n).s.deep t i) (fun n => ¬ (ρ (n + 1)).s.deep t i)
  scP : ∀ t, t < C.nt → WFair
    (fun n => (ρ n).s.parked t ∧ (ρ n).s.seen t < (ρ n).s.ep ∧ ∀ i, ¬ (ρ n).s.deep t i)
    (fun n => (ρ (n + 1)).s.seen t = (ρ (n + 1)).s.ep)
  fl : ∀ c, c < C.nc → WFair (fun _ => True) (fun n => ∀ x, ¬ (ρ (n + 1)).s.buf c x)
  rS : WFair (fun n => (ρ n).s.cp = .trace ∧ (ρ n).s.rstage = 0) (fun n => (ρ (n + 1)).s.rstage = 1)
  rB5 : ∀ c, c < C.nc → WFair (fun n => (ρ n).s.rstage = 1 ∧ ∀ x, ¬ (ρ n).s.buf c x)
    (fun n => (ρ (n + 1)).s.rbuf c)
  rQ5 : WFair (fun n => (ρ n).s.rstage = 1 ∧ (∀ c, c < C.nc → (ρ n).s.rbuf c) ∧ (∀ x, ¬ (ρ n).s.q x) ∧
      ∀ t, t < C.nt → (ρ n).s.seen t = (ρ n).s.ep ∧ ∀ i, ¬ (ρ n).s.deep t i)
    (fun n => (ρ (n + 1)).s.rstage = 2)
  rA5 : ∀ t, t < C.nt → WFair (fun n => (ρ n).s.rstage = 2 ∧
      ((ρ n).s.parked t ∨ ((ρ n).s.pc t false = .idle ∧ (ρ n).s.pc t true = .idle)))
    (fun n => (ρ (n + 1)).s.rack t)
  rE5 : WFair (fun n => rE5MWEn C D nw (ρ n)) (fun n => (ρ (n + 1)).s.cp = .ended)
  rX : WFair (fun n => RFailMW C nw (ρ n)) (fun n => (ρ (n + 1)).s.rstage = 0)
  wM : ∀ x, WFair (fun n => (ρ n).s.cp = .trace ∧ (ρ n).s.q x ∧ ∀ w, w < nw → ((ρ n).ws w).sc = none)
    (fun n => ¬ (ρ (n + 1)).s.q x ∨ ∃ w, w < nw ∧ ((ρ (n + 1)).ws w).sc = some x)
  wR : ∀ w x, w < nw → WFair (fun n => ((ρ n).ws w).sc = some x ∧ ((ρ n).ws w).cr = none ∧
      ∃ f, f < C.nf ∧ ¬ ((ρ n).ws w).sd f)
    (fun n => ((ρ (n + 1)).ws w).cr ≠ none)
  wC : ∀ w, w < nw → WFair (fun n => ((ρ n).ws w).cr ≠ none) (fun n => ((ρ (n + 1)).ws w).cr = none)
  wE : ∀ w x, w < nw → WFair (fun n => ((ρ n).ws w).sc = some x ∧ ((ρ n).ws w).cr = none ∧
      ∀ f, f < C.nf → ((ρ n).ws w).sd f)
    (fun n => ((ρ (n + 1)).ws w).sc = none)

theorem RunMW.reach {ρ : Nat → SW} (hr : RunMW C D nw ρ) : ∀ m, ReachMW C D nw (ρ m)
  | 0 => hr.1
  | m + 1 => let ⟨_, h⟩ := hr.2 m; .step (RunMW.reach hr m) h

theorem RunMH.reach {ρ : Nat → SW} (hr : RunMH C D nw ρ) : ∀ m, ReachMH C D nw (ρ m)
  | 0 => hr.1
  | m + 1 => let ⟨_, h⟩ := hr.2 m; .step (RunMH.reach hr m) h

/-- A run of the worker system is a run with hand-offs. -/
theorem RunMW.toMH {ρ : Nat → SW} (hr : RunMW C D nw ρ) : RunMH C D nw ρ :=
  ⟨hr.1.toMH, fun n => let ⟨l, h⟩ := hr.2 n; ⟨l, .mw h⟩⟩

/-- The hypotheses of the marking argument with workers and hand-offs, along a run that stays
in tracing from `n`. -/
structure MWCtx (C : Cfg) (D : Design) (nw : Nat) (ρ : Nat → SW) (n : Nat) : Prop where
  f4 : D.f4 = true
  f5 : D.f5 = true
  fs : D.fs = true
  run : RunMH C D nw ρ
  hfin : HFinMH nw ρ n
  fair : MFairMW C D nw ρ
  ab : AbandonMW C nw ρ
  dfin : DFin (fun m => (ρ m).s)
  tr : ∀ m, n ≤ m → (ρ m).s.cp = .trace

namespace MWCtx

variable {ρ : Nat → SW} {n : Nat} (K : MWCtx C D nw ρ n)
include K

theorem reach (m : Nat) : ReachMH C D nw (ρ m) := RunMH.reach K.run m

theorem J (m : Nat) : InvMW C nw (ρ m) := InvMW.ofReachMH K.f4 K.f5 K.fs (K.reach m)

theorem inv (m : Nat) : Inv C (ρ m).s := (K.J m).inv

theorem scan (m : Nat) : ScanInv C (ρ m).s := (K.J m).scan

theorem stp (m : Nat) : ∃ l, StepMH C D nw (ρ m) l (ρ (m + 1)) := K.run.2 m

/-- The base step behind step `m`, or a hand-off, which leaves the base state as it is. -/
theorem bs (m : Nat) : (∃ s0 s1 l, Step C D s0 l s1 ∧ Inv C s0 ∧ ScanInv C s0 ∧ TInv C s0 ∧
    (∃ k, s0 = (ρ m).s.setW k) ∧ (ρ (m + 1)).s = s1.setW (ρ m).s.getW ∧ BKind s0 s1) ∨
    (ρ (m + 1)).s = (ρ m).s := by
  obtain ⟨_, h⟩ := K.stp m
  rcases h.cases' with h | ⟨w, w', _, _, _, _, he⟩
  · exact .inl (h.bstep K.fs (K.J m))
  · exact .inr (by rw [he]; rfl)

/-! ## The base single-step lemmas, on the base state of the run -/

theorem cpS {m : Nat} (hm : n ≤ m) :
    ((ρ (m + 1)).s.cp = .trace ∨ (ρ (m + 1)).s.cp = .ended) ∧ (ρ (m + 1)).s.ep = (ρ m).s.ep := by
  rcases K.bs m with ⟨s0, s1, _, hs, _, _, _, ⟨k, rfl⟩, he, _⟩ | he
  · have h := tr_cp hs (K.tr m hm); rw [he]; exact h
  · rw [he]; exact ⟨.inl (K.tr m hm), rfl⟩

theorem ep_succ {m : Nat} (hm : n ≤ m) : (ρ (m + 1)).s.ep = (ρ m).s.ep := (K.cpS hm).2

theorem ep_eq {m : Nat} (hm : n ≤ m) : (ρ m).s.ep = (ρ n).s.ep := by
  induction m with
  | zero => have : n = 0 := by omega
            subst this; rfl
  | succ m ih =>
    by_cases h : n = m + 1
    · subst h; rfl
    · rw [K.ep_succ (by omega), ih (by omega)]

theorem liveS {m : Nat} (hm : n ≤ m) {a : Nat} (h : (ρ m).s.live a) : (ρ (m + 1)).s.live a := by
  rcases K.bs m with ⟨s0, s1, _, hs, I, _, _, ⟨k, rfl⟩, he, _⟩ | he
  · rw [he]; exact tr_live_inv K.f4 K.f5 hs (K.tr m hm) I h
  · rw [he]; exact h

theorem ufS {m : Nat} (hm : n ≤ m) {t : Nat} (h : UF C (ρ (m + 1)).s t) : UF C (ρ m).s t := by
  rcases K.bs m with ⟨s0, s1, _, hs, I, _, _, ⟨k, rfl⟩, he, _⟩ | he
  · rw [he] at h; exact tr_UF_inv K.f4 K.f5 hs (K.tr m hm) I h
  · rw [he] at h; exact h

theorem fwS {m : Nat} (hm : n ≤ m) {a f : Nat} (hne : (ρ (m + 1)).s.fld a f ≠ (ρ m).s.fld a f) :
    ((ρ (m + 1)).s.fld a f).good (ρ m).s.ep = true := by
  rcases K.bs m with ⟨s0, s1, _, hs, I, _, _, ⟨k, rfl⟩, he, _⟩ | he
  · rw [he] at hne ⊢; exact tr_fw_inv K.f4 K.f5 hs (K.tr m hm) I hne
  · rw [he] at hne; exact absurd rfl hne

theorem newliveS {m : Nat} (hm : n ≤ m) {a : Nat} (hn : ¬ (ρ m).s.live a)
    (h : (ρ (m + 1)).s.live a) : (ρ (m + 1)).s.mark a ∧ ∀ f, (ρ (m + 1)).s.fld a f = .null := by
  rcases K.bs m with ⟨s0, s1, _, hs, I, _, _, ⟨k, rfl⟩, he, _⟩ | he
  · rw [he] at h ⊢; exact tr_newlive_inv K.f4 K.f5 hs (K.tr m hm) I hn h
  · rw [he] at h; exact absurd h hn

theorem markS {m : Nat} (hm : n ≤ m) {a : Nat} (h : (ρ m).s.mark a) : (ρ (m + 1)).s.mark a := by
  rcases K.bs m with ⟨s0, s1, _, hs, _, _, _, ⟨k, rfl⟩, he, _⟩ | he
  · rw [he]; exact tr_mark hs (K.tr m hm) h
  · rw [he]; exact h

theorem svS {m : Nat} (hm : n ≤ m) {t : Nat} (h : (ρ (m + 1)).s.sv t) (hn : ¬ (ρ m).s.sv t) :
    ∀ i, ((ρ (m + 1)).s.fld (C.tid t) i).good (ρ m).s.ep = true := by
  rcases K.bs m with ⟨s0, s1, _, hs, I, _, _, ⟨k, rfl⟩, he, _⟩ | he
  · rw [he] at h ⊢; exact tr_sv_inv K.f4 K.f5 hs (K.tr m hm) I h hn
  · rw [he] at h; exact absurd h hn

theorem deepS {m : Nat} (hm : n ≤ m) {t i : Nat} (h : (ρ (m + 1)).s.deep t i)
    (hn : ¬ (ρ m).s.deep t i) : (ρ m).s.seen t < (ρ m).s.ep ∧ (ρ (m + 1)).s.seen t = (ρ m).s.ep := by
  rcases K.bs m with ⟨s0, s1, _, hs, I, _, _, ⟨k, rfl⟩, he, _⟩ | he
  · rw [he] at h ⊢; exact tr_deep_inv K.f4 K.f5 hs (K.tr m hm) I h hn
  · rw [he] at h; exact absurd h hn

theorem pushS {m : Nat} (hm : n ≤ m)
    (hcnt : (∃ c, (ρ (m + 1)).s.cnt c ≠ (ρ m).s.cnt c) ∨ (ρ (m + 1)).s.ccnt ≠ (ρ m).s.ccnt) :
    LossF C (ρ m).s (ρ (m + 1)).s := by
  rcases K.bs m with ⟨s0, s1, _, hs, I, S, _, ⟨k, rfl⟩, he, hk⟩ | he
  · rw [he] at hcnt ⊢; have h := tr_pushF K.f4 K.f5 hs (K.tr m hm) I S hk hcnt; exact h
  · rw [he] at hcnt; rcases hcnt with ⟨c, h⟩ | h <;> exact absurd rfl h

theorem pcS {m : Nat} (hm : n ≤ m) {t : Nat} {h : Bool} (hne : (ρ (m + 1)).s.pc t h ≠ (ρ m).s.pc t h) :
    ((ρ m).s.pc t h = .idle ∧ ∃ a f j sr v, (ρ (m + 1)).s.pc t h = .slow a f j sr v ∧
        (ρ m).s.fld a f = v ∧ (ρ (m + 1)).s.fld a f = v ∧ v.good (ρ m).s.ep = false ∧
        (ρ m).s.live a) ∨
    (∃ a f j sr v, (ρ m).s.pc t h = .slow a f j sr v ∧ ∃ w, (ρ (m + 1)).s.pc t h = .heal a f j sr v w) ∨
    (∃ a f j sr v w, (ρ m).s.pc t h = .heal a f j sr v w ∧ (ρ (m + 1)).s.pc t h = .idle ∧
        ((ρ m).s.fld a f ≠ v ∨ ((ρ (m + 1)).s.fld a f).good (ρ m).s.ep = true)) := by
  rcases K.bs m with ⟨s0, s1, _, hs, I, _, _, ⟨k, rfl⟩, he, _⟩ | he
  · rw [he] at hne ⊢; exact tr_pc_inv K.f4 K.f5 hs (K.tr m hm) I hne
  · rw [he] at hne; exact absurd rfl hne

theorem bufS {m : Nat} (hm : n ≤ m) {c x : Nat} (h : (ρ (m + 1)).s.buf c x) (hn : ¬ (ρ m).s.buf c x) :
    (ρ (m + 1)).s.cnt c ≠ (ρ m).s.cnt c := by
  rcases K.bs m with ⟨s0, s1, _, hs, _, _, _, ⟨k, rfl⟩, he, _⟩ | he
  · rw [he] at h ⊢; exact tr_buf K.f5 hs (K.tr m hm) h hn
  · rw [he] at h; exact absurd h hn

theorem qS {m : Nat} (hm : n ≤ m) {x : Nat} (h : (ρ (m + 1)).s.q x) (hn : ¬ (ρ m).s.q x) :
    (∃ c, c < C.nc ∧ (ρ m).s.buf c x) ∨ (ρ (m + 1)).s.ccnt ≠ (ρ m).s.ccnt := by
  rcases K.bs m with ⟨s0, s1, _, hs, _, _, _, ⟨k, rfl⟩, he, _⟩ | he
  · rw [he] at h ⊢; exact tr_q K.f5 hs (K.tr m hm) h hn
  · rw [he] at h; exact absurd h hn

theorem roundS {m : Nat} (hm : n ≤ m) :
    ((ρ (m + 1)).s.rstage ≠ (ρ m).s.rstage → ((ρ m).s.rstage = 0 ∧ (ρ (m + 1)).s.rstage = 1 ∧
        (ρ (m + 1)).s.r0 = (ρ m).s.cnt ∧ (ρ (m + 1)).s.rc0 = (ρ m).s.ccnt) ∨
      ((ρ m).s.rstage = 1 ∧ (ρ (m + 1)).s.rstage = 2) ∨ (ρ (m + 1)).s.rstage = 0) ∧
    ((ρ m).s.rstage ≠ 0 → (ρ (m + 1)).s.r0 = (ρ m).s.r0 ∧ (ρ (m + 1)).s.rc0 = (ρ m).s.rc0 ∧
      (∀ c, (ρ m).s.rbuf c → (ρ (m + 1)).s.rbuf c) ∧ (∀ t, (ρ m).s.rack t → (ρ (m + 1)).s.rack t)) := by
  rcases K.bs m with ⟨s0, s1, _, hs, _, _, _, ⟨k, rfl⟩, he, _⟩ | he
  · have h := tr_round K.f5 hs (K.tr m hm); rw [he]; exact h
  · rw [he]; exact ⟨fun h => absurd rfl h, fun _ => ⟨rfl, rfl, fun _ h => h, fun _ h => h⟩⟩

end MWCtx

end

end Binman
