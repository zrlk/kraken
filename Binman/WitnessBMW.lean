import Binman.WitnessB2
import Binman.AbortMW

/-!
# The hypotheses of the cycle argument on a run of the worker system (`WitnessBMW`)

A concrete infinite run of the system with one tracing worker (`nw = 1`, `fs = true`) that
satisfies every hypothesis of `BCtxMW`: the run of `WitnessB2` (one thread on one CPU, one object
`A` allocated, marked, evacuated and copied per cycle), with the collector's atomic trace step
replaced by the worker's field-by-field scan of `A`: claim (`wM`), read its one field (`wR`),
heal it (`wC`, a null field: nothing pushed), end the scan (`wE`, mark and dequeue). The final
round reads the collector's and the worker's counters (`rSW`) and ends with the worker idle
(`rE5W`). Each period has 22 steps; the base part of every state is a state of `WitnessB2`'s
period, so its per-step lemmas (`t0` ... `t18`) carry the invariant, and `tW` covers the scan.

Since `fs = true`, the base `tr` step is not available: every mark in the run is set by the
worker. `scan_open` records that a worker scan is open infinitely often.
-/

namespace Binman
namespace WitnessBMW

open Classical
open WitnessB2 (C A nx Com Ph t0 t1 t2 t3 t4 t6 t7 t8 t9 t10 t11 t12 t13 t14 t15 t16 t17 t18
  com_init ctx hs_of nt1 nc1 dis_all)

noncomputable section

def D : Design := { f4 := true, f5 := true, fs := true }

/-! ## The base steps of `WitnessB2`'s period under this design -/

theorem bs {k : Nat} (hk : k < 19) (h5 : k ≠ 5) {s : St} (K : Com s) (P : Ph k s) :
    ∃ l, Step C D s l (nx k s) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
      k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 := by omega
  · obtain ⟨_, _, hE, _, _, _, _⟩ := P
    exact ⟨_, Step.al s 0 0 (4 * s.nid + 4) (ctx K hE) (K.deep 0 0)
      ⟨fun h => by have := K.live _ h; omega,
       fun h => by have := K.ev (4 * s.nid + 4) h; omega⟩
      (fun u h => by simp [C] at h; omega)⟩
  · obtain ⟨hcp, _, hE, _, _, ⟨_, _, _, hco⟩, _⟩ := P
    exact ⟨_, Step.h1 s hcp (hs_of hE) hco⟩
  · obtain ⟨_, _, hE, _⟩ := P
    exact ⟨_, Step.ck s 0 (fun _ => False) (by decide) (K.parked 0) (by rw [K.cpu]; decide)
      (K.pc 0 false) (K.pc 0 true) (by have := hE.1; omega) (K.deep 0)
      (fun u _ _ => ⟨K.pc u false, K.pc u true⟩)⟩
  · obtain ⟨hcp, _, hE, _⟩ := P
    exact ⟨_, Step.h1c s hcp (hs_of hE)⟩
  · exact ⟨_, Step.fl s 0 (by decide)⟩
  · exact absurd rfl h5
  · obtain ⟨hcp, hr0, _⟩ := P
    exact ⟨_, Step.rS s hcp hr0⟩
  · obtain ⟨_, hr, _, hbq, _⟩ := P
    exact ⟨_, Step.rB5 s 0 rfl hr (by decide) (hbq.1 0)⟩
  · obtain ⟨_, hr, hE, hbq, _, _, _, hrb⟩ := P
    exact ⟨_, Step.rQ5 s rfl hr (fun c hc => by rw [nc1 hc]; exact hrb) hbq.2
      (fun t ht => by rw [nt1 ht]; exact ⟨hE.1, K.deep 0⟩)⟩
  · obtain ⟨_, hr, _⟩ := P
    exact ⟨_, Step.rA5 s 0 rfl hr (by decide) (.inr ⟨K.pc 0 false, K.pc 0 true⟩)⟩
  · obtain ⟨_, hr, _, _, _, hc0, hcc, hrk⟩ := P
    exact ⟨_, Step.rE5 s rfl hr (fun t ht => by rw [nt1 ht]; exact hrk)
      (fun c hc => by rw [nc1 hc]; exact hc0) hcc K.sc⟩
  · obtain ⟨_, _, hE, _⟩ := P
    exact ⟨_, Step.nul s 0 false 0 (ctx K hE) (K.deep 0 0)⟩
  · obtain ⟨hcp, _, _, _, ⟨_, _, _, hy, _⟩, _⟩ := P
    exact ⟨_, Step.ch s (fun r => r = A s) hcp (fun r _ => hy r)
      (fun r hr u => by
        have : r = 4 * s.nid := hr
        show 2 * u + 1 ≠ r; omega)⟩
  · obtain ⟨hcp, _, hE, _⟩ := P
    exact ⟨_, Step.h3 s hcp (hs_of hE)⟩
  · obtain ⟨_, _, hE, _⟩ := P
    exact ⟨_, Step.ck s 0 (fun _ => False) (by decide) (K.parked 0) (by rw [K.cpu]; decide)
      (K.pc 0 false) (K.pc 0 true) (by have := hE.1; omega) (K.deep 0)
      (fun u _ _ => ⟨K.pc u false, K.pc u true⟩)⟩
  · obtain ⟨hcp, _, hE, _⟩ := P
    exact ⟨_, Step.h3c s hcp (hs_of hE)⟩
  · obtain ⟨hcp, _, _, _, _, ⟨hl, hevs, hmA, _⟩, hrs, hco⟩ := P
    exact ⟨_, Step.cpy s (A s) (A s + 2) hcp ((hevs (A s)).2 rfl) hmA (hrs _) (hco _)
      ⟨fun h => by have := hl _ h; omega, fun h => by have := (hevs (A s + 2)).1 h; omega⟩
      (fun u h => by simp [C, A] at h; omega)⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, hco⟩ := P
    exact ⟨_, Step.ins s (A s) (A s + 2) (by rw [hco]; simp)⟩
  · obtain ⟨hcp, _, _, _, _, hevs, _, _, hmv, hco⟩ := P
    exact ⟨_, Step.rd s hcp (fun x hx _ h => by
      rw [show x = A s from (hevs x).1 hx, hmv] at h; cases h) hco⟩

/-- The scan-state, counter and round fields a base step must keep (`Plain`, the counters). -/
def Frm (s s' : St) : Prop :=
  s'.sc = s.sc ∧ s'.sd = s.sd ∧ s'.cr = s.cr ∧ s'.ccnt = s.ccnt ∧ s'.rc0 = s.rc0

theorem ack_frm (s : St) (c : Nat) : Frm s (ackSt C s c) := by
  unfold ackSt; split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem ck_frm (s : St) (t : Nat) (Dp : Nat → Prop) : Frm s (ckSt C s t Dp) :=
  let ⟨a, b, c, d, e⟩ := ack_frm s (s.cpu t); ⟨a, b, c, d, e⟩

theorem frm {k : Nat} (s : St) (hk : k < 19) (h5 : k ≠ 5) (h6 : k ≠ 6) : Frm s (nx k s) := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
      k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 := by omega
  all_goals first
    | exact absurd rfl h5
    | exact absurd rfl h6
    | exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    | exact ck_frm s 0 _
    | (show Frm s (if _ then _ else _); split <;> exact ⟨rfl, rfl, rfl, rfl, rfl⟩)

theorem nr {k : Nat} (s : St) (hk : k < 19) (h5 : k ≠ 5) (h6 : k ≠ 6) (h0 : s.rstage = 0) :
    (nx k s).rstage ≠ 1 := by
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
      k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨
      k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 := by omega
  all_goals first
    | exact absurd rfl h5
    | exact absurd rfl h6
    | (show s.rstage ≠ 1; omega)
    | (show (0 : Nat) ≠ 1; decide)
    | (show (2 : Nat) ≠ 1; decide)
    | (show (ackSt C s (s.cpu 0)).rstage ≠ 1; rw [ackSt_rstage]; omega)
    | (show (if _ then _ else _ : St).rstage ≠ 1; split <;> (show s.rstage ≠ 1; omega))

/-- A base step of `WitnessB2`'s period is a base step of the worker system. -/
theorem bstep {S : SW} {k : Nat} {l : Lbl} (hs : Step C D S.s l (nx k S.s))
    (hf : Frm S.s (nx k S.s))
    (hn : S.s.rstage = 0 → (nx k S.s).rstage ≠ 1)
    (ht : S.s.cp = .trace → (nx k S.s).cp = .trace ∧ ∀ x, S.s.q x → (nx k S.s).q x) :
    StepMW C D 1 S l { S with s := nx k S.s } :=
  StepMW.base S l (nx k S.s) S.cb hs
    ⟨hf.1, hf.2.1, hf.2.2.1, fun ⟨h0, h1⟩ => hn h0 h1, hf.2.2.2.2, ht⟩ (by rw [hf.2.2.2.1])

/-- The worker's scan of `A` in place of the trace step: `A` marked and dequeued. -/
theorem tW {s : St} (K : Com s) (P : Ph 5 s) :
    Com { s with mark := upd s.mark (A s) True, q := upd s.q (A s) False } ∧
      Ph 6 { s with mark := upd s.mark (A s) True, q := upd s.q (A s) False } := by
  obtain ⟨hcp, hr0, hE, hev, hb, hq, ⟨hl, hu, _, hco⟩, hy, _⟩ := P
  refine ⟨⟨K.pc, K.deep, K.parked, K.cpu, K.cl, K.sc, K.slot, K.live, K.ev, K.cop, K.rs, K.buf⟩,
    hcp, hr0, hE, ⟨hb, fun a ha => ?_⟩, hl, hu, hco, hy,
    by show upd s.mark (A s) True (A s); simp [upd], hev⟩
  by_cases hax : a = A s
  · subst hax; simp [upd] at ha
  · exact hax ((hq a).1 (by simpa [upd, hax] using ha))

/-! ## The run -/

/-- The `k`-th step of a period of 22. -/
def nw (k : Nat) (S : SW) : SW :=
  match k with
  | 0 => { S with s := nx 0 S.s }
  | 1 => { S with s := nx 1 S.s }
  | 2 => { S with s := nx 2 S.s }
  | 3 => { S with s := nx 3 S.s }
  | 4 => { S with s := nx 4 S.s }
  | 5 => { S with
      ws := upd S.ws 0 ({ S.view 0 with sc := some (A S.s), sd := fun _ => False } : St).getW }
  | 6 => { S with ws := upd S.ws 0 ({ S.view 0 with cr := some (0, S.s.fld (A S.s) 0) } : St).getW }
  | 7 => { S with ws := upd S.ws 0 ⟨(S.ws 0).sc, upd (S.ws 0).sd 0 True, none⟩ }
  | 8 => { S with
      s := { S.s with mark := upd S.s.mark (A S.s) True, q := upd S.s.q (A S.s) False }
      ws := upd S.ws 0 (wESt (S.view 0) (A S.s)).getW }
  | 9 => { S with
      s := { S.s with rstage := 1, r0 := S.s.cnt, rc0 := S.s.ccnt,
                      rack := fun _ => False, rbuf := fun _ => False }
      cb0 := S.cb
      wr0 := S.wc }
  | 10 => { S with s := nx 7 S.s }
  | 11 => { S with s := nx 8 S.s }
  | 12 => { S with s := nx 9 S.s }
  | 13 => { S with s := { S.s with cp := .ended, rstage := 0 } }
  | 14 => { S with s := nx 11 S.s }
  | 15 => { S with s := nx 12 S.s }
  | 16 => { S with s := nx 13 S.s }
  | 17 => { S with s := nx 14 S.s }
  | 18 => { S with s := nx 15 S.s }
  | 19 => { S with s := nx 16 S.s }
  | 20 => { S with s := nx 17 S.s }
  | _ => { S with s := nx 18 S.s }

def ρ : Nat → SW
  | 0 => initMW
  | n + 1 => nw (n % 22) (ρ n)

/-- The position in `WitnessB2`'s period of the base part at position `k`. -/
def ph : Nat → Nat
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 5 | 6 => 5 | 7 => 5 | 8 => 5 | 9 => 6
  | 10 => 7 | 11 => 8 | 12 => 9 | 13 => 10 | 14 => 11 | 15 => 12 | 16 => 13 | 17 => 14
  | 18 => 15 | 19 => 16 | 20 => 17 | _ => 18

/-- The worker's scan state at position `k`. -/
def WS (k : Nat) (S : SW) : Prop :=
  match k with
  | 6 => (S.ws 0).sc = some (A S.s) ∧ ¬ (S.ws 0).sd 0 ∧ (S.ws 0).cr = none
  | 7 => (S.ws 0).sc = some (A S.s) ∧ (S.ws 0).cr = some (0, S.s.fld (A S.s) 0)
  | 8 => (S.ws 0).sc = some (A S.s) ∧ (S.ws 0).sd 0 ∧ (S.ws 0).cr = none
  | _ => (S.ws 0).sc = none ∧ (S.ws 0).cr = none

/-- What holds at position `k`: `WitnessB2`'s invariant of the base part, the scan state, and
the counters read at the round's start during the round. -/
def IW (k : Nat) (S : SW) : Prop :=
  Com S.s ∧ Ph (ph k) S.s ∧ WS k S ∧ (10 ≤ k → k ≤ 13 → S.cb = S.cb0 ∧ S.wc = S.wr0)

theorem iw0 : IW 0 initMW :=
  ⟨com_init, ⟨rfl, rfl, ⟨rfl, rfl⟩, rfl, rfl, ⟨fun _ _ h => h, fun _ h => h⟩, fun _ => rfl⟩,
    ⟨rfl, rfl⟩,
    fun h _ => absurd h (by decide)⟩

variable {S : SW}

theorem s0 (h : IW 0 S) : IW 1 (nw 0 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t0 K P).1, (t0 K P).2, W, fun h1 h2 => absurd h1 (by decide)⟩

theorem s1 (h : IW 1 S) : IW 2 (nw 1 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t1 K P).1, (t1 K P).2, W, fun h1 h2 => absurd h1 (by decide)⟩

theorem s2 (h : IW 2 S) : IW 3 (nw 2 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t2 K P).1, (t2 K P).2, W, fun h1 h2 => absurd h1 (by decide)⟩

theorem s3 (h : IW 3 S) : IW 4 (nw 3 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t3 K P).1, (t3 K P).2, W, fun h1 h2 => absurd h1 (by decide)⟩

theorem s4 (h : IW 4 S) : IW 5 (nw 4 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t4 K P).1, (t4 K P).2, W, fun h1 h2 => absurd h1 (by decide)⟩

theorem s5 (h : IW 5 S) : IW 6 (nw 5 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨K, P, ⟨by simp [nw, upd, St.getW, SW.view, St.setW],
    by simp [nw, upd, St.getW, SW.view, St.setW],
    by simpa [nw, upd, St.getW, SW.view, St.setW] using W.2⟩,
    fun h1 h2 => absurd h1 (by decide)⟩

theorem s6 (h : IW 6 S) : IW 7 (nw 6 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨K, P, ⟨by simpa [nw, upd, St.getW, SW.view, St.setW] using W.1,
    by simp [nw, upd, St.getW, SW.view, St.setW]⟩,
    fun h1 h2 => absurd h1 (by decide)⟩

theorem s7 (h : IW 7 S) : IW 8 (nw 7 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨K, P, ⟨by simpa [nw, upd, St.getW, SW.view, St.setW] using W.1, by simp [nw], by simp [nw]⟩,
    fun h1 h2 => absurd h1 (by decide)⟩

theorem s8 (h : IW 8 S) : IW 9 (nw 8 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(tW K P).1, (tW K P).2, ⟨by simp [nw, upd, St.getW, SW.view, St.setW, wESt],
    by simpa [nw, upd, St.getW, SW.view, St.setW, wESt] using W.2.2⟩,
    fun h1 h2 => absurd h1 (by decide)⟩

theorem s9 (h : IW 9 S) : IW 10 (nw 9 S) :=
  let ⟨K, P, W, _⟩ := h
  ⟨(t6 K P).1, (t6 K P).2, W, fun _ _ => ⟨rfl, rfl⟩⟩

theorem s10 (h : IW 10 S) : IW 11 (nw 10 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t7 K P).1, (t7 K P).2, W, fun _ _ => Cb (by decide) (by decide)⟩

theorem s11 (h : IW 11 S) : IW 12 (nw 11 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t8 K P).1, (t8 K P).2, W, fun _ _ => Cb (by decide) (by decide)⟩

theorem s12 (h : IW 12 S) : IW 13 (nw 12 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t9 K P).1, (t9 K P).2, W, fun _ _ => Cb (by decide) (by decide)⟩

theorem s13 (h : IW 13 S) : IW 14 (nw 13 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t10 K P).1, (t10 K P).2, W, fun h1 h2 => absurd h2 (by decide)⟩

theorem s14 (h : IW 14 S) : IW 15 (nw 14 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t11 K P).1, (t11 K P).2, W, fun h1 h2 => absurd h2 (by decide)⟩

theorem s15 (h : IW 15 S) : IW 16 (nw 15 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t12 K P).1, (t12 K P).2, W, fun h1 h2 => absurd h2 (by decide)⟩

theorem s16 (h : IW 16 S) : IW 17 (nw 16 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t13 K P).1, (t13 K P).2, W, fun h1 h2 => absurd h2 (by decide)⟩

theorem s17 (h : IW 17 S) : IW 18 (nw 17 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t14 K P).1, (t14 K P).2, W, fun h1 h2 => absurd h2 (by decide)⟩

theorem s18 (h : IW 18 S) : IW 19 (nw 18 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t15 K P).1, (t15 K P).2, W, fun h1 h2 => absurd h2 (by decide)⟩

theorem s19 (h : IW 19 S) : IW 20 (nw 19 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t16 K P).1, (t16 K P).2, W, fun h1 h2 => absurd h2 (by decide)⟩

theorem s20 (h : IW 20 S) : IW 21 (nw 20 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t17 K P).1, (t17 K P).2, W, fun h1 h2 => absurd h2 (by decide)⟩

theorem s21 (h : IW 21 S) : IW 0 (nw 21 S) :=
  let ⟨K, P, W, Cb⟩ := h
  ⟨(t18 K P).1, (t18 K P).2, W, fun h1 h2 => absurd h1 (by decide)⟩

theorem w0 (h : IW 0 S) : ∃ l, StepMW C D 1 S l (nw 0 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  obtain ⟨l, hs⟩ := bs (k := 0) (by decide) (by decide) K P
  exact ⟨l, bstep hs (frm _ (by decide) (by decide) (by decide))
    (fun h0 => nr _ (by decide) (by decide) (by decide) h0) (fun hc => by rw [P.1] at hc; cases hc)⟩

theorem w1 (h : IW 1 S) : ∃ l, StepMW C D 1 S l (nw 1 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  obtain ⟨l, hs⟩ := bs (k := 1) (by decide) (by decide) K P
  exact ⟨l, bstep hs (frm _ (by decide) (by decide) (by decide))
    (fun h0 => nr _ (by decide) (by decide) (by decide) h0) (fun hc => by rw [P.1] at hc; cases hc)⟩

theorem w2 (h : IW 2 S) : ∃ l, StepMW C D 1 S l (nw 2 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  obtain ⟨l, hs⟩ := bs (k := 2) (by decide) (by decide) K P
  exact ⟨l, bstep hs (frm _ (by decide) (by decide) (by decide))
    (fun h0 => nr _ (by decide) (by decide) (by decide) h0) (fun hc => by rw [P.1] at hc; cases hc)⟩

theorem w3 (h : IW 3 S) : ∃ l, StepMW C D 1 S l (nw 3 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  obtain ⟨l, hs⟩ := bs (k := 3) (by decide) (by decide) K P
  exact ⟨l, bstep hs (frm _ (by decide) (by decide) (by decide))
    (fun h0 => nr _ (by decide) (by decide) (by decide) h0) (fun hc => by rw [P.1] at hc; cases hc)⟩

theorem w4 (h : IW 4 S) : ∃ l, StepMW C D 1 S l (nw 4 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  obtain ⟨l, hs⟩ := bs (k := 4) (by decide) (by decide) K P
  exact ⟨l, bstep hs (frm _ (by decide) (by decide) (by decide))
    (fun h0 => nr _ (by decide) (by decide) (by decide) h0) (fun _ => ⟨P.1, fun _ hx => Or.inl hx⟩)⟩

theorem w5 (h : IW 5 S) : ∃ l, StepMW C D 1 S l (nw 5 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  have hm : ¬ S.s.mark (A S.s) := P.2.2.2.2.2.2.2.2 (A S.s)
  have hst := StepMW.wM (C := C) (D := D) (nw := 1) S 0 (A S.s) (by decide) rfl P.1
    ((P.2.2.2.2.2.1 (A S.s)).2 rfl) W.1
    (fun w' hw' => by rw [Nat.lt_one_iff.mp hw', W.1]; simp)
  rw [if_neg hm] at hst
  exact ⟨_, hst⟩

theorem w6 (h : IW 6 S) : ∃ l, StepMW C D 1 S l (nw 6 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  exact ⟨_, StepMW.wR (C := C) (D := D) (nw := 1) S 0 (A S.s) 0 (by decide) rfl W.1 (by decide)
    W.2.1 W.2.2⟩

theorem w7 (h : IW 7 S) : ∃ l, StepMW C D 1 S l (nw 7 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  have hf : S.s.fld (A S.s) 0 = .null := P.2.2.2.2.2.2.1.2.2.1 0
  have hcr : (S.ws 0).cr = some (0, .null) := by rw [W.2, hf]
  have hst := StepMW.wC (C := C) (D := D) (nw := 1) S 0 (A S.s) 0 .null (by decide) rfl W.1 hcr
  have hc1 : ¬ (Ref.good (S.view 0).ep .null = false ∧ (S.view 0).fld (A S.s) 0 = .null) := by
    simp [Ref.good]
  have hc2 : ¬ (Ref.good S.s.ep .null = false ∧ S.s.fld (A S.s) 0 = .null) := by simp [Ref.good]
  unfold scC at hst
  rw [if_neg hc1, if_neg hc2] at hst
  exact ⟨_, hst⟩

theorem w8 (h : IW 8 S) : ∃ l, StepMW C D 1 S l (nw 8 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  exact ⟨_, StepMW.wE (C := C) (D := D) (nw := 1) S 0 (A S.s) (by decide) rfl W.1
    (fun f hf => by rw [Nat.lt_one_iff.mp hf]; exact W.2.1) W.2.2⟩

theorem w9 (h : IW 9 S) : ∃ l, StepMW C D 1 S l (nw 9 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  exact ⟨_, StepMW.rSW (C := C) (D := D) (nw := 1) S P.1 P.2.1⟩

theorem w10 (h : IW 10 S) : ∃ l, StepMW C D 1 S l (nw 10 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  obtain ⟨l, hs⟩ := bs (k := 7) (by decide) (by decide) K P
  exact ⟨l, bstep hs (frm _ (by decide) (by decide) (by decide))
    (fun h0 => nr _ (by decide) (by decide) (by decide) h0) (fun _ => ⟨P.1, fun _ hx => hx⟩)⟩

theorem w11 (h : IW 11 S) : ∃ l, StepMW C D 1 S l (nw 11 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  obtain ⟨l, hs⟩ := bs (k := 8) (by decide) (by decide) K P
  exact ⟨l, bstep hs (frm _ (by decide) (by decide) (by decide))
    (fun h0 => nr _ (by decide) (by decide) (by decide) h0) (fun _ => ⟨P.1, fun _ hx => hx⟩)⟩

theorem w12 (h : IW 12 S) : ∃ l, StepMW C D 1 S l (nw 12 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  obtain ⟨l, hs⟩ := bs (k := 9) (by decide) (by decide) K P
  exact ⟨l, bstep hs (frm _ (by decide) (by decide) (by decide))
    (fun h0 => nr _ (by decide) (by decide) (by decide) h0) (fun _ => ⟨P.1, fun _ hx => hx⟩)⟩

theorem w13 (h : IW 13 S) : ∃ l, StepMW C D 1 S l (nw 13 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  have hc := Cb (by decide) (by decide)
  exact ⟨_, StepMW.rE5W (C := C) (D := D) (nw := 1) S rfl P.2.1
    (fun t ht => by rw [nt1 ht]; exact P.2.2.2.2.2.2.2)
    (fun c hc => by rw [nc1 hc]; exact P.2.2.2.2.2.1) hc.1
    (fun w hw => by rw [Nat.lt_one_iff.mp hw, hc.2])
    (fun w hw => by rw [Nat.lt_one_iff.mp hw]; exact W.1)⟩

theorem w14 (h : IW 14 S) : ∃ l, StepMW C D 1 S l (nw 14 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  obtain ⟨l, hs⟩ := bs (k := 11) (by decide) (by decide) K P
  exact ⟨l, bstep hs (frm _ (by decide) (by decide) (by decide))
    (fun h0 => nr _ (by decide) (by decide) (by decide) h0) (fun hc => by rw [P.1] at hc; cases hc)⟩

theorem w15 (h : IW 15 S) : ∃ l, StepMW C D 1 S l (nw 15 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  obtain ⟨l, hs⟩ := bs (k := 12) (by decide) (by decide) K P
  exact ⟨l, bstep hs (frm _ (by decide) (by decide) (by decide))
    (fun h0 => nr _ (by decide) (by decide) (by decide) h0) (fun hc => by rw [P.1] at hc; cases hc)⟩

theorem w16 (h : IW 16 S) : ∃ l, StepMW C D 1 S l (nw 16 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  obtain ⟨l, hs⟩ := bs (k := 13) (by decide) (by decide) K P
  exact ⟨l, bstep hs (frm _ (by decide) (by decide) (by decide))
    (fun h0 => nr _ (by decide) (by decide) (by decide) h0) (fun hc => by rw [P.1] at hc; cases hc)⟩

theorem w17 (h : IW 17 S) : ∃ l, StepMW C D 1 S l (nw 17 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  obtain ⟨l, hs⟩ := bs (k := 14) (by decide) (by decide) K P
  exact ⟨l, bstep hs (frm _ (by decide) (by decide) (by decide))
    (fun h0 => nr _ (by decide) (by decide) (by decide) h0) (fun hc => by rw [P.1] at hc; cases hc)⟩

theorem w18 (h : IW 18 S) : ∃ l, StepMW C D 1 S l (nw 18 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  obtain ⟨l, hs⟩ := bs (k := 15) (by decide) (by decide) K P
  exact ⟨l, bstep hs (frm _ (by decide) (by decide) (by decide))
    (fun h0 => nr _ (by decide) (by decide) (by decide) h0) (fun hc => by rw [P.1] at hc; cases hc)⟩

theorem w19 (h : IW 19 S) : ∃ l, StepMW C D 1 S l (nw 19 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  obtain ⟨l, hs⟩ := bs (k := 16) (by decide) (by decide) K P
  exact ⟨l, bstep hs (frm _ (by decide) (by decide) (by decide))
    (fun h0 => nr _ (by decide) (by decide) (by decide) h0) (fun hc => by rw [P.1] at hc; cases hc)⟩

theorem w20 (h : IW 20 S) : ∃ l, StepMW C D 1 S l (nw 20 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  obtain ⟨l, hs⟩ := bs (k := 17) (by decide) (by decide) K P
  exact ⟨l, bstep hs (frm _ (by decide) (by decide) (by decide))
    (fun h0 => nr _ (by decide) (by decide) (by decide) h0) (fun hc => by rw [P.1] at hc; cases hc)⟩

theorem w21 (h : IW 21 S) : ∃ l, StepMW C D 1 S l (nw 21 S) := by
  obtain ⟨K, P, W, Cb⟩ := h
  obtain ⟨l, hs⟩ := bs (k := 18) (by decide) (by decide) K P
  exact ⟨l, bstep hs (frm _ (by decide) (by decide) (by decide))
    (fun h0 => nr _ (by decide) (by decide) (by decide) h0) (fun hc => by rw [P.1] at hc; cases hc)⟩

theorem inv : ∀ n, IW (n % 22) (ρ n) := by
  intro n
  induction n with
  | zero => exact iw0
  | succ n ih =>
    show IW ((n + 1) % 22) (nw (n % 22) (ρ n))
    rw [Nat.add_mod]
    have hk : n % 22 < 22 := Nat.mod_lt _ (by decide)
    generalize n % 22 = k at hk ih ⊢
    generalize ρ n = S at ih ⊢
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 := by omega
    · exact s0 ih
    · exact s1 ih
    · exact s2 ih
    · exact s3 ih
    · exact s4 ih
    · exact s5 ih
    · exact s6 ih
    · exact s7 ih
    · exact s8 ih
    · exact s9 ih
    · exact s10 ih
    · exact s11 ih
    · exact s12 ih
    · exact s13 ih
    · exact s14 ih
    · exact s15 ih
    · exact s16 ih
    · exact s17 ih
    · exact s18 ih
    · exact s19 ih
    · exact s20 ih
    · exact s21 ih

theorem iw {n k : Nat} (h : n % 22 = k) : IW k (ρ n) := h ▸ inv n

theorem com (n : Nat) : Com (ρ n).s := (inv n).1

theorem steps (n : Nat) : ∃ l, StepMW C D 1 (ρ n) l (ρ (n + 1)) := by
  show ∃ l, StepMW C D 1 (ρ n) l (nw (n % 22) (ρ n))
  have h := inv n
  have hk : n % 22 < 22 := Nat.mod_lt _ (by decide)
  generalize n % 22 = k at hk h ⊢
  generalize ρ n = S at h ⊢
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 := by omega
  · exact w0 h
  · exact w1 h
  · exact w2 h
  · exact w3 h
  · exact w4 h
  · exact w5 h
  · exact w6 h
  · exact w7 h
  · exact w8 h
  · exact w9 h
  · exact w10 h
  · exact w11 h
  · exact w12 h
  · exact w13 h
  · exact w14 h
  · exact w15 h
  · exact w16 h
  · exact w17 h
  · exact w18 h
  · exact w19 h
  · exact w20 h
  · exact w21 h

theorem run : RunMW C D 1 ρ := ⟨.init, steps⟩

/-! ## Fairness and the other hypotheses -/

theorem io22 {k : Nat} (hk : k < 22) {tk : Nat → Prop} (h : ∀ n, n % 22 = k → tk n) :
    InfOft tk :=
  fun N => ⟨22 * N + k, by omega, h _ (by omega)⟩

theorem dis_at22 {k : Nat} (hk : k < 22) {en : Nat → Prop} (h : ∀ n, n % 22 = k → ¬ en n)
    {tk : Nat → Prop} : WFair en tk :=
  wfair_of_inf_dis (io22 hk h)

theorem slowd (t : Nat) (h : Bool) {P : Pc} (hP : P ≠ .idle) {tk : Nat → Prop} :
    WFair (fun n => (ρ n).s.pc t h = P) tk :=
  dis_all fun n e => hP (by rw [← e, (com n).pc])

/-- **The hypotheses of the cycle argument hold on a run of the worker system.** -/
theorem bctx : BCtxMW C D 1 ρ := by
  refine ⟨rfl, rfl, rfl, by decide, run,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  -- MFairMW
  · intro t h a f j sr x e o; exact slowd t h (by simp)
  · intro t h a f j sr v w; exact slowd t h (by simp)
  · intro t i _; exact dis_all fun n => (com n).deep t i
  · intro t _; exact dis_all fun n h => (com n).parked t h.1
  · intro c _ _
    exact io22 (k := 4) (by decide) fun n h => (iw (n := n + 1) (k := 5) (by omega)).2.1.2.2.2.2.1 c
  · intro _; exact io22 (k := 9) (by decide) fun n h =>
      (iw (n := n + 1) (k := 10) (by omega)).2.1.2.1
  · intro c hc _
    rw [nc1 hc]
    exact io22 (k := 10) (by decide) fun n h =>
      (iw (n := n + 1) (k := 11) (by omega)).2.1.2.2.2.2.2.2.2
  · intro _; exact io22 (k := 11) (by decide) fun n h =>
      (iw (n := n + 1) (k := 12) (by omega)).2.1.2.1
  · intro t ht _
    rw [nt1 ht]
    exact io22 (k := 12) (by decide) fun n h =>
      (iw (n := n + 1) (k := 13) (by omega)).2.1.2.2.2.2.2.2.2
  · intro _; exact io22 (k := 13) (by decide) fun n h =>
      (iw (n := n + 1) (k := 14) (by omega)).2.1.1
  · exact dis_at22 (k := 0) (by decide) fun n h hf => by
      have := (iw h).2.1.2.1; have := hf.1; omega
  · intro x; exact dis_at22 (k := 0) (by decide) fun n h hen => by
      rw [(iw h).2.1.1] at hen; exact absurd hen.1 (by simp)
  · intro w x hw
    rw [Nat.lt_one_iff.mp hw]
    exact dis_at22 (k := 0) (by decide) fun n h hen => by
      rw [(iw h).2.2.1.1] at hen; exact absurd hen.1 (by simp)
  · intro w hw
    rw [Nat.lt_one_iff.mp hw]
    exact dis_at22 (k := 0) (by decide) fun n h hen => hen (iw h).2.2.1.2
  · intro w x hw
    rw [Nat.lt_one_iff.mp hw]
    exact dis_at22 (k := 0) (by decide) fun n h hen => by
      rw [(iw h).2.2.1.1] at hen; exact absurd hen.1 (by simp)
  -- AbandonMW
  · intro n h0 h1
    have P0 := inv n
    have P1 := inv (n + 1)
    rw [Nat.add_mod] at P1
    have hk : n % 22 < 22 := Nat.mod_lt _ (by decide)
    generalize n % 22 = k at hk P0 P1
    obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl :
        k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
      k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 ∨
      k = 16 ∨ k = 17 ∨ k = 18 ∨ k = 19 ∨ k = 20 ∨ k = 21 := by omega
    all_goals simp only [Nat.reduceAdd, Nat.reduceMod] at P1
    all_goals first
      | exact absurd P0.2.1.2.1 h0
      | exact .inl P1.2.1.1
      | (have := P1.2.1.2.1; omega)
  -- HFair
  · intro t h a f j sr x e o; exact slowd t h (by simp)
  · intro t h a f j sr v w; exact slowd t h (by simp)
  · intro t i _; exact dis_all fun n => (com n).deep t i
  · intro t ht _
    rw [nt1 ht]
    exact io22 (k := 2) (by decide) fun n h => (iw (n := n + 1) (k := 3) (by omega)).2.1.2.2.1.1
  · intro c hc
    exact dis_all fun n ⟨_, h⟩ => h 0 (by decide) ((com n).parked 0) (by rw [(com n).cpu, nc1 hc])
  · intro _; exact io22 (k := 3) (by decide) fun n h => (iw (n := n + 1) (k := 4) (by omega)).2.1.1
  · intro _; exact io22 (k := 18) (by decide) fun n h =>
      (iw (n := n + 1) (k := 19) (by omega)).2.1.1
  -- CFair
  · intro x; exact dis_at22 (k := 0) (by decide) fun n h hen => by
      rw [(iw h).2.1.1] at hen; exact absurd hen.1 (by simp)
  · intro x b; exact dis_at22 (k := 0) (by decide) fun n h hen => by
      rw [(iw h).2.1.2.2.2.2.2.2 x] at hen; cases hen
  · intro _; exact io22 (k := 21) (by decide) fun n h => (iw (n := n + 1) (k := 0) (by omega)).2.1.1
  -- choose, H3, H1
  · intro _; exact io22 (k := 15) (by decide) fun n h =>
      (iw (n := n + 1) (k := 16) (by omega)).2.1.1
  · intro _; exact io22 (k := 16) (by decide) fun n h =>
      (iw (n := n + 1) (k := 17) (by omega)).2.1.1
  · intro _; exact io22 (k := 1) (by decide) fun n h => (iw (n := n + 1) (k := 2) (by omega)).2.1.1
  -- FPrio
  · intro n _ c
    exact ⟨n, Nat.le_refl _, fun m _ ⟨t, h, _, _, _, _, _, hn⟩ =>
      hn ⟨(com (m + 1)).pc t h, (com (m + 1)).parked t, by rw [(com (m + 1)).cpu, (com m).cpu]⟩⟩
  -- DFin
  · intro n t; exact ⟨0, fun i _ => (com n).deep t i⟩
  -- Room
  · intro m _
    exact ⟨4 * (ρ m).s.nid + 4, ⟨fun h => by have := (com m).live _ h; omega,
      fun h => by have := (com m).ev (4 * (ρ m).s.nid + 4) h; omega⟩,
      fun u h => by simp [C] at h; omega⟩
  -- CopyFin
  · intro n _
    refine ⟨4 * (ρ n).s.nid + 4, fun x hx => ⟨fun h => by have := (com n).ev x h.1; omega, ?_⟩⟩
    cases h : (ρ n).s.cop x with
    | none => rfl
    | some b => have := (com n).cop x b h; omega

/-- A worker scan is open infinitely often. -/
theorem scan_open (N : Nat) : ∃ n, N ≤ n ∧ ∃ x, ((ρ n).ws 0).sc = some x :=
  ⟨22 * N + 6, by omega, _, (iw (n := 22 * N + 6) (k := 6) (by omega)).2.2.1.1⟩

/-- `choose_followsMW` holds on this run. -/
theorem choose_follows_sat (n : Nat) :
    ∃ h m, n ≤ h ∧ h < m ∧ isH1 (ρ h).s (ρ (h + 1)).s ∧ (ρ m).s.cp = .ended ∧
      (∀ j, h < j → j ≤ m → inWin (ρ j).s) ∧ ∃ E, (ρ (m + 1)).s = chSt C (ρ m).s E :=
  choose_followsMW bctx n

/-- The run with the ghost of objects reachable since this cycle's H1. -/
def σ : Nat → SWH
  | 0 => ⟨initMW, Rch C init⟩
  | n + 1 => ⟨ρ (n + 1), fun a => (¬ isH1 (σ n).S.s (ρ (n + 1)).s ∧ (σ n).seen a) ∨
      Rch C (ρ (n + 1)).s a⟩

theorem σ_S : ∀ n, (σ n).S = ρ n
  | 0 => rfl
  | _ + 1 => rfl

theorem σ_step (n : Nat) : ∃ l, StepSWH C D 1 (σ n) l (σ (n + 1)) := by
  obtain ⟨l, h⟩ := steps n
  rw [← σ_S n] at h
  exact ⟨l, StepSWH.mk (σ n) l (ρ (n + 1)) h⟩

/-- `wake_or_abortMW` holds on this run. -/
theorem wake_or_abort_sat (n : Nat) :
    ∃ h m E, n ≤ h ∧ h < m ∧ isH1 (σ h).S.s (σ (h + 1)).S.s ∧
      (σ (m + 1)).S.s = chSt C (σ m).S.s E ∧
      ∀ b, (σ (m + 1)).S.s.avail C b ∨ E (C.reg b) ∨ (σ m).S.s.young (C.reg b) ∨
        ∃ a, C.reg a = C.reg b ∧ ∃ j, h < j ∧ j ≤ m ∧ Rch C (σ j).S.s a := by
  have hK : BCtxMW C D 1 (fun k => (σ k).S) := by
    have : (fun k => (σ k).S) = ρ := funext σ_S
    rw [this]; exact bctx
  exact wake_or_abortMW .init σ_step hK n

end

end WitnessBMW
end Binman
