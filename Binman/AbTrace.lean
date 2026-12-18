import Binman.TornLive

/-!
# Towards removing `TBL.ab`: the trace phase

Pieces of the argument that, during tracing, the second clause of TB-L (`TBL.ab`) is not needed:

* (a) `marked_good`: in a reachable state of the register system during tracing, a reachable
  marked object has no field that is not good (`BF`).
* (b) `bf_anti`, `bf_settle`, `bf_fixed_RG`: on a run of the register system during tracing the
  set `BF` of fields of live objects that are not good only shrinks; it starts finite, so it
  settles; after that a field in `BF` keeps its value (so a later slow-path read of it delivers
  what the base load would).
* (i) `stall`: a run of the register system that is fair (`MFairRG`) and meets the CPU clause of
  TB-L (`TBL.thr`) cannot stay in one base state during tracing for ever (whatever torn reads open
  and fail meanwhile): the collector's steps, the slow paths, heals, frontiers and the
  acknowledgements of the final round each take effect, and the round ends or fails.
-/

namespace Binman

open Classical

noncomputable section

variable {C : Cfg} {D : Design}

/-- (a) During tracing a reachable marked object has only good fields. -/
theorem marked_good (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SRG} (hR : ReachRG C D S)
    (htr : S.s.cp = .trace) {x : Nat} (hx : Rch C S.img x) (hm : S.s.mark x) (f : Nat) :
    ¬ BF S.s (x, f) := by
  intro hb
  have I := (InvRG.ofReach hf4 hf5 hR).1
  have hmk : isMark S.img.ep := I.ep.parity.1 (.inr (.inl htr))
  have hge := I.r.black hmk x hx hm f
  have hle := I.r.le.1 x f
  have hg := good_of hle hge
  have hb2 : (S.s.fld x f).good S.s.ep = false := hb.2
  exact absurd hg (by simp only [SRG.img, fillM]; rw [hb2]; simp)

/-- (pin) A slow-path verdict at a torn load during tracing is on a field in `BF`: the loading
context runs, so it is not parked, and during tracing every thread that is not parked has the
current mask (`EpInv.hs`, the handshake invariant of the base model, kept by every step, so in
particular through `res` and `ck`); the source slot is not deep, so it names a live object
(`slot_cur`). -/
theorem slow_bf (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SRG} (hR : ReachRG C D S)
    (htr : S.s.cp = .trace) {t : Nat} {h : Bool} {i a e o f : Nat} (hu : S.rg t = none)
    (hc : S.s.ctxOK C t h) (hd : ¬ S.s.deep t i) (hs : S.s.slot t i = .ptr a e o)
    (hv : (S.s.fld a f).good (S.s.seen t) = false) : BF S.s (a, f) := by
  have I := (InvRG.ofReach hf4 hf5 hR).1
  have hr' : S.img.runs C t := hc.1
  have hs' : S.img.slot t i = .ptr a e o := by
    show fS S.rg S.s.slot t i = _; rw [fS_none hu]; exact hs
  have hcur := slot_cur I.ep I.r hr' hd hs'
  have hseen : S.s.seen t = S.s.ep := (I.ep.hs (.inl htr)).1 t hc.1.1 hc.1.2.1
  refine ⟨hcur.1, ?_⟩
  rw [← hseen]; exact hv

/-- (pin) The CPU clause of TB-L (`TBL.thr`) gives each thread infinitely many points with no open
window. -/
theorem thr_free {ρ : Nat → SRG}
    (hthr : ∀ u, InfOft (fun n => ∀ t, (ρ n).s.cpu t = (ρ n).s.cpu u → (ρ n).rg t = none)) (t : Nat) :
    InfOft (fun n => (ρ n).rg t = none) := fun B =>
  let ⟨m, hm, h⟩ := hthr t B; ⟨m, hm, h t rfl⟩

/-- (pin) For every `T` there is an index by which every window open at `T` has closed: each thread
`t < C.nt` (the only threads that can hold a window, `RegOK`) has a point in `[T, T']` with no
open window. -/
theorem win_close {ρ : Nat → SRG} (hfr : ∀ t, InfOft (fun n => (ρ n).rg t = none)) (T : Nat) :
    ∃ T', T ≤ T' ∧ ∀ t, t < C.nt → ∃ m, T ≤ m ∧ m ≤ T' ∧ (ρ m).rg t = none := by
  suffices H : ∀ k, ∃ T', T ≤ T' ∧ ∀ t, t < k → ∃ m, T ≤ m ∧ m ≤ T' ∧ (ρ m).rg t = none from H _
  intro k
  induction k with
  | zero => exact ⟨T, Nat.le_refl _, fun _ h => absurd h (Nat.not_lt_zero _)⟩
  | succ k ih =>
    obtain ⟨T', hT, hk⟩ := ih
    obtain ⟨m, hm, hn⟩ := hfr k T
    refine ⟨max T' m, by omega, fun t ht => ?_⟩
    by_cases he : t = k
    · subst he; exact ⟨m, hm, by omega, hn⟩
    · obtain ⟨m', h1, h2, h3⟩ := hk t (by omega); exact ⟨m', h1, by omega, h3⟩

variable (C) in
/-- (pin) The index after which every window open at `T` has closed. -/
def wclose {ρ : Nat → SRG} (hfr : ∀ t, InfOft (fun n => (ρ n).rg t = none)) (T : Nat) : Nat :=
  Classical.choose (win_close (C := C) hfr T)

theorem wclose_spec {ρ : Nat → SRG} (hfr : ∀ t, InfOft (fun n => (ρ n).rg t = none)) (T : Nat) :
    T ≤ wclose C hfr T ∧ ∀ t, t < C.nt → ∃ m, T ≤ m ∧ m ≤ wclose C hfr T ∧ (ρ m).rg t = none :=
  Classical.choose_spec (win_close (C := C) hfr T)

section run

variable {ρ : Nat → SRG} (hr : RunRG C D ρ)
include hr

/-- (b) During tracing `BF` only shrinks along a run of the register system. -/
theorem bf_anti (hf4 : D.f4 = true) (hf5 : D.f5 = true) {m : Nat} (htr : (ρ m).s.cp = .trace)
    {p : Nat × Nat} (h : BF (ρ (m + 1)).s p) : BF (ρ m).s p := by
  obtain ⟨l, hs⟩ := hr.2 m
  rcases StepRG.cls (hr.R m) hs with ⟨l', hst⟩ | ⟨heq, _⟩ | ⟨_, _, _, _, _, he⟩
  · have hR := (hr.reach m).imgReach
    have htr' : (ρ m).img.cp = .trace := htr
    have hep : (ρ (m + 1)).img.ep = (ρ m).img.ep := (tr_cp hst htr').2
    obtain ⟨hl, hb⟩ := h
    have hb' : ((ρ (m + 1)).img.fld p.1 p.2).good (ρ m).img.ep = false := by rw [← hep]; exact hb
    have hlm : (ρ m).img.live p.1 := Classical.byContradiction fun hn => by
      have := (tr_newlive hf4 hf5 hst htr' hR hn hl).2 p.2
      rw [this] at hb'; exact absurd hb' (by simp [Ref.good])
    have heq : (ρ (m + 1)).img.fld p.1 p.2 = (ρ m).img.fld p.1 p.2 :=
      Classical.byContradiction fun hne => by
        have := tr_fw hf4 hf5 hst htr' hR hne; rw [this] at hb'; exact absurd hb' (by simp)
    refine ⟨hlm, ?_⟩
    show ((ρ m).img.fld p.1 p.2).good (ρ m).img.ep = false
    rw [← heq]; exact hb'
  · have h' : BF (ρ (m + 1)).img p := h
    rw [heq] at h'; exact h'
  · rw [he] at h; exact h

/-- (b) During tracing `BF` settles: it starts finite and only shrinks. -/
theorem bf_settle (hf4 : D.f4 = true) (hf5 : D.f5 = true) {n : Nat}
    (htr : ∀ m, n ≤ m → (ρ m).s.cp = .trace) :
    ∃ T, n ≤ T ∧ ∀ m, T ≤ m → ∀ p, BF (ρ m).s p → BF (ρ (m + 1)).s p := by
  obtain ⟨N, hN⟩ := live_bnd (hr.reach n).imgReach
  have hS := (InvRG.ofReach hf4 hf5 (hr.reach n)).2.1
  obtain ⟨T, hT, _, h⟩ := settle (S := fun m p => BF (ρ m).s p) (b := n)
    (fun m hm p hp => bf_anti hr hf4 hf5 (htr m hm) hp) (pairs N C.nf)
    (fun p hp => mem_pairs (Classical.byContradiction fun hx => hN p.1 (by omega) hp.1)
      (Classical.byContradiction fun hf => by
        have h0 : (ρ n).s.fld p.1 p.2 = .null := hS.fnull p.1 p.2 (by omega)
        have hb : ((ρ n).s.fld p.1 p.2).good (ρ n).s.ep = false := hp.2
        rw [h0] at hb; exact absurd hb (by simp [Ref.good]))) n
  exact ⟨T, hT, h⟩

/-- (b) After `BF` has settled, a field in it keeps its value. -/
theorem bf_fixed_RG (hf4 : D.f4 = true) (hf5 : D.f5 = true) {m : Nat} (htr : (ρ m).s.cp = .trace)
    (hset : ∀ p, BF (ρ m).s p → BF (ρ (m + 1)).s p) {a f : Nat} (hb : BF (ρ m).s (a, f)) :
    (ρ (m + 1)).s.fld a f = (ρ m).s.fld a f := by
  refine Classical.byContradiction fun hne => ?_
  obtain ⟨l, hs⟩ := hr.2 m
  rcases StepRG.cls (hr.R m) hs with ⟨l', hst⟩ | ⟨heq, _⟩ | ⟨_, _, _, _, _, he⟩
  · have htr' : (ρ m).img.cp = .trace := htr
    have hg := tr_fw hf4 hf5 hst htr' (hr.reach m).imgReach (a := a) (f := f) hne
    have hep : (ρ (m + 1)).img.ep = (ρ m).img.ep := (tr_cp hst htr').2
    have hb1 := (hset _ hb).2
    have hb1' : ((ρ (m + 1)).img.fld a f).good (ρ m).img.ep = false := by rw [← hep]; exact hb1
    rw [hg] at hb1'; exact absurd hb1' (by simp)
  · exact hne (by have := congrArg (fun s => s.fld a f) heq; exact this)
  · exact hne (by rw [he])

/-- (i) A fair run of the register system that meets the CPU clause of TB-L does not stay in one
base state during tracing for ever. -/
theorem stall (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = false) (F : MFairRG C D ρ)
    (hthr : ∀ u, InfOft (fun n => ∀ t, (ρ n).s.cpu t = (ρ n).s.cpu u → (ρ n).rg t = none))
    {N : Nat} (hc : ∀ m, N ≤ m → (ρ m).s = (ρ N).s) (htr : (ρ N).s.cp = .trace) : False := by
  -- strongly fair actions are enabled infinitely often, at the points `thr` gives where the
  -- thread has no open window, not continuously
  have hfr : ∀ t, InfOft (fun n => (ρ n).rg t = none) := thr_free hthr
  have wf : ∀ {E P : St → Prop}, WFair (fun n => E (ρ n).s) (fun n => P (ρ (n + 1)).s) →
      E (ρ N).s → P (ρ N).s := fun {E P} hw he => by
    obtain ⟨m, hm, hp⟩ := hw ⟨N, fun m hm => by show E (ρ m).s; rw [hc m hm]; exact he⟩ N
    have hp' : P (ρ (m + 1)).s := hp
    rwa [hc (m + 1) (by omega)] at hp'
  have sf : ∀ {en : Nat → Prop} {P : St → Prop}, SFair en (fun n => P (ρ (n + 1)).s) →
      InfOft en → P (ρ N).s := fun {en P} hs hie => by
    obtain ⟨m, hm, hp⟩ := hs hie N
    have hp' : P (ρ (m + 1)).s := hp
    rwa [hc (m + 1) (by omega)] at hp'
  have I := (InvRG.ofReach hf4 hf5 (hr.reach N)).1
  have hsc : (ρ N).s.sc = none := (sc_none hfs (hr.reach N).imgReach : (ρ N).img.sc = none)
  -- the queue is empty
  have hq : ∀ x, ¬ (ρ N).s.q x := by
    intro x hx
    obtain ⟨m, hm, he⟩ := F.tr x ⟨N, fun m hm => by
      show (ρ m).s.cp = .trace ∧ (ρ m).s.q x ∧ (ρ m).s.sc = none
      rw [hc m hm]; exact ⟨htr, hx, hsc⟩⟩ N
    have he' : (ρ (m + 1)).img = trSt (ρ m).img x := he
    have e1 := hc (m + 1) (by omega)
    have e0 := hc m hm
    have hqm : (ρ (m + 1)).img.q x := by show (ρ (m + 1)).s.q x; rw [e1]; exact hx
    have hmk : (ρ (m + 1)).img.mark x = (ρ m).img.mark x := by
      show (ρ (m + 1)).s.mark x = (ρ m).s.mark x; rw [e1, e0]
    rw [he'] at hqm hmk
    by_cases hm' : (ρ m).img.mark x
    · simp only [trSt] at hqm; rw [ite_eq_left_of_eq_true _ _ (eq_true hm')] at hqm; simp [upd] at hqm
    · simp only [trSt] at hmk; rw [ite_eq_right_of_eq_false _ _ (eq_false hm')] at hmk; simp [upd] at hmk; exact hm' hmk
  -- the mark buffers are empty
  have hbuf : ∀ c, c < C.nc → ∀ x, ¬ (ρ N).s.buf c x := fun c hcn =>
    wf (E := fun _ => True) (P := fun s => ∀ x, ¬ s.buf c x) (F.fl c hcn) trivial
  -- no slot is beyond a frontier
  have hdeep : ∀ t, t < C.nt → ∀ i, ¬ (ρ N).s.deep t i := fun t ht i hd =>
    wf (E := fun s => s.deep t i) (P := fun s => ¬ s.deep t i) (F.frC t i ht) hd hd
  -- every thread has flipped
  have hhs : (ρ N).s.hsDone C := I.ep.hs (.inl htr)
  have hseen : ∀ t, t < C.nt → (ρ N).s.seen t = (ρ N).s.ep := by
    intro t ht
    by_cases hp : (ρ N).s.parked t
    · have hle : (ρ N).s.seen t ≤ (ρ N).s.ep := I.ep.seen_le t
      refine Classical.byContradiction fun hne => ?_
      exact hne (wf (E := fun s => s.parked t ∧ s.seen t < s.ep ∧ ∀ i, ¬ s.deep t i)
        (P := fun s => s.seen t = s.ep) (F.scP t ht) ⟨hp, by omega, hdeep t ht⟩)
    · exact hhs.1 t ht hp
  -- the final round is at its last stage
  have hs0 : (ρ N).s.rstage ≠ 0 := fun h0 => by
    have := wf (E := fun s => s.cp = .trace ∧ s.rstage = 0) (P := fun s => s.rstage = 1) F.rS
      ⟨htr, h0⟩
    omega
  have hs1 : (ρ N).s.rstage ≠ 1 := fun h1 => by
    have hrb : ∀ c, c < C.nc → (ρ N).s.rbuf c := fun c hcn =>
      wf (E := fun s => s.rstage = 1 ∧ ∀ x, ¬ s.buf c x) (P := fun s => s.rbuf c) (F.rB5 c hcn)
        ⟨h1, hbuf c hcn⟩
    have := wf (E := fun s => s.rstage = 1 ∧ (∀ c, c < C.nc → s.rbuf c) ∧ (∀ x, ¬ s.q x) ∧
        ∀ t, t < C.nt → s.seen t = s.ep ∧ ∀ i, ¬ s.deep t i) (P := fun s => s.rstage = 2) F.rQ5
      ⟨h1, hrb, hq, fun t ht => ⟨hseen t ht, hdeep t ht⟩⟩
    omega
  have hs2 : (ρ N).s.rstage = 2 := by
    have := rstage_le (hr.reach N).imgReach
    have : (ρ N).s.rstage ≤ 2 := this
    omega
  -- no context is busy
  have hpc : ∀ t h, (ρ N).s.pc t h = .idle := by
    intro t h
    obtain ⟨m0, hm0, hr0⟩ := hfr t N
    have hS := (InvRG.ofReach hf4 hf5 (hr.reach m0)).2.1
    have himg : (ρ m0).img.pc t = (ρ N).s.pc t := by
      show fP (ρ m0).rg (ρ m0).s.pc t = _; rw [fP_none hr0, hc m0 hm0]
    cases hp : (ρ N).s.pc t h with
    | idle => rfl
    | slow a f j sr v =>
      exfalso
      have hv : v ≠ .null := hS.vslow t h a f j sr v (by rw [himg]; exact hp)
      obtain ⟨x, e, o, rfl⟩ : ∃ x e o, v = .ptr x e o := by
        cases v with
        | null => exact absurd rfl hv
        | ptr x e o => exact ⟨x, e, o, rfl⟩
      exact sf (P := fun s => s.pc t h ≠ .slow a f j sr (.ptr x e o)) (F.sl t h a f j sr x e o)
        (fun B => let ⟨m, hm, hr1⟩ := hfr t (max B N)
          ⟨m, by omega, by rw [hc m (by omega)]; exact hp, hr1⟩) hp
    | heal a f j sr v w =>
      exfalso
      exact sf (P := fun s => s.pc t h ≠ .heal a f j sr v w) (F.hl t h a f j sr v w)
        (fun B => let ⟨m, hm, hr1⟩ := hfr t (max B N)
          ⟨m, by omega, by rw [hc m (by omega)]; exact hp, hr1⟩) hp
  -- every thread acknowledges
  have hack : ∀ t, t < C.nt → (ρ N).s.rack t := fun t ht =>
    sf (P := fun s => s.rack t) (F.rA5 t ht)
      (fun B => let ⟨m, hm, hr1⟩ := hfr t (max B N)
        ⟨m, by omega, by rw [hc m (by omega)]; exact hs2,
          by rw [hc m (by omega)]; exact .inr ⟨hpc t false, hpc t true⟩, hr1⟩)
  -- so the round ends, or fails and is abandoned: either way the state changes
  by_cases hcnt : (∀ c, c < C.nc → (ρ N).s.cnt c = (ρ N).s.r0 c) ∧ (ρ N).s.ccnt = (ρ N).s.rc0
  · have := wf (E := fun s => rE5En C D s) (P := fun s => s.cp = .ended) F.rE5
      ⟨hf5, hs2, hack, hcnt.1, hcnt.2, hsc⟩
    rw [htr] at this; cases this
  · have := wf (E := fun s => RFail C s) (P := fun s => s.rstage = 0) F.rX
      ⟨hs2, hack, fun h => hcnt ⟨h.1, h.2.1⟩⟩
    omega

end run

end

end Binman
