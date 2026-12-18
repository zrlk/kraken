import Binman.AbTrace

/-!
# Towards removing `TBL.ab`: the image of the fast-path windows

The image `SRG.fj` of a register state shows only the open windows with a fast-path verdict (their
value in the destination); a window with a slow-path verdict is not shown. On it a torn load with
a slow-path verdict and its failed `validate` are stutters, and its successful `validate` is the
base load, once the field it read has settled (`bf_fixed_RG`).
-/

namespace Binman

open Classical

noncomputable section

variable {C : Cfg} {D : Design}

/-- The open windows with a fast-path verdict. -/
def fastRg (rg : Nat → Option RW) : Nat → Option RW := fun u =>
  match rg u with
  | some r => if r.b then some r else none
  | none => none

/-- The image of the fast-path windows. -/
def SRG.fj (S : SRG) : St := fillM (fastRg S.rg) S.s

section fast

variable {rg : Nat → Option RW} {u : Nat}

theorem fastRg_none (h : rg u = none) : fastRg rg u = none := by simp [fastRg, h]

theorem fastRg_slow {r : RW} (h : rg u = some r) (hb : r.b = false) : fastRg rg u = none := by
  simp [fastRg, h, hb]

theorem fastRg_fast {r : RW} (h : rg u = some r) (hb : r.b = true) : fastRg rg u = some r := by
  simp [fastRg, h, hb]

theorem fastRg_some {r : RW} (h : fastRg rg u = some r) : rg u = some r ∧ r.b = true := by
  unfold fastRg at h; split at h
  · split at h
    · cases h; exact ⟨‹_›, ‹_›⟩
    · cases h
  · cases h

theorem fS_fast (sl : Nat → Nat → Ref) : fS (fastRg rg) sl = fS rg sl := by
  funext v; unfold fS fastRg; cases rg v with
  | none => rfl
  | some r => cases hb : r.b <;> simp [hb]

theorem fP_fast (pc : Nat → Bool → Pc) : fP (fastRg rg) pc = pc := by
  funext v; unfold fP fastRg; cases rg v with
  | none => rfl
  | some r => cases hb : r.b <;> simp [hb]

theorem RegOK.fast {s : St} (R : RegOK C rg s) : RegOK C (fastRg rg) s := fun t r h =>
  R t r (fastRg_some h).1

end fast

@[simp] theorem fj_pc (S : SRG) : S.fj.pc = S.s.pc := fP_fast _
theorem fj_slot (S : SRG) : S.fj.slot = S.img.slot := fS_fast _

/-- `StepRTB` is monotone in its window conjuncts. -/
theorem StepRTB.mono {fr fr' : Nat → Prop} {ow ow' : St → Nat → Prop} {s s' : St} {l : Lbl}
    (hf : ∀ t, fr t → fr' t) (ho : ∀ s c, ow s c → ow' s c) (h : StepRTB C D fr ow s l s') :
    StepRTB C D fr' ow' s l s' := by
  cases h with
  | ld => apply StepRTB.ld <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | sl => apply StepRTB.sl <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | hl => apply StepRTB.hl <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | st t h i f j a e o h0 h1 h2 h3 h4 h5 => exact StepRTB.st _ t h i f j a e o (hf _ h0) h1 h2 h3 h4 h5
  | mv => apply StepRTB.mv <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | nul => apply StepRTB.nul <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | al => apply StepRTB.al <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | rc => apply StepRTB.rc <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | rb => apply StepRTB.rb <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | frT => apply StepRTB.frT <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | frC => apply StepRTB.frC <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | ck => apply StepRTB.ck <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | cAck => apply StepRTB.cAck <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | pk => apply StepRTB.pk <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | res => apply StepRTB.res <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | sp => apply StepRTB.sp <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | ex => apply StepRTB.ex <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | pkP => apply StepRTB.pkP <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | wk => apply StepRTB.wk <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | mg => apply StepRTB.mg <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | scP => apply StepRTB.scP <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | h1 => apply StepRTB.h1 <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | h1c => apply StepRTB.h1c <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | fl => apply StepRTB.fl <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | tr => apply StepRTB.tr <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | trM => apply StepRTB.trM <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | trR => apply StepRTB.trR <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | trC => apply StepRTB.trC <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | trE => apply StepRTB.trE <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | rS => apply StepRTB.rS <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | rX => apply StepRTB.rX <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | rB5 => apply StepRTB.rB5 <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | rQ5 => apply StepRTB.rQ5 <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | rA5 => apply StepRTB.rA5 <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | rE5 => apply StepRTB.rE5 <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | rA0 => apply StepRTB.rA0 <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | rB0 => apply StepRTB.rB0 <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | rQ0 => apply StepRTB.rQ0 <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | rE0 => apply StepRTB.rE0 <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | ch => apply StepRTB.ch <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | h3 => apply StepRTB.h3 <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | h3c => apply StepRTB.h3c <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | cpy => apply StepRTB.cpy <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | ins => apply StepRTB.ins <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption
  | rd => apply StepRTB.rd <;> first | (apply hf; assumption) | (apply ho; assumption) | assumption

/-- A base step under R-TB is a base step of the image of the fast-path windows. -/
theorem commJ {rg : Nat → Option RW} {s s' : St} {l : Lbl}
    (hst : StepRTB C D (Free rg) (OffWin rg) s l s') (R : RegOK C rg s) :
    Step C D (fillM (fastRg rg) s) l (fillM (fastRg rg) s') :=
  comm (hst.mono (fun _ h => fastRg_none h)
    (fun _ _ ow v r e => ow v r (fastRg_some e).1)) R.fast

/-- The windows of threads `< k` shown only with a fast-path verdict. -/
def rgK (rg : Nat → Option RW) (k : Nat) : Nat → Option RW := fun u =>
  if u < k then fastRg rg u else rg u

theorem rgK_succ (rg : Nat → Option RW) (k : Nat) :
    rgK rg (k + 1) = upd (rgK rg k) k (fastRg rg k) := by
  funext u; by_cases hu : u = k
  · subst hu; simp [rgK, upd]
  · by_cases hl : u < k
    · simp [rgK, upd, hu, hl, show u < k + 1 by omega]
    · simp [rgK, upd, hu, hl, show ¬ u < k + 1 by omega]

/-- Hiding the slow-path windows abandons their slow paths: the image of the fast-path windows of
a reachable register state is reachable with the abandon step. -/
theorem ReachRG.fj {S : SRG} (hR : ReachRG C D S) : ReachAB C D S.fj := by
  obtain ⟨hA, R⟩ := hR.img
  have H : ∀ k, ReachAB C D (fillM (rgK S.rg k) S.s) := by
    intro k
    induction k with
    | zero =>
      have : rgK S.rg 0 = S.rg := by funext u; simp [rgK]
      rw [this]; exact hA
    | succ k ih =>
      rw [rgK_succ]
      cases e : S.rg k with
      | none =>
        have e' : rgK S.rg k k = none := by simp [rgK, e]
        have : upd (rgK S.rg k) k (fastRg S.rg k) = rgK S.rg k := by
          funext u; by_cases hu : u = k
          · subst hu; simp [upd, fastRg_none e, e']
          · simp [upd, hu]
        rw [this]; exact ih
      | some r =>
        cases hb : r.b with
        | true =>
          have : upd (rgK S.rg k) k (fastRg S.rg k) = rgK S.rg k := by
            funext u; by_cases hu : u = k
            · subst hu; simp [upd, fastRg_fast e hb, rgK, e]
            · simp [upd, hu]
          rw [this]; exact ih
        | false =>
          have e' : rgK S.rg k k = some r := by simp [rgK, e]
          have hp := (R k r e).1.2.1
          have := fill_rx_slow (s := S.s) e' hb hp
          simp only [failR, hb, Bool.false_eq_true, ite_false] at this
          rw [fastRg_slow e hb, this]
          refine .ab k r.h r.a r.f r.j r.sr r.w ih ?_
          simp [fP_some e', hb]
  have hK : rgK S.rg C.nt = fastRg S.rg := by
    funext u; by_cases hu : u < C.nt
    · simp [rgK, hu]
    · cases e : S.rg u with
      | none => simp [rgK, hu, e, fastRg_none e]
      | some r => exact absurd (R u r e).1.1.1 hu
  have := H C.nt; rw [hK] at this; exact this

/-- The base invariant holds of the image of the fast-path windows. -/
theorem InvRG.fj (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SRG} (hR : ReachRG C D S) :
    Inv C S.fj ∧ ScanInv C S.fj ∧ TInv C S.fj :=
  InvAB.ofReach hf4 hf5 hR.fj

/-- While thread `t` has an open window, a base step under R-TB leaves a slot of `t` that is not
beyond the frontier as it is (every step that writes it is a step of `t`, needs `t` parked, or,
`frC`, needs the slot deep). -/
theorem win_slot {rg : Nat → Option RW} {s s' : St} {l : Lbl}
    (hst : StepRTB C D (Free rg) (OffWin rg) s l s') (R : RegOK C rg s) {t : Nat} {r : RW}
    (e : rg t = some r) {i : Nat} (hd : ¬ s.deep t i) :
    s'.slot t i = s.slot t i ∧ ¬ s'.deep t i := by
  have H := R t r e
  have hne : ∀ u, rg u = none → u ≠ t := fun u hu h => by subst h; simp_all
  have hne' : ∀ u, rg u = none → t ≠ u := fun u hu h => by subst h; simp_all
  have hpk : ∀ u, s.parked u → t ≠ u := fun u hu h => by subst h; exact H.1.1.2.1 hu
  have hpk' : ∀ u, s.parked u → u ≠ t := fun u hu h => hpk u hu h.symm
  simp only [St.ctxOK, St.runs] at H
  cases hst with
  | frC u k hu hdk =>
    by_cases htu : t = u
    · subst htu
      by_cases hik : i = k
      · subst hik; exact absurd hdk hd
      · dsimp only [healToQ]; simp [upd, hik, hd]
    · dsimp only [healToQ]; simp [upd, htu, hd]
  | _ =>
    (try simp only [Free, OffWin] at *) <;>
    (try dsimp only [ldSt, slSt, hlSt, alSt, ckSt, ackSt, healToBuf, healToQ, trSt, scC, chSt,
      exSt, spSt, wkSt, pkPSt]) <;>
    (repeat' split) <;>
    first
    | (simp_all [upd]; done)
    | (simp_all [upd] <;> (repeat' split) <;> simp_all [upd])

section fupd

variable {rg : Nat → Option RW} {t : Nat}

theorem fastRg_upd_none : fastRg (upd rg t none) = upd (fastRg rg) t none := by
  funext u; by_cases hu : u = t
  · subst hu; simp [fastRg, upd]
  · simp [fastRg, upd, hu]

theorem fastRg_upd_fast {r : RW} (hb : r.b = true) :
    fastRg (upd rg t (some r)) = upd (fastRg rg) t (some r) := by
  funext u; by_cases hu : u = t
  · subst hu; simp [fastRg, upd, hb]
  · simp [fastRg, upd, hu]

theorem fastRg_upd_slow {r : RW} (hb : r.b = false) (h0 : fastRg rg t = none) :
    fastRg (upd rg t (some r)) = fastRg rg := by
  funext u; by_cases hu : u = t
  · subst hu; simp [fastRg, upd, hb]; exact h0.symm
  · simp [fastRg, upd, hu]

theorem fastRg_upd_none' (h0 : fastRg rg t = none) : fastRg (upd rg t none) = fastRg rg := by
  rw [fastRg_upd_none]; funext u; by_cases hu : u = t
  · subst hu; simp [upd, h0]
  · simp [upd, hu]

end fupd

/-- The source of each open window: a slot of the thread, not beyond the frontier, that still
holds the reference the torn load read through. -/
def SrcOK (rg : Nat → Option RW) (s : St) : Prop :=
  ∀ t r, rg t = some r → ∃ i e o, ¬ s.deep t i ∧ s.slot t i = r.sr ∧ r.sr = .ptr r.a e o

/-- Every reachable register state has its sources (`win_slot`: no step writes a source slot). -/
theorem ReachRG.src {S : SRG} (hR : ReachRG C D S) : SrcOK S.rg S.s := by
  induction hR with
  | init => intro _ _ h; nomatch h
  | step hR0 hst ih =>
    have R := hR0.img.2
    cases hst with
    | base l s' hs =>
      intro t r e
      obtain ⟨i, e', o, hd, hsl, hsr⟩ := ih t r e
      obtain ⟨h1, h2⟩ := win_slot hs R e hd
      exact ⟨i, e', o, h2, h1.trans hsl, hsr⟩
    | rl t h i f j a e o h0 hc hi hj hs =>
      intro u r eu
      by_cases hu : u = t
      · subst hu; simp [upd] at eu; subst eu; exact ⟨i, e, o, hi, rfl, hs⟩
      · simp only [upd, hu, ite_false] at eu; exact ih u r eu
    | rv t r e =>
      intro u r' eu
      by_cases hu : u = t
      · subst hu; simp [upd] at eu
      · simp only [upd, hu, ite_false] at eu
        obtain ⟨i, e', o, hd, hsl, hsr⟩ := ih u r' eu
        refine ⟨i, e', o, ?_, ?_, hsr⟩ <;> unfold dlvR <;> split <;> simp [upd, hu, hd, hsl]
    | rx t r e =>
      intro u r' eu
      by_cases hu : u = t
      · subst hu; simp [upd] at eu
      · simp only [upd, hu, ite_false] at eu
        obtain ⟨i, e', o, hd, hsl, hsr⟩ := ih u r' eu
        refine ⟨i, e', o, ?_, ?_, hsr⟩ <;> unfold failR <;> split <;> simp [upd, hu, hd, hsl]

/-- An open window with a slow-path verdict whose field still holds the value read is a field in
`BF` during tracing: the source names a live object (`slot_cur`) and the thread has the current
mask (`EpInv.hs`). -/
theorem win_bf (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SRG} (hR : ReachRG C D S)
    (htr : S.s.cp = .trace) {t : Nat} {r : RW} (e : S.rg t = some r) (hb : r.b = false)
    (hw : S.s.fld r.a r.f = r.w) : BF S.s (r.a, r.f) := by
  have I := (InvRG.ofReach hf4 hf5 hR).1
  have R := hR.img.2
  obtain ⟨i, e', o, hd, hsl, hsr⟩ := hR.src t r e
  obtain ⟨hc, _, hg⟩ := R t r e
  have hs' : S.img.slot t i = .ptr r.a e' o := by
    show fS S.rg S.s.slot t i = _; rw [fS_some e]; simp [hb, hsl, hsr]
  have hcur := slot_cur I.ep I.r (show S.img.runs C t from hc.1) hd hs'
  have hseen : S.s.seen t = S.s.ep := (I.ep.hs (.inl htr)).1 t hc.1.1 hc.1.2.1
  refine ⟨hcur.1, ?_⟩
  show (S.s.fld r.a r.f).good S.s.ep = false
  rw [hw, ← hseen, ← hg, hb]

/-- The open windows with a slow-path verdict read values that their fields still hold. -/
def SlowFresh (rg : Nat → Option RW) (s : St) : Prop :=
  ∀ t r, rg t = some r → r.b = false → s.fld r.a r.f = r.w

/-- The number of open windows with a fast-path verdict. -/
def opnF (rg : Nat → Option RW) : Nat := opn (fastRg rg) C.nt

/-- On the image of the fast-path windows, a step of the register system whose slow-path windows
are fresh is a base step, or a stutter that leaves the base state as it is or closes a fast-path
window. -/
theorem StepRG.clsJ {S S' : SRG} {l : Lbl} (R : RegOK C S.rg S.s) (Src : SrcOK S.rg S.s)
    (Fr : SlowFresh S.rg S.s) (h : StepRG C D S l S') :
    (∃ l', Step C D S.fj l' S'.fj) ∨ (S'.fj = S.fj ∧
      ((S'.s = S.s ∧ opnF (C := C) S'.rg = opnF (C := C) S.rg) ∨
        opnF (C := C) S'.rg < opnF (C := C) S.rg)) := by
  cases h with
  | base l s' hs => exact .inl ⟨l, commJ hs R⟩
  | rl t h i f j a e o h0 hc hi hj hs =>
    have h0' : fastRg S.rg t = none := fastRg_none h0
    cases hg : (S.s.fld a f).good (S.s.seen t) with
    | true =>
      left; refine ⟨{ mu := fun y => y = a }, ?_⟩
      unfold SRG.fj; dsimp only
      have hf := fill_rl (s := S.s) h0' h i f j a
      rw [hg] at hf
      rw [fastRg_upd_fast (r := ⟨h, a, f, j, S.s.slot t i, S.s.fld a f, true⟩) rfl, hf]
      exact Step.ld _ t h i f j a e o ((fillM_ctx h0').2 hc) hi hj (by simp [fS_none h0', hs])
    | false =>
      right; unfold SRG.fj opnF; dsimp only
      rw [fastRg_upd_slow (by simp) h0']
      exact ⟨rfl, .inl ⟨rfl, rfl⟩⟩
  | rv t r e =>
    obtain ⟨hc, hj, hb⟩ := R t r e
    cases hrb : r.b with
    | true =>
      right; unfold SRG.fj opnF; dsimp only
      have ef := fastRg_fast e hrb
      rw [fastRg_upd_none, fill_rv ef hb]
      exact ⟨rfl, .inr (opn_lt ef (by simp [upd]) (fun u hu => by simp [upd, hu]) C.nt hc.1.1)⟩
    | false =>
      left; refine ⟨{ mu := fun y => y = r.a }, ?_⟩
      have es := fastRg_slow e hrb
      obtain ⟨i, e', o, hd, hsl, hsr⟩ := Src t r e
      have hw := Fr t r e hrb
      have hg : r.w.good (S.s.seen t) = false := by rw [← hb, hrb]
      have hsl' : (fillM (fastRg S.rg) S.s).slot t i = .ptr r.a e' o := by
        simp [fS_none es, hsl, hsr]
      have := Step.ld (C := C) (D := D) _ t r.h i r.f r.j r.a e' o ((fillM_ctx es).2 hc) hd hj hsl'
      unfold SRG.fj; dsimp only
      rw [fastRg_upd_none' es]
      refine step_cast this rfl ?_
      unfold ldSt dlvR
      simp only [fillM_fld, fillM_seen, hw, hg, Bool.false_eq_true, ite_false, fillM_slot, fS_none es,
        hsl]
      apply St.ext' <;> first | rfl | simp [fP_fast]
  | rx t r e =>
    obtain ⟨hc, hj, _⟩ := R t r e
    cases hrb : r.b with
    | true =>
      left; refine ⟨{}, ?_⟩
      have ef := fastRg_fast e hrb
      unfold SRG.fj; dsimp only
      rw [fastRg_upd_none, fill_rx_fast ef hrb]
      exact Step.nul _ t r.h r.j (by simpa [St.ctxOK, St.runs, fP_some ef, hrb] using hc) hj
    | false =>
      right; unfold SRG.fj opnF; dsimp only
      rw [fastRg_upd_none' (fastRg_slow e hrb)]
      simp only [failR, hrb, Bool.false_eq_true, ite_false]
      refine ⟨?_, .inl ⟨?_, ?_⟩⟩ <;> first | trivial | rfl

/-! ## Marking ends without `TBL.ab` -/

/-- The image of the fast-path windows is the image with the real contexts. -/
theorem fj_eq (S : SRG) : S.fj = { S.img with pc := S.s.pc } := by
  unfold SRG.fj SRG.img fillM; rw [fS_fast, fP_fast]

theorem trSt_withPc (a : St) (x : Nat) (p : Nat → Bool → Pc) :
    trSt { a with pc := p } x = { trSt a x with pc := p } := by
  dsimp only [trSt]; split <;> rfl

theorem trSt_pcJ (a : St) (x : Nat) : (trSt a x).pc = a.pc := by
  dsimp only [trSt]; split <;> rfl

theorem fP_inj {rg : Nat → Option RW} {p p' : Nat → Bool → Pc}
    (hp : ∀ t r, rg t = some r → p t r.h = .idle) (hp' : ∀ t r, rg t = some r → p' t r.h = .idle)
    (h : fP rg p = fP rg p') : p = p' := by
  funext t k
  have e := congrFun (congrFun h t) k
  cases ht : rg t with
  | none => simpa [fP, ht] using e
  | some r =>
    simp only [fP, ht] at e
    cases hb : r.b
    · simp only [hb, Bool.false_eq_true, ite_false] at e
      by_cases hk : k = r.h
      · subst hk; rw [hp t r ht, hp' t r ht]
      · simpa [upd, hk] using e
    · simpa [hb] using e

/-- A trace step of the image is a trace step of the image of the fast-path windows. -/
theorem tr_fj {S S' : SRG} {l : Lbl} (h : StepRG C D S l S') (R : RegOK C S.rg S.s)
    (R' : RegOK C S'.rg S'.s) {x : Nat} (hq : S.s.q x) (he : S'.img = trSt S.img x) :
    S'.fj = trSt S.fj x := by
  have hpc : S'.s.pc = S.s.pc := by
    cases h with
    | base l s' hs =>
      have e := congrArg St.pc he
      simp only [SRG.img, fillM_pc, trSt_pcJ] at e
      exact fP_inj (fun t r e => (R' t r e).1.2.1) (fun t r e => (R t r e).1.2.1) e
    | rl => rfl
    | rv t r e =>
      exfalso; unfold SRG.img at he; dsimp only at he
      rw [fill_rv e (R t r e).2.2] at he
      exact trSt_ne (s := fillM S.rg S.s) hq he.symm
    | rx t r e => show (failR S.s t r).pc = _; unfold failR; split <;> rfl
  rw [fj_eq, fj_eq, hpc, he]; exact (trSt_withPc _ _ _).symm

/-- The base fairness for marking holds on the images of the fast-path windows of a fair run of
the register system that meets `TBL.thr` (strongly fair steps: enabled at the window-free points
`thr` gives). -/
theorem MFairRG.fj {ρ : Nat → SRG} (hr : RunRG C D ρ) (F : MFairRG C D ρ)
    (hfr : ∀ t, InfOft (fun n => (ρ n).rg t = none)) : MFair C D (fun n => (ρ n).fj) where
  sl t h a f j sr x e o := by
    rintro ⟨K, hK⟩ B
    obtain ⟨m, hm, hne⟩ := F.sl t h a f j sr x e o (fun B' =>
      let ⟨m, hm, h0⟩ := hfr t (max K B')
      ⟨m, by omega, by have := hK m (by omega); simpa only [fj_pc] using this, h0⟩) B
    exact ⟨m, hm, by show (ρ (m + 1)).fj.pc t h ≠ _; rw [fj_pc]; exact hne⟩
  hl t h a f j sr v w := by
    rintro ⟨K, hK⟩ B
    obtain ⟨m, hm, hne⟩ := F.hl t h a f j sr v w (fun B' =>
      let ⟨m, hm, h0⟩ := hfr t (max K B')
      ⟨m, by omega, by have := hK m (by omega); simpa only [fj_pc] using this, h0⟩) B
    exact ⟨m, hm, by show (ρ (m + 1)).fj.pc t h ≠ _; rw [fj_pc]; exact hne⟩
  frC t i ht := F.frC t i ht
  scP t ht := F.scP t ht
  fl c hc := F.fl c hc
  tr x := by
    rintro ⟨K, hK⟩ B
    obtain ⟨m, hm, he⟩ := F.tr x ⟨K, hK⟩ (max B K)
    obtain ⟨_, hs⟩ := hr.2 m
    exact ⟨m, by omega, tr_fj hs (hr.R m) (hr.R (m + 1)) (hK m (by omega)).2.1 he⟩
  rS := F.rS
  rB5 c hc := F.rB5 c hc
  rQ5 := F.rQ5
  rA5 t ht := by
    rintro ⟨K, hK⟩ B
    exact F.rA5 t ht (fun B' =>
      let ⟨m, hm, h0⟩ := hfr t (max K B')
      have hk := hK m (by omega)
      ⟨m, by omega, hk.1, by have h2 := hk.2; rw [fj_pc] at h2; exact h2, h0⟩) B
  rE5 := F.rE5
  rX := F.rX

/-- A window open after a step with a slow-path verdict was open before it, or was opened by it
on a field in `BF` that holds the value read. -/
theorem step_win (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S S' : SRG} {l : Lbl}
    (h : StepRG C D S l S') (hR : ReachRG C D S) (htr : S.s.cp = .trace) (t : Nat) (r : RW)
    (e : S'.rg t = some r) (hb : r.b = false) :
    S.rg t = some r ∨ (BF S.s (r.a, r.f) ∧ S.s.fld r.a r.f = r.w) := by
  cases h with
  | base l s' hs => exact .inl e
  | rl u h i f j a e' o h0 hc hi hj hs =>
    by_cases hu : t = u
    · subst hu; simp [upd] at e; subst e
      exact .inr ⟨slow_bf hf4 hf5 hR htr h0 hc hi hs hb, rfl⟩
    · left; simpa [upd, hu] using e
  | rv u r' e' =>
    by_cases hu : t = u
    · subst hu; simp [upd] at e
    · left; simpa [upd, hu] using e
  | rx u r' e' =>
    by_cases hu : t = u
    · subst hu; simp [upd] at e
    · left; simpa [upd, hu] using e

/-- **Liveness under TB-L without its second clause, marking**: in a run of the register system
that is fair (`MFairRG`) and meets the CPU clause of TB-L (`TBL.thr`), from the start of tracing
marking ends. `TBL.ab` is not assumed: once `BF` has settled (`bf_settle`) and the windows open
then have closed (`wclose`), every slow-path window reads a field that keeps its value
(`slow_bf`, `bf_fixed_RG`), so on the image of the fast-path windows its successful `validate` is
the base load and the rest are stutters (`StepRG.clsJ`); a stretch of stutters that never ends
would keep the base state for ever (`stall`). -/
theorem mark_endsJ (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = false) {ρ : Nat → SRG}
    (hr : RunRG C D ρ) (F : MFairRG C D ρ)
    (hthr : ∀ u, InfOft (fun n => ∀ t, (ρ n).s.cpu t = (ρ n).s.cpu u → (ρ n).rg t = none))
    (hA : Abandon C (fun n => (ρ n).s)) (hD : DFin (fun n => (ρ n).s)) {n : Nat}
    (h : (ρ n).s.cp = .trace) : ∃ m, n ≤ m ∧ (ρ m).s.cp = .ended := by
  refine Classical.byContradiction fun hno => ?_
  have htr : ∀ m, n ≤ m → (ρ m).s.cp = .trace := by
    intro m hm
    induction m with
    | zero => have : n = 0 := by omega
              subst this; exact h
    | succ m ih =>
      by_cases hnm : n = m + 1
      · subst hnm; exact h
      · have ihm := ih (by omega)
        rcases img_phase hr m (P := fun s s' => s.cp = .trace → s'.cp = .trace ∨ s'.cp = .ended)
          (fun s s' l _ hst htr => (tr_cp hst htr).1) (fun _ h => .inl h) with e | e
        · rcases e ihm with e | e
          · exact e
          · exact absurd ⟨m + 1, by omega, e⟩ hno
        · rw [e]; exact ihm
  have hfr := thr_free hthr
  obtain ⟨T, hnT, hset⟩ := bf_settle hr hf4 hf5 htr
  have hfix : ∀ m, T ≤ m → ∀ a f, BF (ρ m).s (a, f) → (ρ (m + 1)).s.fld a f = (ρ m).s.fld a f :=
    fun m hm a f hb => bf_fixed_RG hr hf4 hf5 (htr m (by omega)) (hset m hm) hb
  -- a slow-path window open at `m ≥ T` has been open since `T`, or reads a settled field
  have hold : ∀ m, T ≤ m → ∀ t r, (ρ m).rg t = some r → r.b = false →
      (∀ k, T ≤ k → k ≤ m → (ρ k).rg t ≠ none) ∨
        (BF (ρ m).s (r.a, r.f) ∧ (ρ m).s.fld r.a r.f = r.w) := by
    intro m
    induction m with
    | zero =>
      intro hm t r e _; left; intro k hk1 hk2
      have : k = 0 := by omega
      subst this; rw [e]; simp
    | succ m ih =>
      intro hm t r e hb
      by_cases hTm : T = m + 1
      · left; intro k hk1 hk2
        have : k = m + 1 := by omega
        subst this; rw [e]; simp
      · obtain ⟨l, hs⟩ := hr.2 m
        rcases step_win hf4 hf5 hs (hr.reach m) (htr m (by omega)) t r e hb with e0 | ⟨hbf, hw⟩
        · rcases ih (by omega) t r e0 hb with hl | ⟨hbf, hw⟩
          · left; intro k hk1 hk2
            by_cases hk : k = m + 1
            · subst hk; rw [e]; simp
            · exact hl k hk1 (by omega)
          · exact .inr ⟨hset m (by omega) _ hbf, by rw [hfix m (by omega) _ _ hbf]; exact hw⟩
        · exact .inr ⟨hset m (by omega) _ hbf, by rw [hfix m (by omega) _ _ hbf]; exact hw⟩
  -- after every window open at `T` has closed, the slow-path windows are fresh
  obtain ⟨hT1, hcl⟩ := wclose_spec (C := C) hfr T
  have hfresh : ∀ m, wclose C hfr T ≤ m → SlowFresh (ρ m).rg (ρ m).s := by
    intro m hm t r e hb
    rcases hold m (by omega) t r e hb with hl | ⟨_, hw⟩
    · obtain ⟨k, hk1, hk2, hk3⟩ := hcl t ((hr.R m) t r e).1.1.1
      exact absurd hk3 (hl k hk1 (by omega))
    · exact hw
  -- each stretch of stutters on the image of the fast-path windows ends in a base step
  have hstr : ∀ m, wclose C hfr T ≤ m → ∃ m', m ≤ m' ∧
      (∃ l, Step C D (ρ m').fj l (ρ (m' + 1)).fj) ∧
      ∀ j, m ≤ j → j < m' → (ρ (j + 1)).fj = (ρ j).fj := by
    intro m hm
    refine Classical.byContradiction fun hno2 => ?_
    have hst : ∀ j, m ≤ j → (ρ (j + 1)).fj = (ρ j).fj ∧
        (((ρ (j + 1)).s = (ρ j).s ∧ opnF (C := C) (ρ (j + 1)).rg = opnF (C := C) (ρ j).rg) ∨
          opnF (C := C) (ρ (j + 1)).rg < opnF (C := C) (ρ j).rg) := by
      intro j
      induction j using Nat.strongRecOn with
      | _ j ih =>
        intro hj
        obtain ⟨l, hs⟩ := hr.2 j
        rcases StepRG.clsJ (hr.R j) (hr.reach j).src (hfresh j (by omega)) hs with hb | hs'
        · exact absurd ⟨j, hj, hb, fun k hk1 hk2 => (ih k hk2 hk1).1⟩ hno2
        · exact hs'
    have hle : ∀ a d, m ≤ a → opnF (C := C) (ρ (a + d)).rg ≤ opnF (C := C) (ρ a).rg := by
      intro a d ha
      induction d with
      | zero => exact Nat.le_refl _
      | succ d ih =>
        rcases (hst (a + d) (by omega)).2 with ⟨_, e⟩ | e <;>
          rw [show a + (d + 1) = a + d + 1 by omega] <;> omega
    have hsN : ∀ k m0, m ≤ m0 → opnF (C := C) (ρ m0).rg = k →
        ∃ N, m0 ≤ N ∧ ∀ j, N ≤ j → (ρ (j + 1)).s = (ρ j).s := by
      intro k
      induction k using Nat.strongRecOn with
      | _ k ih =>
        intro m0 hm0 hk
        by_cases hd : ∃ j, m0 ≤ j ∧ opnF (C := C) (ρ (j + 1)).rg < opnF (C := C) (ρ j).rg
        · obtain ⟨j, hj, hlt⟩ := hd
          have h1 := hle m0 (j - m0) hm0
          rw [show m0 + (j - m0) = j by omega] at h1
          obtain ⟨N, hN1, hN2⟩ := ih _ (by omega) (j + 1) (by omega) rfl
          exact ⟨N, by omega, hN2⟩
        · refine ⟨m0, Nat.le_refl _, fun j hj => ?_⟩
          rcases (hst j (by omega)).2 with ⟨e, _⟩ | e
          · exact e
          · exact absurd ⟨j, hj, e⟩ hd
    obtain ⟨N, hmN, hN⟩ := hsN _ m (Nat.le_refl _) rfl
    have hc : ∀ j, N ≤ j → (ρ j).s = (ρ N).s := by
      intro j hj
      obtain ⟨d, rfl⟩ : ∃ d, j = N + d := ⟨j - N, by omega⟩
      induction d with
      | zero => rfl
      | succ d ih => rw [show N + (d + 1) = N + d + 1 by omega, hN _ (by omega), ih (by omega)]
    exact stall hr hf4 hf5 hfs F hthr hc (htr N (by omega))
  obtain ⟨f, hf0, hmono, hstep, hbt⟩ := compress (σ := fun j => (ρ j).fj) hstr
  have hrun := Run.compress hmono hbt ((hr.reach (f 0)).fj.toReach) hstep
  have hM := MFair.compress hmono hbt (MFairRG.fj hr F hfr)
  have hAb := Abandon.compress (σ := fun n => (ρ n).fj) hmono hbt hA
  have hDf : DFin (fun k => (ρ (f k)).fj) := fun k t => hD (f k) t
  obtain ⟨k, _, hk⟩ := mark_ends hf4 hf5 hfs hrun hM hAb hDf (n := 0) (htr (f 0) (by omega))
  exact hno ⟨f k, by have := f_ge hmono k; omega, hk⟩

/-- **`ab_trace`**: the second clause of TB-L holds of the trace phase of every fair run of the
register system that meets its CPU clause: such a run does not stay in tracing for ever
(`mark_endsJ`), so the clause holds vacuously. -/
theorem ab_trace (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = false) {ρ : Nat → SRG}
    (hr : RunRG C D ρ) (F : MFairRG C D ρ)
    (hthr : ∀ u, InfOft (fun n => ∀ t, (ρ n).s.cpu t = (ρ n).s.cpu u → (ρ n).rg t = none))
    (hA : Abandon C (fun n => (ρ n).s)) (hD : DFin (fun n => (ρ n).s)) {n : Nat}
    (h : (ρ n).s.cp = .trace) (hc : ∀ m, n ≤ m → (ρ m).s.cp = (ρ n).s.cp) :
    ∃ N, n ≤ N ∧ ∀ m, N ≤ m → ¬ SlowFail (ρ m) (ρ (m + 1)) := by
  obtain ⟨m, hm, he⟩ := mark_endsJ hf4 hf5 hfs hr F hthr hA hD h
  rw [hc m hm, h] at he; cases he

end

end Binman
