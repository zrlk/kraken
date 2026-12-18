import Binman.SimDP

/-!
# Variant (d+) with field-by-field copies

Removes the abstraction AD3 (a copy reads every field in one step). A copy is now three kinds
of steps, interleaved with every other step of the model (thread and handler stores included):

* **start** (`tcp`, `wcp`): as in (d+). A thread in its slow path, or a worker, finds an
  untouched, marked object `x` of the evacuation set in the copy phase, and takes a fresh
  buffer. It reads no field yet.
* **read** (`rd`): the copier reads one field of `x` it has not read yet, at any time, whatever
  the header of `x` is by then.
* **install** (`ins`): once every field below `C.nf` has been read, the compare-and-swap on the
  header of `x`. If the header is still untouched, it is set to moved-to-`b` and the fields read
  become the fields of `b`. Otherwise the copy is discarded.

The pending copy also carries a ghost field `sn` with the fields of `x` at the start. The
implementation never reads it; it is only used to map a state onto (d+).

`ReachF.sim` maps every reachable state onto a reachable state of (d+): drop the fields read so
far, keep the ghost snapshot. So every reachable state is a reachable state of the base model
(`ReachF.reach`), and T1 to T6 carry over. The invariant `KF` says that while `x` is untouched,
every field read so far equals the field now. It holds because of `frozen`: in the copy phase no
step, a handler's store included, writes an untouched, marked object of the evacuation set,
because a store needs a pin (T1) and only a handler's slow path pins (PD4). So a complete copy
installed over an untouched header is exactly the object (`copyF_exact`), and racing copies
agree (`copyF_agree`). A copy torn by a pin and a store in the middle is always discarded by
the install's compare-and-swap (`Binman/WitnessF.lean`). No new guard is needed.
-/

namespace Binman

open Classical

noncomputable section

/-- A field-by-field copy in flight: the object, the copier's buffer, the ghost snapshot at the
start, and the fields read so far. -/
structure PendF where
  x : Nat
  b : Nat
  sn : Nat → Ref
  rd : Nat → Option Ref

/-- Forget the fields read. -/
def PendF.toP (p : PendF) : Pend := ⟨p.x, p.b, p.sn⟩

/-- The value the install writes: the fields read (null where none was read). -/
def getF (p : PendF) : Nat → Ref := fun f => (p.rd f).getD .null

/-- A state: a base state and the copies in flight. -/
structure SF where
  s : St
  pf : Cid → Option PendF

def absPd (pf : Cid → Option PendF) : Cid → Option Pend := fun k => (pf k).map PendF.toP

/-- The state of (d+) this state maps onto. -/
def SF.abs (S : SF) : SP := ⟨S.s, absPd S.pf⟩

/-- The label of a field read: a thread reads as a mutator, a worker as the collector. -/
def rdL : Cid → Nat → Lbl
  | .inl _, x => { mu := fun y => y = x }
  | .inr _, x => { co := fun y => y = x }

variable (C : Cfg) (D : Design)

/-- The steps. The base steps have the guards of (d+) (PD1 to PD4). -/
inductive StepF : SF → Lbl → SF → Prop
  | base {S : SF} {l : Lbl} {s' : St} :
      Step C D S.s l s' → s'.cop = S.s.cop →
      (∀ k p, S.pf k = some p → ¬ s'.live p.b) →
      (∀ t p, S.pf (.inl t) = some p → s'.pc t false = S.s.pc t false) →
      (S.s.cp = .copy → s'.cp ≠ .copy → ∀ w, S.pf (.inr w) = none) →
      noPin C S.s s' →
      StepF S l ⟨s', S.pf⟩
  /-- a thread starts a copy of the object its load returned -/
  | tcp (S : SF) (t a f j : Nat) (sr : Ref) (x e o b : Nat) :
      S.s.pc t false = .slow a f j sr (.ptr x e o) → S.pf (.inl t) = none →
      S.s.cp = .copy → S.s.ev (C.reg x) → S.s.mark x → S.s.rs x = .untouched → S.abs.fresh C b →
      StepF S { hd := fun y => y = x }
        ⟨S.s, upd S.pf (.inl t) (some ⟨x, b, S.s.fld x, fun _ => none⟩)⟩
  /-- a worker starts a copy -/
  | wcp (S : SF) (w x b : Nat) :
      S.pf (.inr w) = none →
      S.s.cp = .copy → S.s.ev (C.reg x) → S.s.mark x → S.s.rs x = .untouched → S.abs.fresh C b →
      StepF S { hd := fun y => y = x }
        ⟨S.s, upd S.pf (.inr w) (some ⟨x, b, S.s.fld x, fun _ => none⟩)⟩
  /-- the copier reads one more field (whatever the header is by now) -/
  | rd (S : SF) (k : Cid) (p : PendF) (f : Nat) :
      S.pf k = some p → p.rd f = none → f < C.nf →
      StepF S (rdL k p.x)
        ⟨S.s, upd S.pf k (some ⟨p.x, p.b, p.sn, upd p.rd f (some (S.s.fld p.x f))⟩)⟩
  /-- the install compare-and-swap, once every field has been read -/
  | ins (S : SF) (k : Cid) (p : PendF) :
      S.pf k = some p → (∀ f, f < C.nf → p.rd f ≠ none) →
      StepF S { hd := fun y => y = p.x }
        (if S.s.rs p.x = .untouched then ⟨insP S.s p.x p.b (getF p), upd S.pf k none⟩
         else ⟨S.s, upd S.pf k none⟩)

inductive ReachF : SF → Prop
  | init : ReachF ⟨init, fun _ => none⟩
  | step {S S' : SF} {l : Lbl} : ReachF S → StepF C D S l S' → ReachF S'

/-- The invariant of the fields read: only fields below `C.nf`, and while the object is
untouched, each equals the field now. -/
structure KF (S : SF) : Prop where
  rd_nf : ∀ k p f, S.pf k = some p → p.rd f ≠ none → f < C.nf
  rd_eq : ∀ k p f v, S.pf k = some p → S.s.rs p.x = .untouched → p.rd f = some v →
    v = S.s.fld p.x f

variable {C D}

theorem noPin_rsF {s s' : St} (h : s'.rs = s.rs) : noPin C s s' := by
  intro _ a hu hp; rw [h, hu] at hp; cases hp

theorem absPd_upd (pf : Cid → Option PendF) (k : Cid) (v : Option PendF) :
    absPd (upd pf k v) = upd (absPd pf) k (v.map PendF.toP) := by
  funext k'; by_cases h : k' = k <;> simp [absPd, upd, h]

theorem absPd_some {pf : Cid → Option PendF} {k : Cid} {p : PendF} (h : pf k = some p) :
    absPd pf k = some p.toP := by simp [absPd, h]

theorem absPd_none {pf : Cid → Option PendF} {k : Cid} (h : pf k = none) :
    absPd pf k = none := by simp [absPd, h]

theorem absPd_inv {pf : Cid → Option PendF} {k : Cid} {q : Pend} (h : absPd pf k = some q) :
    ∃ p, pf k = some p ∧ q = p.toP := by
  cases hp : pf k with
  | none => rw [absPd_none hp] at h; cases h
  | some p =>
    refine ⟨p, rfl, ?_⟩
    rw [absPd_some hp] at h
    exact (Option.some.inj h).symm

theorem abs_rd {S : SF} {k : Cid} {p : PendF} (hk : S.pf k = some p) (q : Nat → Option Ref) :
    SF.abs ⟨S.s, upd S.pf k (some ⟨p.x, p.b, p.sn, q⟩)⟩ = S.abs := by
  simp only [SF.abs, absPd_upd, SP.mk.injEq, true_and]
  funext k'; by_cases h : k' = k
  · subst h; simp [upd, absPd, hk, PendF.toP]
  · simp [upd, h]

/-- A complete copy of an untouched object holds exactly the object's fields. -/
theorem getF_eq (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SF} (hR : Reach C D S.s)
    (K : KF C S) {k : Cid} {p : PendF} (hk : S.pf k = some p)
    (hall : ∀ f, f < C.nf → p.rd f ≠ none) (hu : S.s.rs p.x = .untouched) :
    getF p = S.s.fld p.x := by
  funext f
  by_cases hf : f < C.nf
  · cases hr : p.rd f with
    | none => exact absurd hr (hall f hf)
    | some v => simp only [getF, hr, Option.getD_some]; exact K.rd_eq k p f v hk hu hr
  · have hn : p.rd f = none := by
      cases hr : p.rd f with
      | none => rfl
      | some v => exact absurd (K.rd_nf k p f hk (by rw [hr]; simp)) hf
    simp only [getF, hn, Option.getD_none]
    exact ((ScanInv.ofReach hf4 hf5 hR).fnull p.x f (by omega)).symm

/-- Removing one copy keeps `KF` on a state whose fields and headers are unchanged. -/
theorem KF.drop {S : SF} (K : KF C S) (k : Cid) : KF C ⟨S.s, upd S.pf k none⟩ := by
  constructor
  · intro k' p f hk' hr
    dsimp only at hk'
    by_cases h : k' = k
    · subst h; simp at hk'
    · rw [upd_ne _ _ h] at hk'; exact K.rd_nf _ _ _ hk' hr
  · intro k' p f v hk' hu hv
    dsimp only at hk' hu ⊢
    by_cases h : k' = k
    · subst h; simp at hk'
    · rw [upd_ne _ _ h] at hk'; exact K.rd_eq _ _ _ _ hk' hu hv

/-- Starting a copy (nothing read) keeps `KF`. -/
theorem KF.start {S : SF} (K : KF C S) (k : Cid) (x b : Nat) (sn : Nat → Ref) :
    KF C ⟨S.s, upd S.pf k (some ⟨x, b, sn, fun _ => none⟩)⟩ := by
  constructor
  · intro k' p f hk' hr
    dsimp only at hk'
    by_cases h : k' = k
    · subst h; simp only [upd_same, Option.some.injEq] at hk'; subst hk'; simp at hr
    · rw [upd_ne _ _ h] at hk'; exact K.rd_nf _ _ _ hk' hr
  · intro k' p f v hk' hu hv
    dsimp only at hk' hu ⊢
    by_cases h : k' = k
    · subst h; simp only [upd_same, Option.some.injEq] at hk'; subst hk'; simp at hv
    · rw [upd_ne _ _ h] at hk'; exact K.rd_eq _ _ _ _ hk' hu hv

/-- **Simulation**: every reachable state maps onto a reachable state of (d+), and `KF`
holds. -/
theorem ReachF.sim (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SF} (h : ReachF C D S) :
    ReachP C D S.abs ∧ KF C S := by
  induction h with
  | init =>
    refine ⟨?_, ⟨fun _ _ _ h => by simp at h, fun _ _ _ _ h => by simp at h⟩⟩
    have e : SF.abs ⟨Binman.init, fun _ => none⟩ = ⟨Binman.init, fun _ => none⟩ := by
      simp only [SF.abs, SP.mk.injEq, true_and]; funext k; simp [absPd]
    rw [e]; exact .init
  | @step S0 S1 l0 _ hst ih =>
    obtain ⟨hP, K⟩ := ih
    obtain ⟨hR, J⟩ := hP.sim hf4 hf5
    cases hst with
    | @base _ s' h hco hb hpc hrd hnp =>
      refine ⟨.step hP (StepP.base h hco ?_ ?_ ?_ hnp), K.rd_nf, ?_⟩
      · intro k q hk; obtain ⟨p, hp, rfl⟩ := absPd_inv hk; exact hb k p hp
      · intro t q hk; obtain ⟨p, hp, rfl⟩ := absPd_inv hk; exact hpc t p hp
      · intro hc hn w; exact absPd_none (hrd hc hn w)
      · intro k p f v hk hu hv
        dsimp only at hk hu ⊢
        rcases step_rs_untouched h hu with hu0 | hce
        · obtain ⟨hcp, hev, hm, _⟩ := J.xun k p.toP (absPd_some hk) hu0
          have hfz : s'.fld p.x = S0.s.fld p.x := frozen hf4 hf5 hR h hcp hev hm hu0
          rw [hfz]
          exact K.rd_eq k p f v hk hu0 hv
        · exact absurd hce (J.phase k p.toP (absPd_some hk)).1
    | tcp t a f j sr x e o b hp hk hcp hev hm hu hfb =>
      refine ⟨?_, K.start _ x b _⟩
      have st := StepP.tcp (D := D) S0.abs t a f j sr x e o b hp (absPd_none hk) hcp hev hm hu hfb
      show ReachP C D ⟨S0.s, absPd (upd S0.pf (.inl t) (some ⟨x, b, S0.s.fld x, fun _ => none⟩))⟩
      rw [absPd_upd]; exact .step hP st
    | wcp w x b hk hcp hev hm hu hfb =>
      refine ⟨?_, K.start _ x b _⟩
      have st := StepP.wcp (D := D) S0.abs w x b (absPd_none hk) hcp hev hm hu hfb
      show ReachP C D ⟨S0.s, absPd (upd S0.pf (.inr w) (some ⟨x, b, S0.s.fld x, fun _ => none⟩))⟩
      rw [absPd_upd]; exact .step hP st
    | rd k p f hk hn hf =>
      refine ⟨by rw [abs_rd hk]; exact hP, ?_, ?_⟩
      · intro k' p' f' hk' hr
        dsimp only at hk'
        by_cases h : k' = k
        · subst h; simp only [upd_same, Option.some.injEq] at hk'; subst hk'
          dsimp only at hr
          by_cases hff : f' = f
          · subst hff; exact hf
          · rw [upd_ne _ _ hff] at hr; exact K.rd_nf _ _ _ hk hr
        · rw [upd_ne _ _ h] at hk'; exact K.rd_nf _ _ _ hk' hr
      · intro k' p' f' v hk' hu hv
        dsimp only at hk' hu ⊢
        by_cases h : k' = k
        · subst h; simp only [upd_same, Option.some.injEq] at hk'; subst hk'
          dsimp only at hv hu ⊢
          by_cases hff : f' = f
          · subst hff; rw [upd_same] at hv; exact (Option.some.inj hv).symm
          · rw [upd_ne _ _ hff] at hv; exact K.rd_eq _ _ _ _ hk hu hv
        · rw [upd_ne _ _ h] at hk'; exact K.rd_eq _ _ _ _ hk' hu hv
    | ins k p hk hall =>
      have st := StepP.ins (C := C) (D := D) S0.abs k p.toP (absPd_some hk)
      split
      · rename_i hu
        have hg : getF p = p.sn :=
          (getF_eq hf4 hf5 hR K hk hall hu).trans (J.xun k p.toP (absPd_some hk) hu).2.2.2.symm
        refine ⟨?_, ?_⟩
        · split at st
          · show ReachP C D ⟨insP S0.s p.x p.b (getF p), absPd (upd S0.pf k none)⟩
            rw [hg, absPd_upd]; exact .step hP st
          · rename_i hn; exact absurd hu hn
        · constructor
          · intro k' p' f hk' hr
            dsimp only at hk'
            by_cases h : k' = k
            · subst h; simp at hk'
            · rw [upd_ne _ _ h] at hk'; exact K.rd_nf _ _ _ hk' hr
          · intro k' p' f v hk' hu' hv
            dsimp only at hk' hu' ⊢
            by_cases h : k' = k
            · subst h; simp at hk'
            · rw [upd_ne _ _ h] at hk'
              have hx : p'.x ≠ p.x := by
                intro he; rw [he] at hu'; simp [insP] at hu'
              have hu0 : S0.s.rs p'.x = .untouched := by
                have : (insP S0.s p.x p.b (getF p)).rs p'.x = S0.s.rs p'.x := by
                  show upd S0.s.rs p.x (.moved p.b) p'.x = S0.s.rs p'.x
                  rw [upd_ne _ _ hx]
                rw [← this]; exact hu'
              have hb : p'.x ≠ p.b := by
                intro he
                have hl : S0.s.live p'.x := J.xlive k' p'.toP (absPd_some hk')
                rw [he] at hl
                exact (J.bfree k p.toP (absPd_some hk)).1 hl
              show v = upd S0.s.fld p.b (getF p) p'.x f
              rw [upd_ne _ _ hb]
              exact K.rd_eq _ _ _ _ hk' hu0 hv
      · rename_i hu
        refine ⟨?_, K.drop k⟩
        split at st
        · rename_i h'; exact absurd h' hu
        · show ReachP C D ⟨S0.s, absPd (upd S0.pf k none)⟩
          rw [absPd_upd]; exact .step hP st

/-- Every reachable state is a reachable state of the base model (so T1 to T6 hold). -/
theorem ReachF.reach (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SF} (h : ReachF C D S) :
    Reach C D S.s := ((h.sim hf4 hf5).1).reach hf4 hf5

/-- **AD3 removed.** A complete field-by-field copy of an object whose header is still
untouched holds exactly the object's fields now, which are its fields at the copy's start. -/
theorem copyF_exact (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SF} (h : ReachF C D S)
    {k : Cid} {p : PendF} (hk : S.pf k = some p) (hall : ∀ f, f < C.nf → p.rd f ≠ none)
    (hu : S.s.rs p.x = .untouched) : getF p = S.s.fld p.x ∧ getF p = p.sn := by
  obtain ⟨hP, K⟩ := h.sim hf4 hf5
  obtain ⟨hR, J⟩ := hP.sim hf4 hf5
  have h1 := getF_eq hf4 hf5 hR K hk hall hu
  exact ⟨h1, h1.trans (J.xun k p.toP (absPd_some hk) hu).2.2.2.symm⟩

/-- Racing field-by-field copies of one object agree while its header is untouched (whichever
installs, the result is the same). -/
theorem copyF_agree (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SF} (h : ReachF C D S)
    {k k' : Cid} {p p' : PendF} (hk : S.pf k = some p) (hk' : S.pf k' = some p')
    (hx : p'.x = p.x) (hall : ∀ f, f < C.nf → p.rd f ≠ none)
    (hall' : ∀ f, f < C.nf → p'.rd f ≠ none) (hu : S.s.rs p.x = .untouched) :
    getF p = getF p' := by
  rw [(copyF_exact hf4 hf5 h hk hall hu).1, (copyF_exact hf4 hf5 h hk' hall' (hx ▸ hu)).1, hx]

/-- The fields read so far by a copy of an untouched object are the object's fields now: a
store (by a thread or a handler) never lands between two reads of one copy while the header
is untouched. -/
theorem readF_exact (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SF} (h : ReachF C D S)
    {k : Cid} {p : PendF} (hk : S.pf k = some p) (hu : S.s.rs p.x = .untouched) {f : Nat}
    {v : Ref} (hv : p.rd f = some v) : v = S.s.fld p.x f :=
  (h.sim hf4 hf5).2.rd_eq k p f v hk hu hv

/-- `frozen` in this model: in the copy phase, no base step (a handler's store included)
changes the fields of an untouched, marked object of the evacuation set. -/
theorem frozenF (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SF} (h : ReachF C D S) {l : Lbl}
    {s' : St} (hst : Step C D S.s l s') {x : Nat} (hcp : S.s.cp = .copy)
    (hev : S.s.ev (C.reg x)) (hm : S.s.mark x) (hu : S.s.rs x = .untouched) :
    s'.fld x = S.s.fld x :=
  frozen hf4 hf5 (h.reach hf4 hf5) hst hcp hev hm hu

/-- In the copy phase every mutator access to an object of the evacuation set, by a thread or
by a handler, goes to a pinned object (T1): a store never reaches an object a copy may still
install. -/
theorem storeF_pinned (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SF} (h : ReachF C D S)
    {l : Lbl} {s' : St} (hst : Step C D S.s l s') {a : Nat} (ha : l.mu a)
    (hcp : S.s.cp = .copy) (hev : S.s.ev (C.reg a)) : S.s.rs a = .pinned :=
  (T1 hf4 hf5 (h.reach hf4 hf5) hst ha).2.2 (.inl hcp) hev

end

end Binman
