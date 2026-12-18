import Binman.CRAlloc
import Binman.Theorems

/-! # T1 to T6 with white allocation on unacknowledged CPUs

The safety theorems of `Theorems.lean`, unchanged in statement, for every state reachable under
`StepW` (the base steps plus `alW`). The proofs are those of `Theorems.lean`, with the
invariants taken from `Inv.ofReachW`. T1 and T5 speak about a base step from such a state; an
`alW` step has the empty label (`T1W_alW`). T6 takes the invariant itself (`T6W`). -/

namespace Binman

open Classical

variable {C : Cfg} {D : Design} {s : St}

theorem T1W (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s' : St} {l : Lbl} (hR : ReachW C D s)
    (hst : Step C D s l s') {a : Nat} (ha : l.mu a) :
    s.live a ∧ ¬ s.moved a ∧ ((s.cp = .copy ∨ s.cp = .done) → s.ev (C.reg a) → s.rs a = .pinned) := by
  obtain ⟨E, I⟩ := Inv.ofReachW hf4 hf5 hR
  cases hst
  case ld t h i f j a' e o hc hi _ hs =>
    have ha' : a = a' := ha
    subst ha'
    have h1 := I.le.2.1 t i; have h2 := I.ok.2.1 t i; have h3 := I.fslot t i hi
    rw [hs] at h1 h2 h3
    exact use_ok E hc.1 h1 h3 h2
  case st t h i f j a' e o hc hi _ hs _ =>
    have ha' : a = a' := ha
    subst ha'
    have h1 := I.le.2.1 t i; have h2 := I.ok.2.1 t i; have h3 := I.fslot t i hi
    rw [hs] at h1 h2 h3
    exact use_ok E hc.1 h1 h3 h2
  case pkP t k e o hc hd _ hk =>
    have ha' : a = C.tid t := ha
    subst ha'
    have hc' := slot_cur E I hc.1 (hd k) hk
    have T := TInv.ofReachW hf4 hf5 hR
    refine ⟨hc'.1, fun ⟨b, hb⟩ => T t (Classical.byContradiction fun hn => by rw [I.rsun _ hn] at hb; cases hb),
      fun _ hev => absurd hev (T t)⟩
  case wk t w k e o _ _ _ hw hdk hk =>
    have ha' : a = C.tid t := ha
    subst ha'
    have hc' := slot_cur E I hw hdk hk
    have T := TInv.ofReachW hf4 hf5 hR
    refine ⟨hc'.1, fun ⟨b, hb⟩ => T t (Classical.byContradiction fun hn => by rw [I.rsun _ hn] at hb; cases hb),
      fun _ hev => absurd hev (T t)⟩
  case hl t h a' f j sr v w hp =>
    have ha' : a = a' := ha
    subst ha'
    obtain ⟨e, o, hsr⟩ := I.psrc.2 t h a f j sr v w hp
    have h1 := (I.le.2.2.2.2 t h a f j sr v w hp).1
    have h2 := (I.ok.2.2.2.2 t h a f j sr v w hp).1
    have h3 := (I.fheal t h a f j sr v w hp).1
    rw [hsr] at h1 h2 h3
    exact use_ok E (E.pend t h (by rw [hp]; simp)) h1 h3 h2
  all_goals exact False.elim ha

/-- **T2**: everything reachable from the roots is live (never freed); once marking has ended,
everything reachable is marked or was allocated in this cycle; at the end of marking and at the
choice of the evacuation set, everything reachable is marked. -/
theorem T2W (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hR : ReachW C D s) :
    (∀ x, Rch C s x → s.live x) ∧
    (postMark s → ∀ x, Rch C s x → s.mark x ∨ s.young (C.reg x)) ∧
    ((s.cp = .ended ∨ s.cp = .chosen) → ∀ x, Rch C s x → s.mark x) := by
  obtain ⟨E, I⟩ := Inv.ofReachW hf4 hf5 hR
  exact ⟨I.live, I.post, fun hcp => RInv.rch_fin E I hcp⟩

/-- **T3**: the references a runnable context holds after the barrier (its non-deep slots) denote
the object at their address, so two of them denote the same object iff their addresses are
equal; in every phase. -/
theorem T3W (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hR : ReachW C D s) {t i j a1 e1 o1 a2 e2 o2 : Nat}
    (hr : s.runs C t) (hi : ¬ s.deep t i) (hj : ¬ s.deep t j)
    (h1 : s.slot t i = .ptr a1 e1 o1) (h2 : s.slot t j = .ptr a2 e2 o2) :
    s.oid a1 = o1 ∧ s.oid a2 = o2 ∧ (o1 = o2 ↔ a1 = a2) := by
  obtain ⟨E, I⟩ := Inv.ofReachW hf4 hf5 hR
  have c1 := slot_cur E I hr hi h1
  have c2 := slot_cur E I hr hj h2
  have ho1 := I.oidref _ (.inl (.inl ⟨t, i, hr.1, rfl⟩)) a1 e1 o1 h1
  have ho2 := I.oidref _ (.inl (.inl ⟨t, j, hr.1, rfl⟩)) a2 e2 o2 h2
  rw [c1.2.1] at ho1; rw [c2.2.1] at ho2
  exact ⟨ho1, ho2, fun h => I.oidinj a1 a2 c1.2.2.1 c2.2.2.1 (by rw [ho1, ho2, h]),
    fun h => by rw [← ho1, ← ho2, h]⟩

/-- **T4**: when the counter rule (fix F5) declares marking ended, everything reachable is
marked, no context is between a load and its push, and every grey entry is marked. -/
theorem T4W (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hR : ReachW C D s) (h2 : s.rstage = 2)
    (hra : ∀ t, t < C.nt → s.rack t) (hc : ∀ c, c < C.nc → s.cnt c = s.r0 c)
    (hcc : s.ccnt = s.rc0) :
    (∀ x, Rch C s x → s.mark x) ∧ noSlow s ∧ entMarked C s := by
  obtain ⟨E, I⟩ := Inv.ofReachW hf4 hf5 hR
  have htr : s.cp = .trace := E.stage (by omega)
  have hm : isMark s.ep := E.parity.1 (.inr (.inl htr))
  have hnd : ¬ dirty C s := by
    rintro (⟨c, hc', h⟩ | h)
    · exact h (hc c hc')
    · exact h hcc
  have hfin : entMarked C s ∧ noSlow s := by
    rcases I.r2 h2 with hd | ⟨he, hs⟩
    · exact absurd hd hnd
    · refine ⟨he, fun t k a f j sr v hp => ?_⟩
      have hr := E.pend t k (by rw [hp]; simp)
      exact hs t k a f j sr v hp (hra t hr.1)
  exact ⟨I.rch_marked hm hfin.1 hfin.2 (E.st2 h2) (E.hs (.inl htr)).2, hfin.2, hfin.1⟩

/-- **T5**: no step touches a freed address: every object whose data a mutator or the collector
accesses, and every object whose header is read or compare-and-swapped, is live. -/
theorem T5W (hf4 : D.f4 = true) (hf5 : D.f5 = true) {s' : St} {l : Lbl} (hR : ReachW C D s)
    (hst : Step C D s l s') {a : Nat} (ha : l.mu a ∨ l.co a ∨ l.hd a) : s.live a := by
  obtain ⟨E, I⟩ := Inv.ofReachW hf4 hf5 hR
  have S := ScanInv.ofReachW hf4 hf5 hR
  have slotL : ∀ {t i e o}, t < C.nt → s.slot t i = .ptr a e o → s.live a := fun ht h =>
    I.live_of_lref (.inl (.inl ⟨_, _, ht, rfl⟩)) h
  have clL : ∀ {c k e o}, c < C.nc → s.cl c k = .ptr a e o → s.live a := fun hc h =>
    I.live_of_lref (.inl (.inr (.inl ⟨_, _, hc, rfl⟩))) h
  rcases ha with ha | ha | ha
  · exact (T1W hf4 hf5 hR hst ha).1
  · cases hst
    case tr x _ hq _ _ =>
      have ha' : a = x := ha
      subst ha'; exact I.live a (Rch.ofEntry (.inl hq))
    case trM x _ _ hq _ =>
      have ha' : a = x := ha
      subst ha'; exact I.live a (Rch.ofEntry (.inl hq))
    case trR x f _ hsc _ _ _ =>
      have ha' : a = x := ha
      subst ha'; exact I.live a (Rch.ofEntry (.inl (S.scan a hsc).2.1))
    case trC x f v _ hsc _ =>
      have ha' : a = x := ha
      subst ha'; exact I.live a (Rch.ofEntry (.inl (S.scan a hsc).2.1))
    case trE x _ hsc _ _ =>
      have ha' : a = x := ha
      subst ha'; exact I.live a (Rch.ofEntry (.inl (S.scan a hsc).2.1))
    case cpy x b _ hev hmx _ _ _ _ =>
      have ha' : a = x := ha
      subst ha'; exact (I.markL a hmx).resolve_right (fun h => h.2 hev)
    all_goals exact False.elim ha
  · cases hst
    case sl t h a' f j sr x e o hp =>
      have ha' : a = x := ha
      subst ha'
      exact I.live_of_lref (.inl (.inr (.inr (.inl ⟨t, h, a', f, j, sr, _,
        (E.pend t h (by rw [hp]; simp)).1, hp, .inr rfl⟩)))) rfl
    case rb t k i j hc _ _ =>
      obtain ⟨e, o, hr | hr⟩ := ha
      · exact slotL hc.1.1 hr.symm
      · exact clL hc.1.2.2.1 hr.symm
    case frT t i hc _ =>
      obtain ⟨e, o, hr⟩ := ha; exact slotL hc.1.1 hr.symm
    case frC t i ht _ =>
      obtain ⟨e, o, hr⟩ := ha; exact slotL ht hr.symm
    case ck t Dp ht _ hcn _ _ _ _ _ =>
      obtain ⟨e, o, ⟨i, _, hr⟩ | ⟨_, k, hr⟩⟩ := ha
      · exact slotL ht hr
      · exact clL hcn hr
    case cAck c hc _ =>
      obtain ⟨e, o, _, k, hr⟩ := ha; exact clL hc hr
    case res t c Dp ht _ _ _ hc _ _ =>
      obtain ⟨e, o, ⟨_, i, _, hr⟩ | ⟨_, k, hr⟩⟩ := ha
      · exact slotL ht hr
      · exact clL hc hr
    case scP t ht _ _ _ =>
      obtain ⟨e, o, i, hr⟩ := ha; exact slotL ht hr
    case tr x _ hq _ _ =>
      obtain ⟨_, f, a', e, o, hf, _, ha'⟩ := ha
      subst ha'
      exact I.live_of_lref (.inr ⟨x, f, Rch.ofEntry (.inl hq), hf⟩) rfl
    case trC x f v _ hsc hcr =>
      obtain ⟨e, o, hv, _⟩ := ha
      exact ((S.scan x hsc).2.2.2.2 f v hcr).2.2.2.2 a e o hv
    case ins x b hco =>
      have ha' : a = x := ha
      subst ha'; exact (I.cop a b hco).2.2.1
    case wk t w k e o _ _ _ hw hdk hk =>
      obtain ⟨e', o', i, hi⟩ := ha
      exact I.live_of_lref (.inr ⟨C.tid t, i, (slot_cur E I hw hdk hk).2.2.1, hi⟩) rfl
    all_goals exact False.elim ha

/-- **T6** (rule F-2): a slow path is entered with the mask of the current phase or of the one
before; the slow path does not read the mask at all (its result is the same whatever the masks
are), and it preserves the whole invariant. -/
theorem F6_noentW (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hR : ReachW C D s) :
    ¬ isMark s.ep → ∀ x, ¬ Entry C s x :=
  (Inv.ofReachW hf4 hf5 hR).r.noent

/-- After a handshake completes, the values held by contexts are current, except the value a
load in flight has just read: the non-deep slots of unparked threads, the closures of every CPU,
the source of every load in flight, and both the source and the healed value of every heal in
flight all carry the current epoch. -/
theorem held_currentW (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hR : ReachW C D s)
    (hcp : s.cp = .trace ∨ s.cp = .ended ∨ s.cp = .chosen ∨ s.cp = .copy ∨ s.cp = .done) :
    (∀ t i a e o, t < C.nt → ¬ s.parked t → ¬ s.deep t i → s.slot t i = .ptr a e o → e = s.ep) ∧
    (∀ c k a e o, c < C.nc → s.cl c k = .ptr a e o → e = s.ep) ∧
    (∀ t h a f j sr v, s.pc t h = .slow a f j sr v → ∀ b e o, sr = .ptr b e o → e = s.ep) ∧
    (∀ t h a f j sr v w, s.pc t h = .heal a f j sr v w →
      (∀ b e o, sr = .ptr b e o → e = s.ep) ∧ (∀ b e o, w = .ptr b e o → e = s.ep)) := by
  obtain ⟨E, I⟩ := Inv.ofReachW hf4 hf5 hR
  have hs := E.hs hcp
  refine ⟨fun t i a e o ht hp hd he => ?_, fun c k a e o hc he => ?_,
    fun t h a f j sr v hp b e o he => ?_, fun t h a f j sr v w hp => ⟨fun b e o he => ?_,
      fun b e o he => ?_⟩⟩
  · have h1 := I.le.2.1 t i; have h3 := I.fslot t i hd
    rw [hs.1 t ht hp] at h3; rw [he] at h1 h3; simp only [EpLe, EpGe] at h1 h3; omega
  · have h1 := I.le.2.2.1 c k; have h3 := I.fcl c k
    rw [hs.2 c hc] at h3; rw [he] at h1 h3; simp only [EpLe, EpGe] at h1 h3; omega
  · have hr := E.pend t h (by rw [hp]; simp)
    have h1 := (I.le.2.2.2.1 t h a f j sr v hp).1; have h3 := I.fslow t h a f j sr v hp
    rw [hs.1 t hr.1 hr.2.1] at h3; rw [he] at h1 h3; simp only [EpLe, EpGe] at h1 h3; omega
  · have hr := E.pend t h (by rw [hp]; simp)
    have h1 := (I.le.2.2.2.2 t h a f j sr v w hp).1; have h3 := (I.fheal t h a f j sr v w hp).1
    rw [hs.1 t hr.1 hr.2.1] at h3; rw [he] at h1 h3; simp only [EpLe, EpGe] at h1 h3; omega
  · have hr := E.pend t h (by rw [hp]; simp)
    have h1 := (I.le.2.2.2.2 t h a f j sr v w hp).2; have h3 := (I.fheal t h a f j sr v w hp).2
    rw [hs.1 t hr.1 hr.2.1] at h3; rw [he] at h1 h3; simp only [EpLe, EpGe] at h1 h3; omega

/-- An `alW` step has the empty label: it touches no address through a mutator access, a header
access or a collector access, so T1 and T5 have nothing to say about it. -/
theorem alW_label (a : Nat) : ¬ ({} : Lbl).mu a ∧ ¬ ({} : Lbl).hd a ∧ ¬ ({} : Lbl).co a :=
  ⟨id, id, id⟩

/-- **T6** for `StepW`-reachable states. -/
theorem T6W (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hR : ReachW C D s) {t : Nat} {h : Bool}
    {a f j : Nat} {sr : Ref} {x e o : Nat} (hp : s.pc t h = .slow a f j sr (.ptr x e o)) :
    (s.seen t + 1 = s.ep ∨ s.seen t = s.ep) ∧
    (∀ m : Nat → Nat, slSt C { s with seen := m } t h a f j sr x e o =
      { slSt C s t h a f j sr x e o with seen := m }) ∧
    Inv C (slSt C s t h a f j sr x e o) :=
  T6 (D := D) hf4 hf5 (Inv.ofReachW hf4 hf5 hR) hp

end Binman
