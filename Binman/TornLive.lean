import Binman.TornAb
import Binman.HandshakeB

/-!
# Torn reads held in a register: handshakes and marking still end under TB-L

Liveness of the register system of torn reads (`StepRG`) under rule TB-L. The argument reduces
to the base theorems (`mark_ends`, `hs_ends`, `hs3_ends`) applied to a base run built from the
images of the register run: every step of the register system is, on images, a base step, a
stutter (a successful `validate`), or an abandon (a failed `validate` after a slow-path verdict).
Under TB-L the abandons stop while a phase lasts (`AbFin`), at most `nt` stutters come in a row
(each closes a window, `opn`), so deleting the stutters leaves a base run of reachable states
(`compress`), and the fairness the base theorems need on it is derived from fairness of the
register system (see `MFairRG`, `HFairRG`).
-/

namespace Binman

open Classical

noncomputable section

variable {C : Cfg} {D : Design}

variable (C D) in
/-- An infinite run of the register system from a reachable state. -/
def RunRG (ρ : Nat → SRG) : Prop :=
  ReachRG C D (ρ 0) ∧ ∀ n, ∃ l, StepRG C D (ρ n) l (ρ (n + 1))

theorem RunRG.reach {ρ : Nat → SRG} (hr : RunRG C D ρ) : ∀ m, ReachRG C D (ρ m)
  | 0 => hr.1
  | m + 1 => let ⟨_, h⟩ := hr.2 m; .step (RunRG.reach hr m) h

/-- The step from `S` to `S'` is a failed `validate` after a slow-path verdict. -/
def SlowFail (S S' : SRG) : Prop :=
  ∃ t r, S.rg t = some r ∧ r.b = false ∧ S'.rg t = none ∧ S'.s = S.s

/-- The number of open windows among threads `< k`. -/
def opn (rg : Nat → Option RW) : Nat → Nat
  | 0 => 0
  | k + 1 => opn rg k + (if (rg k).isSome then 1 else 0)

section opn

variable {rg rg' : Nat → Option RW} {t : Nat} {r : RW}

theorem opn_le (h' : rg' t = none) (ho : ∀ u, u ≠ t → rg' u = rg u) : ∀ k, opn rg' k ≤ opn rg k
  | 0 => Nat.le_refl _
  | k + 1 => by
    have ih := opn_le h' ho k
    simp only [opn]
    by_cases hk : k = t
    · subst hk; simp only [h', Option.isSome_none, Bool.false_eq_true, ite_false]; omega
    · rw [ho k hk]; omega

theorem opn_lt (h : rg t = some r) (h' : rg' t = none) (ho : ∀ u, u ≠ t → rg' u = rg u) :
    ∀ k, t < k → opn rg' k < opn rg k
  | 0, hk => absurd hk (by omega)
  | k + 1, hk => by
    simp only [opn]
    by_cases hkt : k = t
    · subst hkt; have := opn_le h' ho k; simp [h, h']; omega
    · have ih := opn_lt h h' ho k (by omega); rw [ho k hkt]; omega

end opn

/-- On images, a step of the register system is a base step, a stutter that closes a window,
or a failed `validate` after a slow-path verdict. -/
theorem StepRG.cls {S S' : SRG} {l : Lbl} (R : RegOK C S.rg S.s) (h : StepRG C D S l S') :
    (∃ l', Step C D S.img l' S'.img) ∨
      (S'.img = S.img ∧ opn S'.rg C.nt < opn S.rg C.nt) ∨ SlowFail S S' := by
  cases h with
  | base l s' hs => exact .inl ⟨l, comm hs R⟩
  | rl t h i f j a e o h0 hc hi hj hs =>
    left; refine ⟨{ mu := fun y => y = a }, ?_⟩; unfold SRG.img; dsimp only; rw [fill_rl h0]
    exact Step.ld _ t h i f j a e o ((fillM_ctx h0).2 hc) hi hj (by simp [fS_none h0, hs])
  | rv t r e =>
    right; left
    exact ⟨fill_rv e (R t r e).2.2, opn_lt e (by simp [upd]) (fun u hu => by simp [upd, hu]) C.nt
      (R t r e).1.1.1⟩
  | rx t r e =>
    cases hb : r.b with
    | false => exact .inr (.inr ⟨t, r, e, hb, by simp [upd], by simp [failR, hb]⟩)
    | true =>
      left; refine ⟨{}, ?_⟩; unfold SRG.img; dsimp only; rw [fill_rx_fast e hb]
      obtain ⟨hc, hj, _⟩ := R t r e
      exact Step.nul _ t r.h r.j (by simpa [St.ctxOK, St.runs, fP_some e, hb] using hc) hj

/-! ## Deleting stutters -/

theorem chain {σ : Nat → St} {a b : Nat} (H : ∀ j, a ≤ j → j < b → σ (j + 1) = σ j) :
    ∀ j, a ≤ j → j ≤ b → σ j = σ b := by
  intro j hj hjb
  obtain ⟨d, rfl⟩ : ∃ d, b = j + d := ⟨b - j, by omega⟩
  induction d generalizing j with
  | zero => rfl
  | succ d ih =>
    rw [← H j hj (by omega), show j + (d + 1) = j + 1 + d by omega]
    exact ih (j + 1) (by omega) (fun k hk1 hk2 => H k (by omega) (by omega)) (by omega)

/-- A sequence in which, from `N` on, every stretch of stutters ends in a base step has a
subsequence that is a base run and that agrees with the sequence between its indices. -/
theorem compress {σ : Nat → St} {N : Nat}
    (H : ∀ m, N ≤ m → ∃ m', m ≤ m' ∧ (∃ l, Step C D (σ m') l (σ (m' + 1))) ∧
      ∀ j, m ≤ j → j < m' → σ (j + 1) = σ j) :
    ∃ f : Nat → Nat, N ≤ f 0 ∧ (∀ k, f k < f (k + 1)) ∧
      (∀ k, ∃ l, Step C D (σ (f k)) l (σ (f k + 1))) ∧
      (∀ k j, f k < j → j ≤ f (k + 1) → σ j = σ (f (k + 1))) := by
  obtain ⟨g, hg⟩ : ∃ g : Nat → Nat, ∀ m, N ≤ m → m ≤ g m ∧
      (∃ l, Step C D (σ (g m)) l (σ (g m + 1))) ∧ ∀ j, m ≤ j → j < g m → σ (j + 1) = σ j :=
    ⟨fun m => if h : N ≤ m then Classical.choose (H m h) else m, fun m hm => by
      simp only [hm, ↓reduceDIte]; exact Classical.choose_spec (H m hm)⟩
  obtain ⟨f, hf0, hfs⟩ : ∃ f : Nat → Nat, f 0 = g N ∧ ∀ k, f (k + 1) = g (f k + 1) :=
    ⟨fun k => Nat.rec (g N) (fun _ fk => g (fk + 1)) k, rfl, fun _ => rfl⟩
  have hN : ∀ k, N ≤ f k := by
    intro k; induction k with
    | zero => rw [hf0]; exact (hg N (Nat.le_refl _)).1
    | succ k ih => rw [hfs]; exact Nat.le_trans (by omega) (hg (f k + 1) (by omega)).1
  refine ⟨f, hN 0, fun k => ?_, fun k => ?_, fun k j h1 h2 => ?_⟩
  · rw [hfs]; exact Nat.lt_of_lt_of_le (by omega) (hg (f k + 1) (by have := hN k; omega)).1
  · induction k with
    | zero => rw [hf0]; exact (hg N (Nat.le_refl _)).2.1
    | succ k _ => rw [hfs]; exact (hg (f k + 1) (by have := hN k; omega)).2.1
  · rw [hfs] at h2 ⊢
    exact chain (hg (f k + 1) (by have := hN k; omega)).2.2 j (by omega) h2

section transfer

variable {σ : Nat → St} {f : Nat → Nat} (hmono : ∀ k, f k < f (k + 1))
  (hbt : ∀ k j, f k < j → j ≤ f (k + 1) → σ j = σ (f (k + 1)))
include hmono hbt

omit hbt in
theorem f_ge (k : Nat) : f 0 + k ≤ f k := by
  induction k with
  | zero => omega
  | succ k ih => have := hmono k; omega

omit hbt in
theorem f_le {K K' : Nat} (h : K ≤ K') : f K ≤ f K' := by
  obtain ⟨d, rfl⟩ : ∃ d, K' = K + d := ⟨K' - K, by omega⟩
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih => exact Nat.le_trans (ih (by omega)) (Nat.le_of_lt (hmono _))

theorem cover {K j : Nat} (hj : f K < j) : ∃ k, K < k ∧ σ j = σ (f k) := by
  have hge := f_ge hmono j
  obtain ⟨i, hi1, _, hi3, hi4⟩ := first_change (P := fun i => f i < j) hj (by omega)
    (show K ≤ j by have := f_ge hmono K; omega)
  exact ⟨i + 1, by omega, hbt i j hi3 (by omega)⟩

theorem cover' {K j : Nat} (hj : f K ≤ j) : ∃ k, K ≤ k ∧ σ j = σ (f k) := by
  rcases Nat.lt_or_eq_of_le hj with h | h
  · obtain ⟨k, hk, e⟩ := cover hmono hbt h; exact ⟨k, by omega, e⟩
  · exact ⟨K, Nat.le_refl _, by rw [h]⟩

theorem ev_transfer {E : St → Prop} {K : Nat} (hK : ∀ k, K ≤ k → E (σ (f k))) :
    ∀ m, f K ≤ m → E (σ m) := fun _ hm =>
  let ⟨k, hk, e⟩ := cover' hmono hbt hm; e ▸ hK k hk

/-- Weak fairness of an action whose effect is a property of the next state carries over to the
subsequence. -/
theorem wf_transfer {E P : St → Prop} (hw : WFair (fun n => E (σ n)) (fun n => P (σ (n + 1)))) :
    WFair (fun k => E (σ (f k))) (fun k => P (σ (f (k + 1)))) := by
  rintro ⟨K, hK⟩ K0
  obtain ⟨n, hn, hP⟩ := hw ⟨f K, ev_transfer hmono hbt hK⟩ (f (max K K0))
  obtain ⟨k, hk, e⟩ := cover hmono hbt (show f (max K K0) < n + 1 by omega)
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  refine ⟨k', by omega, ?_⟩
  show P (σ (f (k' + 1))); rw [← e]; exact hP

/-- Weak fairness of an action whose effect is a change `F` of the state carries over, if `F`
changes every state where the action is enabled. -/
theorem wf_transfer_rel {E : St → Prop} {F : St → St} (hF : ∀ s, E s → F s ≠ s)
    (hw : WFair (fun n => E (σ n)) (fun n => σ (n + 1) = F (σ n))) :
    WFair (fun k => E (σ (f k))) (fun k => σ (f (k + 1)) = F (σ (f k))) := by
  rintro ⟨K, hK⟩ K0
  have hE := ev_transfer hmono hbt hK
  obtain ⟨n, hn, hP⟩ := hw ⟨f K, hE⟩ (f (max K K0))
  have hge := f_ge hmono (n + 1)
  obtain ⟨i, hi1, _, hi3, hi4⟩ := first_change (P := fun i => f i ≤ n)
    (show f (max K K0) ≤ n by omega) (show ¬ f (n + 1) ≤ n by omega)
    (show max K K0 ≤ n + 1 by have := f_ge hmono (max K K0); omega)
  rcases Nat.lt_or_eq_of_le hi3 with hlt | heq
  · exfalso
    have e1 := hbt i n hlt (by omega)
    have e2 := hbt i (n + 1) (by omega) (by omega)
    have hK' := f_le hmono (show K ≤ max K K0 by omega)
    exact hF _ (hE n (by omega)) (by rw [← hP, e1, e2])
  · refine ⟨i, by omega, ?_⟩
    show σ (f (i + 1)) = F (σ (f i))
    rw [← hbt i (f i + 1) (by omega) (hmono i), heq]; exact hP

/-- A property of every step carries over to the subsequence. -/
theorem rel_transfer {Q : St → St → Prop} (hQ : ∀ n, Q (σ n) (σ (n + 1))) (k : Nat) :
    Q (σ (f k)) (σ (f (k + 1))) := by
  rw [← hbt k (f k + 1) (by omega) (hmono k)]; exact hQ (f k)

end transfer

/-! ## Fairness carried over to the subsequence -/

theorem trSt_ne {s : St} {x : Nat} (hq : s.q x) : trSt s x ≠ s := by
  intro e
  dsimp only [trSt] at e
  split at e
  · have := congrArg (fun s => s.q x) e; simp [upd] at this; exact this hq
  · rename_i hm
    have := congrArg (fun s => s.mark x) e; simp [upd] at this; exact hm this


section compressed

variable {σ : Nat → St} {f : Nat → Nat} (hmono : ∀ k, f k < f (k + 1))
  (hbt : ∀ k j, f k < j → j ≤ f (k + 1) → σ j = σ (f (k + 1)))
include hmono hbt

theorem MFair.compress (M : MFair C D σ) : MFair C D (fun k => σ (f k)) where
  sl t h a f' j sr x e o := wf_transfer hmono hbt (E := fun s => s.pc t h = .slow a f' j sr (.ptr x e o))
    (P := fun s => s.pc t h ≠ .slow a f' j sr (.ptr x e o)) (M.sl t h a f' j sr x e o)
  hl t h a f' j sr v w := wf_transfer hmono hbt (E := fun s => s.pc t h = .heal a f' j sr v w)
    (P := fun s => s.pc t h ≠ .heal a f' j sr v w) (M.hl t h a f' j sr v w)
  frC t i ht := wf_transfer hmono hbt (E := fun s => s.deep t i) (P := fun s => ¬ s.deep t i)
    (M.frC t i ht)
  scP t ht := wf_transfer hmono hbt
    (E := fun s => s.parked t ∧ s.seen t < s.ep ∧ ∀ i, ¬ s.deep t i) (P := fun s => s.seen t = s.ep)
    (M.scP t ht)
  fl c hc := wf_transfer hmono hbt (E := fun _ => True) (P := fun s => ∀ x, ¬ s.buf c x) (M.fl c hc)
  tr x := wf_transfer_rel hmono hbt (E := fun s => s.cp = .trace ∧ s.q x ∧ s.sc = none)
    (F := fun s => trSt s x) (fun _ hs => trSt_ne hs.2.1) (M.tr x)
  rS := wf_transfer hmono hbt (E := fun s => s.cp = .trace ∧ s.rstage = 0) (P := fun s => s.rstage = 1)
    M.rS
  rB5 c hc := wf_transfer hmono hbt (E := fun s => s.rstage = 1 ∧ ∀ x, ¬ s.buf c x)
    (P := fun s => s.rbuf c) (M.rB5 c hc)
  rQ5 := wf_transfer hmono hbt (E := fun s => s.rstage = 1 ∧ (∀ c, c < C.nc → s.rbuf c) ∧
      (∀ x, ¬ s.q x) ∧ ∀ t, t < C.nt → s.seen t = s.ep ∧ ∀ i, ¬ s.deep t i)
    (P := fun s => s.rstage = 2) M.rQ5
  rA5 t ht := wf_transfer hmono hbt (E := fun s => s.rstage = 2 ∧
      (s.parked t ∨ (s.pc t false = .idle ∧ s.pc t true = .idle))) (P := fun s => s.rack t) (M.rA5 t ht)
  rE5 := wf_transfer hmono hbt (E := fun s => rE5En C D s) (P := fun s => s.cp = .ended) M.rE5
  rX := wf_transfer hmono hbt (E := fun s => RFail C s) (P := fun s => s.rstage = 0) M.rX

theorem HFair.compress (M : HFair C D σ) : HFair C D (fun k => σ (f k)) where
  sl t h a f' j sr x e o := wf_transfer hmono hbt (E := fun s => s.pc t h = .slow a f' j sr (.ptr x e o))
    (P := fun s => s.pc t h ≠ .slow a f' j sr (.ptr x e o)) (M.sl t h a f' j sr x e o)
  hl t h a f' j sr v w := wf_transfer hmono hbt (E := fun s => s.pc t h = .heal a f' j sr v w)
    (P := fun s => s.pc t h ≠ .heal a f' j sr v w) (M.hl t h a f' j sr v w)
  frC t i ht := wf_transfer hmono hbt (E := fun s => s.deep t i) (P := fun s => ¬ s.deep t i)
    (M.frC t i ht)
  ck t ht := wf_transfer hmono hbt (E := fun s => ckEn C s t) (P := fun s => s.seen t = s.ep) (M.ck t ht)
  cAck c hc := wf_transfer hmono hbt (E := fun s => cAckEn C s c) (P := fun s => s.cseen c = s.ep)
    (M.cAck c hc)
  h1c := wf_transfer hmono hbt (E := fun s => s.cp = .h1wait ∧ s.hsDone C) (P := fun s => s.cp = .trace)
    M.h1c
  h3c := wf_transfer hmono hbt (E := fun s => s.cp = .h3wait ∧ s.hsDone C) (P := fun s => s.cp = .copy)
    M.h3c

theorem Prio.compress (P : Prio C σ) : Prio C (fun k => σ (f k)) := fun k =>
  rel_transfer hmono hbt (Q := fun s s' => ∀ t h, t < C.nt → ¬ s.parked t → PendOn C s (s.cpu t) →
    s.pc t h = .idle → s'.pc t h = .idle ∧ ¬ s'.parked t ∧ s'.cpu t = s.cpu t) (fun n => P n) k

theorem Abandon.compress (A : Abandon C σ) : Abandon C (fun k => σ (f k)) := fun k =>
  rel_transfer hmono hbt (Q := fun s s' => s.rstage ≠ 0 → s'.rstage = 0 → s'.cp = .ended ∨ RFail C s)
    (fun n => A n) k

theorem Run.compress (h0 : Reach C D (σ (f 0))) (hs : ∀ k, ∃ l, Step C D (σ (f k)) l (σ (f k + 1))) :
    Run C D (fun k => σ (f k)) :=
  ⟨h0, fun k => by
    obtain ⟨l, h⟩ := hs k
    exact ⟨l, by show Step C D (σ (f k)) l (σ (f (k + 1)))
                 rw [← hbt k (f k + 1) (by omega) (hmono k)]; exact h⟩⟩

end compressed

/-! ## Fairness of the register system -/

/-- TB-L for a run: (thr) between windows, infinitely often no window is open on the CPU of
each thread (the thread itself included): the retry loop's back edge holds a safe point, and no
CPU is busy with windows for ever; (ab) while a phase lasts for ever, a `validate` fails after a
slow-path verdict only finitely often. -/
structure TBL (ρ : Nat → SRG) : Prop where
  thr : ∀ u, InfOft (fun n => ∀ t, (ρ n).s.cpu t = (ρ n).s.cpu u → (ρ n).rg t = none)
  ab : ∀ n, (∀ m, n ≤ m → (ρ m).s.cp = (ρ n).s.cp) →
    ∃ N, n ≤ N ∧ ∀ m, N ≤ m → ¬ SlowFail (ρ m) (ρ (m + 1))

variable (C D) in
/-- Fairness, on effects, of the register system's steps that marking needs, with each enabling
condition read on the register system: weak fairness for the collector's steps and the frontier,
and strong fairness for the steps a window blocks (the slow path, the heal, the wave's safe point
of a thread: each needs the thread outside a window). -/
structure MFairRG (ρ : Nat → SRG) : Prop where
  sl : ∀ t h a f j sr x e o, SFair
    (fun n => (ρ n).s.pc t h = .slow a f j sr (.ptr x e o) ∧ (ρ n).rg t = none)
    (fun n => (ρ (n + 1)).s.pc t h ≠ .slow a f j sr (.ptr x e o))
  hl : ∀ t h a f j sr v w, SFair (fun n => (ρ n).s.pc t h = .heal a f j sr v w ∧ (ρ n).rg t = none)
    (fun n => (ρ (n + 1)).s.pc t h ≠ .heal a f j sr v w)
  frC : ∀ t i, t < C.nt → WFair (fun n => (ρ n).s.deep t i) (fun n => ¬ (ρ (n + 1)).s.deep t i)
  scP : ∀ t, t < C.nt → WFair
    (fun n => (ρ n).s.parked t ∧ (ρ n).s.seen t < (ρ n).s.ep ∧ ∀ i, ¬ (ρ n).s.deep t i)
    (fun n => (ρ (n + 1)).s.seen t = (ρ (n + 1)).s.ep)
  fl : ∀ c, c < C.nc → WFair (fun _ => True) (fun n => ∀ x, ¬ (ρ (n + 1)).s.buf c x)
  tr : ∀ x, WFair (fun n => (ρ n).s.cp = .trace ∧ (ρ n).s.q x ∧ (ρ n).s.sc = none)
    (fun n => (ρ (n + 1)).img = trSt (ρ n).img x)
  rS : WFair (fun n => (ρ n).s.cp = .trace ∧ (ρ n).s.rstage = 0)
    (fun n => (ρ (n + 1)).s.rstage = 1)
  rB5 : ∀ c, c < C.nc → WFair (fun n => (ρ n).s.rstage = 1 ∧ ∀ x, ¬ (ρ n).s.buf c x)
    (fun n => (ρ (n + 1)).s.rbuf c)
  rQ5 : WFair (fun n => (ρ n).s.rstage = 1 ∧ (∀ c, c < C.nc → (ρ n).s.rbuf c) ∧
      (∀ x, ¬ (ρ n).s.q x) ∧ ∀ t, t < C.nt → (ρ n).s.seen t = (ρ n).s.ep ∧ ∀ i, ¬ (ρ n).s.deep t i)
    (fun n => (ρ (n + 1)).s.rstage = 2)
  rA5 : ∀ t, t < C.nt → SFair (fun n => (ρ n).s.rstage = 2 ∧
      ((ρ n).s.parked t ∨ ((ρ n).s.pc t false = .idle ∧ (ρ n).s.pc t true = .idle)) ∧
      (ρ n).rg t = none)
    (fun n => (ρ (n + 1)).s.rack t)
  rE5 : WFair (fun n => rE5En C D (ρ n).s) (fun n => (ρ (n + 1)).s.cp = .ended)
  rX : WFair (fun n => RFail C (ρ n).s) (fun n => (ρ (n + 1)).s.rstage = 0)

variable (C D) in
/-- Fairness, on effects, of the register system's steps that the handshakes need (as
`MFairRG`: the checkpoint of a thread needs no window open on its CPU, so it is strongly
fair). -/
structure HFairRG (ρ : Nat → SRG) : Prop where
  sl : ∀ t h a f j sr x e o, SFair
    (fun n => (ρ n).s.pc t h = .slow a f j sr (.ptr x e o) ∧ (ρ n).rg t = none)
    (fun n => (ρ (n + 1)).s.pc t h ≠ .slow a f j sr (.ptr x e o))
  hl : ∀ t h a f j sr v w, SFair (fun n => (ρ n).s.pc t h = .heal a f j sr v w ∧ (ρ n).rg t = none)
    (fun n => (ρ (n + 1)).s.pc t h ≠ .heal a f j sr v w)
  frC : ∀ t i, t < C.nt → WFair (fun n => (ρ n).s.deep t i) (fun n => ¬ (ρ (n + 1)).s.deep t i)
  ck : ∀ t, t < C.nt → SFair
    (fun n => ckEn C (ρ n).s t ∧ ∀ u, (ρ n).s.cpu u = (ρ n).s.cpu t → (ρ n).rg u = none)
    (fun n => (ρ (n + 1)).s.seen t = (ρ (n + 1)).s.ep)
  cAck : ∀ c, c < C.nc → WFair (fun n => cAckEn C (ρ n).s c)
    (fun n => (ρ (n + 1)).s.cseen c = (ρ (n + 1)).s.ep)
  h1c : WFair (fun n => (ρ n).s.cp = .h1wait ∧ (ρ n).s.hsDone C) (fun n => (ρ (n + 1)).s.cp = .trace)
  h3c : WFair (fun n => (ρ n).s.cp = .h3wait ∧ (ρ n).s.hsDone C) (fun n => (ρ (n + 1)).s.cp = .copy)

/-- P21 for the register system: while a checkpoint is pending on a CPU, no idle context on it
starts an operation (a torn read with a slow-path verdict is one: its context is not idle in the
image), and no thread on it parks, exits or migrates. -/
def PrioRG (C : Cfg) (ρ : Nat → SRG) : Prop :=
  ∀ n t h, t < C.nt → ¬ (ρ n).s.parked t → PendOn C (ρ n).s ((ρ n).s.cpu t) →
    (ρ n).img.pc t h = .idle →
    (ρ (n + 1)).img.pc t h = .idle ∧ ¬ (ρ (n + 1)).s.parked t ∧ (ρ (n + 1)).s.cpu t = (ρ n).s.cpu t

/-! ## Images and real states -/

section imgs

variable {rg : Nat → Option RW} {s : St} {t : Nat} {h : Bool}

theorem img_idle (hI : (fillM rg s).pc t h = .idle) : s.pc t h = .idle := by
  cases e : rg t with
  | none => simpa [fP, e] using hI
  | some r =>
    simp only [fillM_pc, fP, e] at hI
    cases hb : r.b
    · simp only [hb, Bool.false_eq_true, ite_false] at hI
      by_cases hh : h = r.h
      · subst hh; simp [upd] at hI
      · simpa [upd, hh] using hI
    · simpa [hb] using hI

theorem img_heal {a f j : Nat} {sr v w : Ref} (hI : (fillM rg s).pc t h = .heal a f j sr v w) :
    s.pc t h = .heal a f j sr v w := by
  cases e : rg t with
  | none => simpa [fP, e] using hI
  | some r =>
    simp only [fillM_pc, fP, e] at hI
    cases hb : r.b
    · simp only [hb, Bool.false_eq_true, ite_false] at hI
      by_cases hh : h = r.h
      · subst hh; simp [upd] at hI
      · simpa [upd, hh] using hI
    · simpa [hb] using hI

theorem img_busy (R : RegOK C rg s) (hb : s.pc t h ≠ .idle) : (fillM rg s).pc t h = s.pc t h := by
  cases e : rg t with
  | none => simp [fP, e]
  | some r =>
    simp only [fillM_pc, fP, e]
    cases hb' : r.b
    · simp only [Bool.false_eq_true, ite_false]
      by_cases hh : h = r.h
      · subst hh; exact absurd (R t r e).1.2.1 hb
      · simp [upd, hh]
    · simp

end imgs

/-- A real slow path in flight stays, or leaves into its heal, which the image shows. -/
theorem slow_step {S S' : SRG} {l : Lbl} (hs : StepRG C D S l S') (R : RegOK C S.rg S.s)
    (R' : RegOK C S'.rg S'.s) {t : Nat} {h : Bool} {a f j : Nat} {sr v : Ref}
    (hp : S.s.pc t h = .slow a f j sr v) :
    S'.s.pc t h = .slow a f j sr v ∨ S'.img.pc t h ≠ .slow a f j sr v := by
  cases hs with
  | base l s' hst =>
    by_cases e : s'.pc t h = S.s.pc t h
    · exact .inl (e.trans hp)
    · rcases pc_step hst.toStep e with ⟨hi, _⟩ | ⟨a', f', j', sr', v', hsl, w, hh⟩ |
        ⟨a', f', j', sr', v', w, hh, _⟩
      · rw [hp] at hi; cases hi
      · right
        show (fillM S.rg s').pc t h ≠ _
        rw [img_busy R' (by rw [hh]; simp), hh]; simp
      · rw [hp] at hh; cases hh
  | rl => exact .inl hp
  | rv t' r e =>
    left
    by_cases hc : t = t' ∧ h = r.h
    · obtain ⟨rfl, rfl⟩ := hc; rw [(R t r e).1.2.1] at hp; cases hp
    · show (dlvR S.s t' r).pc t h = _
      unfold dlvR; split
      · exact hp
      · show upd S.s.pc t' (upd (S.s.pc t') r.h _) t h = _
        by_cases ht : t = t'
        · subst ht; have hh : h ≠ r.h := fun e => hc ⟨rfl, e⟩; simp [upd, hh, hp]
        · simp [upd, ht, hp]
  | rx t' r e =>
    left; show (failR S.s t' r).pc t h = _
    unfold failR; split <;> exact hp

section derive

variable {ρ : Nat → SRG} (hr : RunRG C D ρ) (L : TBL ρ)
include hr L

omit L in
theorem RunRG.R (m : Nat) : RegOK C (ρ m).rg (ρ m).s := (hr.reach m).img.2

omit L in
theorem real_slow_step {m : Nat} {t : Nat} {h : Bool} {a f j : Nat} {sr v : Ref}
    (hp : (ρ m).s.pc t h = .slow a f j sr v) :
    (ρ (m + 1)).s.pc t h = .slow a f j sr v ∨ (ρ (m + 1)).img.pc t h ≠ .slow a f j sr v :=
  let ⟨_, hs⟩ := hr.2 m; slow_step hs (hr.R m) (hr.R (m + 1)) hp

theorem img_sl
    (Hsl : ∀ t h a f j sr x e o, SFair
      (fun n => (ρ n).s.pc t h = .slow a f j sr (.ptr x e o) ∧ (ρ n).rg t = none)
      (fun n => (ρ (n + 1)).s.pc t h ≠ .slow a f j sr (.ptr x e o)))
    (t : Nat) (h : Bool) (a f j : Nat) (sr : Ref) (x e o : Nat) :
    WFair (fun n => (ρ n).img.pc t h = .slow a f j sr (.ptr x e o))
      (fun n => (ρ (n + 1)).img.pc t h ≠ .slow a f j sr (.ptr x e o)) := by
  rintro ⟨K, hK⟩ B
  refine Classical.byContradiction fun hno => ?_
  have hall : ∀ n, B ≤ n → (ρ (n + 1)).img.pc t h = .slow a f j sr (.ptr x e o) :=
    fun n hn => Classical.byContradiction fun hne => hno ⟨n, hn, hne⟩
  obtain ⟨m1, hm1, hf1⟩ := L.thr t (max K B)
  have hr1 : (ρ m1).s.pc t h = .slow a f j sr (.ptr x e o) := by
    have := hK m1 (by omega)
    simpa [SRG.img, fP_none (hf1 t rfl)] using this
  have hreal : ∀ m, m1 ≤ m → (ρ m).s.pc t h = .slow a f j sr (.ptr x e o) := by
    intro m hm
    induction m with
    | zero => have : m1 = 0 := by omega
              subst this; exact hr1
    | succ m ih =>
      by_cases hmm : m1 = m + 1
      · subst hmm; exact hr1
      · rcases real_slow_step hr (ih (by omega)) with h' | h'
        · exact h'
        · exact absurd (hall m (by omega)) h'
  obtain ⟨n, hn, hne⟩ := Hsl t h a f j sr x e o (fun B' =>
    let ⟨m2, hm2, hf2⟩ := L.thr t (max B' m1); ⟨m2, by omega, hreal m2 (by omega), hf2 t rfl⟩) m1
  exact hne (hreal (n + 1) (by omega))

omit hr in
theorem img_hl
    (Hhl : ∀ t h a f j sr v w, SFair (fun n => (ρ n).s.pc t h = .heal a f j sr v w ∧ (ρ n).rg t = none)
      (fun n => (ρ (n + 1)).s.pc t h ≠ .heal a f j sr v w))
    (t : Nat) (h : Bool) (a f j : Nat) (sr v w : Ref) :
    WFair (fun n => (ρ n).img.pc t h = .heal a f j sr v w)
      (fun n => (ρ (n + 1)).img.pc t h ≠ .heal a f j sr v w) := by
  rintro ⟨K, hK⟩ B
  have hreal : ∀ m, K ≤ m → (ρ m).s.pc t h = .heal a f j sr v w := fun m hm => img_heal (hK m hm)
  obtain ⟨n, hn, hne⟩ := Hhl t h a f j sr v w (fun B' =>
    let ⟨m2, hm2, hf2⟩ := L.thr t (max B' K); ⟨m2, by omega, hreal m2 (by omega), hf2 t rfl⟩) (max K B)
  exact ⟨n, by omega, fun hi => hne (img_heal hi)⟩

omit hr in
theorem img_rA5 {t : Nat} (H : SFair (fun n => (ρ n).s.rstage = 2 ∧
      ((ρ n).s.parked t ∨ ((ρ n).s.pc t false = .idle ∧ (ρ n).s.pc t true = .idle)) ∧
      (ρ n).rg t = none) (fun n => (ρ (n + 1)).s.rack t)) :
    WFair (fun n => (ρ n).img.rstage = 2 ∧
      ((ρ n).img.parked t ∨ ((ρ n).img.pc t false = .idle ∧ (ρ n).img.pc t true = .idle)))
      (fun n => (ρ (n + 1)).img.rack t) := by
  rintro ⟨K, hK⟩ B
  exact H (fun B' => let ⟨m2, hm2, hf2⟩ := L.thr t (max B' K); have hk := hK m2 (by omega)
    ⟨m2, by omega, hk.1, hk.2.imp id (fun hh => ⟨img_idle hh.1, img_idle hh.2⟩), hf2 t rfl⟩) B

omit hr in
theorem img_ck {t : Nat} (H : SFair
      (fun n => ckEn C (ρ n).s t ∧ ∀ u, (ρ n).s.cpu u = (ρ n).s.cpu t → (ρ n).rg u = none)
      (fun n => (ρ (n + 1)).s.seen t = (ρ (n + 1)).s.ep)) :
    WFair (fun n => ckEn C (ρ n).img t) (fun n => (ρ (n + 1)).img.seen t = (ρ (n + 1)).img.ep) := by
  rintro ⟨K, hK⟩ B
  exact H (fun B' => let ⟨m2, hm2, hf2⟩ := L.thr t (max B' K)
    have ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ := hK m2 (by omega)
    ⟨m2, by omega, ⟨c1, c2, c3, img_idle c4, img_idle c5, c6, c7,
      fun u hu hc => ⟨img_idle (c8 u hu hc).1, img_idle (c8 u hu hc).2⟩⟩, hf2⟩) B

/-- The base fairness for marking holds on the images of a fair run of the register system. -/
theorem MFairRG.img (F : MFairRG C D ρ) : MFair C D (fun n => (ρ n).img) where
  sl := img_sl hr L F.sl
  hl := img_hl L F.hl
  frC t i ht := F.frC t i ht
  scP t ht := F.scP t ht
  fl c hc := F.fl c hc
  tr x := F.tr x
  rS := F.rS
  rB5 c hc := F.rB5 c hc
  rQ5 := F.rQ5
  rA5 t ht := img_rA5 L (F.rA5 t ht)
  rE5 := F.rE5
  rX := F.rX

/-- The base fairness for the handshakes holds on the images of a fair run of the register
system. -/
theorem HFairRG.img (F : HFairRG C ρ) : HFair C D (fun n => (ρ n).img) where
  sl := img_sl hr L F.sl
  hl := img_hl L F.hl
  frC t i ht := F.frC t i ht
  ck t ht := img_ck L (F.ck t ht)
  cAck c hc := F.cAck c hc
  h1c := F.h1c
  h3c := F.h3c

omit L in
/-- From any point after which no failed `validate` follows a slow-path verdict, each stretch of
image stutters ends in a base step on images (at most `nt` stutters in a row). -/
theorem stretch {N : Nat} (hN : ∀ m, N ≤ m → ¬ SlowFail (ρ m) (ρ (m + 1))) :
    ∀ m, N ≤ m → ∃ m', m ≤ m' ∧ (∃ l, Step C D (ρ m').img l (ρ (m' + 1)).img) ∧
      ∀ j, m ≤ j → j < m' → (ρ (j + 1)).img = (ρ j).img := by
  suffices H : ∀ k m, opn (ρ m).rg C.nt = k → N ≤ m → ∃ m', m ≤ m' ∧
      (∃ l, Step C D (ρ m').img l (ρ (m' + 1)).img) ∧
      ∀ j, m ≤ j → j < m' → (ρ (j + 1)).img = (ρ j).img from fun m hm => H _ m rfl hm
  intro k
  induction k using Nat.strongRecOn with
  | _ k ih =>
    intro m hk hm
    obtain ⟨l, hs⟩ := hr.2 m
    rcases StepRG.cls (hr.R m) hs with hst | ⟨heq, hlt⟩ | hsf
    · exact ⟨m, Nat.le_refl _, hst, fun j h1 h2 => absurd h2 (by omega)⟩
    · obtain ⟨m', h1, h2, h3⟩ := ih _ (hk ▸ hlt) (m + 1) rfl (by omega)
      refine ⟨m', by omega, h2, fun j hj1 hj2 => ?_⟩
      by_cases hjm : j = m
      · subst hjm; exact heq
      · exact h3 j (by omega) hj2
    · exact absurd hsf (hN m hm)

omit L in
/-- A phase step of the images: the collector's progress moves as in the base model. -/
theorem img_phase (m : Nat) {P : St → St → Prop} (hstep : ∀ s s' l, Reach C D s → Step C D s l s' → P s s')
    (hrefl : ∀ s, P s s) : P (ρ m).img (ρ (m + 1)).img ∨ (ρ (m + 1)).s = (ρ m).s := by
  obtain ⟨l, hs⟩ := hr.2 m
  rcases StepRG.cls (hr.R m) hs with ⟨l', hst⟩ | ⟨heq, _⟩ | ⟨_, _, _, _, _, he⟩
  · exact .inl (hstep _ _ _ (hr.reach m).imgReach hst)
  · rw [heq]; exact .inl (hrefl _)
  · exact .inr he

end derive

/-! ## Handshakes and marking end -/

/-- **Liveness under TB-L, marking**: in a run of the register system that is fair (`MFairRG`) and meets TB-L
(`TBL`), from the start of tracing marking ends. -/
theorem mark_endsRG (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hfs : D.fs = false) {ρ : Nat → SRG}
    (hr : RunRG C D ρ) (F : MFairRG C D ρ) (L : TBL ρ) (hA : Abandon C (fun n => (ρ n).s))
    (hD : DFin (fun n => (ρ n).s)) {n : Nat} (h : (ρ n).s.cp = .trace) :
    ∃ m, n ≤ m ∧ (ρ m).s.cp = .ended := by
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
  obtain ⟨N, hnN, hN⟩ := L.ab n (fun m hm => by rw [htr m hm, h])
  obtain ⟨f, hf0, hmono, hstep, hbt⟩ := compress (stretch hr hN)
  have hrun := Run.compress hmono hbt ((hr.reach (f 0)).imgReach) hstep
  have hM := MFair.compress hmono hbt (MFairRG.img hr L F)
  have hAb := Abandon.compress (σ := fun n => (ρ n).img) hmono hbt hA
  have hDf : DFin (fun k => (ρ (f k)).img) := fun k t => hD (f k) t
  obtain ⟨k, _, hk⟩ := mark_ends hf4 hf5 hfs hrun hM hAb hDf (n := 0) (htr (f 0) (by omega))
  exact hno ⟨f k, by have := f_ge hmono k; omega, hk⟩

/-- **Liveness under TB-L, the first handshake**: in a run of the register system that is fair (`HFairRG`),
meets TB-L (`TBL`) and the priority rule (`PrioRG`), H1 ends. -/
theorem hs_endsRG (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc) {ρ : Nat → SRG}
    (hr : RunRG C D ρ) (F : HFairRG C ρ) (L : TBL ρ) (hP : PrioRG C ρ)
    (hD : DFin (fun n => (ρ n).s)) {n : Nat} (h : (ρ n).s.cp = .h1wait) :
    ∃ m, n ≤ m ∧ (ρ m).s.cp = .trace := by
  refine Classical.byContradiction fun hno => ?_
  have hw : ∀ m, n ≤ m → (ρ m).s.cp = .h1wait := by
    intro m hm
    induction m with
    | zero => have : n = 0 := by omega
              subst this; exact h
    | succ m ih =>
      by_cases hnm : n = m + 1
      · subst hnm; exact h
      · have ihm := ih (by omega)
        rcases img_phase hr m (P := fun s s' => s.cp = .h1wait → s'.cp = .h1wait ∨ s'.cp = .trace)
          (fun s s' l hR hst hh => (h1_cp (Inv.ofReach hf4 hf5 hR).ep hst hh).1)
          (fun _ h => .inl h) with e | e
        · rcases e ihm with e | e
          · exact e
          · exact absurd ⟨m + 1, by omega, e⟩ hno
        · rw [e]; exact ihm
  obtain ⟨N, hnN, hN⟩ := L.ab n (fun m hm => by rw [hw m hm, h])
  obtain ⟨f, hf0, hmono, hstep, hbt⟩ := compress (stretch hr hN)
  have hrun := Run.compress hmono hbt ((hr.reach (f 0)).imgReach) hstep
  have hH := HFair.compress hmono hbt (HFairRG.img hr L F)
  have hPr := Prio.compress (σ := fun n => (ρ n).img) hmono hbt hP
  have hDf : DFin (fun k => (ρ (f k)).img) := fun k t => hD (f k) t
  obtain ⟨k, _, hk⟩ := hs_ends hf4 hf5 hnc hrun hH hPr hDf (n := 0) (hw (f 0) (by omega))
  exact hno ⟨f k, by have := f_ge hmono k; omega, hk⟩

/-- **Liveness under TB-L, the third handshake**: as `hs_endsRG`, H3 ends. -/
theorem hs3_endsRG (hf4 : D.f4 = true) (hf5 : D.f5 = true) (hnc : 0 < C.nc) {ρ : Nat → SRG}
    (hr : RunRG C D ρ) (F : HFairRG C ρ) (L : TBL ρ) (hP : PrioRG C ρ)
    (hD : DFin (fun n => (ρ n).s)) {n : Nat} (h : (ρ n).s.cp = .h3wait) :
    ∃ m, n ≤ m ∧ (ρ m).s.cp = .copy := by
  refine Classical.byContradiction fun hno => ?_
  have hw : ∀ m, n ≤ m → (ρ m).s.cp = .h3wait := by
    intro m hm
    induction m with
    | zero => have : n = 0 := by omega
              subst this; exact h
    | succ m ih =>
      by_cases hnm : n = m + 1
      · subst hnm; exact h
      · have ihm := ih (by omega)
        rcases img_phase hr m (P := fun s s' => s.cp = .h3wait → s'.cp = .h3wait ∨ s'.cp = .copy)
          (fun s s' l hR hst hh => (h3_cp (Inv.ofReach hf4 hf5 hR).ep hst hh).1)
          (fun _ h => .inl h) with e | e
        · rcases e ihm with e | e
          · exact e
          · exact absurd ⟨m + 1, by omega, e⟩ hno
        · rw [e]; exact ihm
  obtain ⟨N, hnN, hN⟩ := L.ab n (fun m hm => by rw [hw m hm, h])
  obtain ⟨f, hf0, hmono, hstep, hbt⟩ := compress (stretch hr hN)
  have hrun := Run.compress hmono hbt ((hr.reach (f 0)).imgReach) hstep
  have hH := HFair.compress hmono hbt (HFairRG.img hr L F)
  have hPr := Prio.compress (σ := fun n => (ρ n).img) hmono hbt hP
  have hDf : DFin (fun k => (ρ (f k)).img) := fun k t => hD (f k) t
  obtain ⟨k, _, hk⟩ := hs3_ends hf4 hf5 hnc hrun hH hPr hDf (n := 0) (hw (f 0) (by omega))
  exact hno ⟨f k, by have := f_ge hmono k; omega, hk⟩

end

end Binman
