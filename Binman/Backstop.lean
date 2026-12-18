import Binman.Theorems
import Binman.DevStep
import Binman.DPStep

/-!
# The backstop: when an abort for a full heap is justified (part (a))

A thread that finds no room for an allocation stalls; the runtime may abort only when a
completed cycle has not made room. Where in the cycle is "no room" decided? Regions are freed at
choose (`ch`): every region that is not young and holds no marked object is freed. The
evacuation set chosen at the same step is not free for allocation until the next choose
(forwarding lives in the old copies). So the premise is evaluated in the state right after a
choose.

`seen` is a ghost: the set of addresses reachable (`Rch`) in some state since this cycle's H1
(reset at H1 to the reachable set, then grown by the reachable set of every later state).

**Theorem (`abort_justified`).** Right after a choose, an address that is not available for
allocation lies in a region of the new evacuation set, in a young region (allocated into during
this cycle), or in a region that holds an object reachable at some state of this cycle. The
claim is per region: one such object keeps its whole region. It does not say that memory is
full of live data: an object reachable early in the cycle and dropped later (floating garbage)
still keeps its region, and so does a young region of dead objects.

The words-level bound the source semantics uses (`AbortJustified`, `heapUse`) is not derived
here; going from "every region holds a live, young or evacuation-set object" to "`heapUse`
exceeds the budget" needs a fragmentation bound and a bound on the evacuation set (sizing
obligations).
-/

namespace Binman

open Classical

noncomputable section

variable {C : Cfg} {D : Design}

/-- The state with the ghost of objects reachable since this cycle's H1. -/
structure SHB where
  s : St
  seen : Nat → Prop

/-- H1 is the step that leaves another phase for `h1wait`. -/
def isH1 (s s' : St) : Prop := s'.cp = .h1wait ∧ s.cp ≠ .h1wait

/-- The steps with the ghost: every base step; the ghost is reset at H1 and grows by the
reachable set of the new state. -/
inductive StepHB (C : Cfg) (D : Design) : SHB → Lbl → SHB → Prop
  | mk (S : SHB) (l : Lbl) (s' : St) : Step C D S.s l s' →
      StepHB C D S l ⟨s', fun a => (¬ isH1 S.s s' ∧ S.seen a) ∨ Rch C s' a⟩

inductive ReachHB (C : Cfg) (D : Design) : SHB → Prop
  | init : ReachHB C D ⟨Binman.init, Rch C Binman.init⟩
  | step {S S' : SHB} {l : Lbl} : ReachHB C D S → StepHB C D S l S' → ReachHB C D S'

theorem ReachHB.base {S : SHB} (h : ReachHB C D S) : Reach C D S.s := by
  induction h with
  | init => exact .init
  | step _ hst ih => cases hst with
    | mk _ h => exact .step ih h

/-- The marking window: from H1 to the next H3. -/
def inWin (s : St) : Prop := s.cp = .h1wait ∨ s.cp = .trace ∨ s.cp = .ended ∨ s.cp = .chosen

/-- A step that is not H1 keeps the window it ends in (only H1 enters it from outside). -/
theorem win_src {s s' : St} {l : Lbl} (E : EpInv C s) (hst : Step C D s l s') (hn : ¬ isH1 s s')
    (hw : inWin s') : inWin s := by
  rcases step_cp hst with h | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h2, _⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h', _⟩
  · unfold inWin; rw [← h]; exact hw
  · exact absurd ⟨h, by rw [h']; intro e; cases e⟩ hn
  · exact .inl h'
  · exact .inr (.inl (E.stage (by omega)))
  · exact .inr (.inr (.inl h'))
  all_goals (rcases hw with e | e | e | e <;> rw [h] at e <;> cases e)

/-- Outside H1, young regions stay young. -/
theorem young_keep {s s' : St} {l : Lbl} (hst : Step C D s l s') (hn : ¬ isH1 s s') {r : Nat}
    (hy : s.young r) : s'.young r := by
  by_cases hc : s'.cp = .h1wait
  · have hs : s.cp = .h1wait := Classical.byContradiction fun h => hn ⟨hc, h⟩
    cases hst
    case h1 hd _ _ => rw [hs] at hd; cases hd
    all_goals first
      | ((rw [scC_young]; exact hy) <;> done)
      | ((exact hy) <;> done)
      | (((simp only [ckSt_young]; exact hy)) <;> done)
      | (((simp only [ackSt_young]; exact hy)) <;> done)
      | (((rw [ldSt_young]; exact hy)) <;> done)
      | (((simp [alSt, upd, hy])) <;> done)
      | (((simp [spSt, alSt, upd, hy])) <;> done)
      | (((simp only [trSt]; split <;> exact hy)) <;> done)
      | (((split <;> simp_all)) <;> done)
      | (((split <;> simp only [ckSt_young, ackSt_young] <;> exact hy)) <;> done)
  · exact hst.young_mono hc hy

/-- H1 clears every mark bit. -/
theorem h1_mark {s s' : St} {l : Lbl} (hst : Step C D s l s') (hn : isH1 s s') {a : Nat}
    (hm : s'.mark a) : False := by
  obtain ⟨h1, h2⟩ := hn
  cases hst
  all_goals first
    | (exact hm)
    | (exact h2 h1)
    | (simp [chSt] at h1; done)
    | (rw [ldSt_cp] at h1; exact h2 h1)
    | (rw [scC_cp] at h1; exact h2 h1)
    | (simp only [ckSt_cp] at h1; exact h2 h1)
    | (simp only [ackSt_cp] at h1; exact h2 h1)
    | (simp only [trSt] at h1; split at h1 <;> exact h2 h1)
    | (split at h1 <;> first | exact h2 h1 | (simp only [ckSt_cp, ackSt_cp] at h1; exact h2 h1))
    | (simp only [alSt, spSt] at h1; split at h1 <;> exact h2 h1)

/-- A new mark bit: on an allocation (its region is young), on a traced or scanned object
(queued, or under scan), or on a collector copy. -/
theorem mark_src {s s' : St} {l : Lbl} (hst : Step C D s l s') {a : Nat} (hm : s'.mark a)
    (hn : ¬ s.mark a) : s'.young (C.reg a) ∨ s.q a ∨ s.sc = some a ∨ s.cp = .copy := by
  cases hst with
  | al t j b =>
    simp only [alSt] at hm ⊢
    split at hm
    · by_cases hab : a = b
      · subst hab; exact .inl (by simp [upd])
      · rw [upd_ne _ _ hab] at hm; exact absurd hm hn
    · exact absurd hm hn
  | sp t u c j A arg =>
    simp only [spSt, alSt] at hm ⊢
    split at hm
    · by_cases hab : a = C.tid u
      · subst hab; exact .inl (by simp [upd])
      · rw [upd_ne _ _ hab] at hm; exact absurd hm hn
    · exact absurd hm hn
  | tr x _ hq =>
    simp only [trSt] at hm
    split at hm
    · exact absurd hm hn
    · by_cases hax : a = x
      · subst hax; exact .inr (.inl hq)
      · have : upd s.mark x True a := hm
        rw [upd_ne _ _ hax] at this; exact absurd this hn
  | trE x _ hsc =>
    by_cases hax : a = x
    · subst hax; exact .inr (.inr (.inl hsc))
    · have : upd s.mark x True a := hm
      rw [upd_ne _ _ hax] at this; exact absurd this hn
  | cpy x b hcp => exact .inr (.inr (.inr hcp))
  | h1 => exact absurd hm id
  | trC x f v => rw [scC_mark] at hm; exact absurd hm hn
  | ld t h i f j a' e o => rw [ldSt_mark] at hm; exact absurd hm hn
  | ck t Dp => simp only [ckSt_mark] at hm; exact absurd hm hn
  | cAck c => simp only [ackSt_mark] at hm; exact absurd hm hn
  | res t c Dp =>
    split at hm
    · simp only [ckSt_mark] at hm; exact absurd hm hn
    · simp only [ackSt_mark] at hm; exact absurd hm hn
  | trM x => split at hm <;> exact absurd hm hn
  | ins x b => split at hm <;> exact absurd hm hn
  | _ => exact absurd hm hn

/-- The ghost invariant: the reachable set is in `seen`; in the marking window every marked
object was seen or lies in a young region. -/
structure HInvB (C : Cfg) (S : SHB) : Prop where
  rch : ∀ a, Rch C S.s a → S.seen a
  mkd : inWin S.s → ∀ a, S.s.mark a → S.seen a ∨ S.s.young (C.reg a)

/-- `HInvB` over one base step, from the facts of the source state it uses (the worker
system's steps are base steps of a view, `StepMW.bstep`). -/
theorem HInvB.step_of {s s' : St} {seen : Nat → Prop} {l : Lbl} (E : EpInv C s) (S0 : ScanInv C s)
    (H : HInvB C ⟨s, seen⟩) (h : Step C D s l s') :
    HInvB C ⟨s', fun a => (¬ isH1 s s' ∧ seen a) ∨ Rch C s' a⟩ := by
  refine ⟨fun a ha => .inr ha, fun hw a hm => ?_⟩
  dsimp only at hw hm ⊢
  by_cases h1 : isH1 s s'
  · exact absurd (h1_mark h h1 hm) id
  · have hw0 := win_src E h h1 hw
    by_cases hm0 : s.mark a
    · rcases H.mkd hw0 a hm0 with hs | hy
      · exact .inl (.inl ⟨h1, hs⟩)
      · exact .inr (young_keep h h1 hy)
    · rcases mark_src h hm hm0 with hy | hq | hsc | hcp
      · exact .inr hy
      · exact .inl (.inl ⟨h1, H.rch a (Rch.ofEntry (.inl hq))⟩)
      · exact .inl (.inl ⟨h1, H.rch a (Rch.ofEntry (.inl (S0.scan a hsc).2.1))⟩)
      · rcases hw0 with h' | h' | h' | h' <;> rw [h'] at hcp <;> cases hcp

theorem HInvB.step (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S S' : SHB} {l : Lbl}
    (hR : ReachHB C D S) (H : HInvB C S) (hst : StepHB C D S l S') : HInvB C S' := by
  cases hst with
  | mk s' h => exact HInvB.step_of (Inv.ofReach hf4 hf5 hR.base).ep (ScanInv.ofReach hf4 hf5 hR.base) H h

theorem HInvB.ofReach (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SHB} (h : ReachHB C D S) :
    HInvB C S := by
  induction h with
  | init => exact ⟨fun _ h => h, fun _ a hm => absurd hm id⟩
  | step hR hst ih => exact ih.step hf4 hf5 hR hst

/-- Part (a) from the ghost invariant alone (`abort_justified`; `abort_justifiedMW` uses it on
the worker system). -/
theorem abort_justified_of {S : SHB} (H : HInvB C S) {E : Nat → Prop} (hcp : S.s.cp = .ended) {b : Nat}
    (hb : ¬ (chSt C S.s E).avail C b) :
    E (C.reg b) ∨ S.s.young (C.reg b) ∨ ∃ a, C.reg a = C.reg b ∧ S.seen a := by
  by_cases hE : E (C.reg b)
  · exact .inl hE
  · have hl : (chSt C S.s E).live b := Classical.byContradiction fun hn => hb ⟨hn, hE⟩
    have hfr := hl.2
    by_cases hy : S.s.young (C.reg b)
    · exact .inr (.inl hy)
    · obtain ⟨a, hra, hm⟩ : ∃ a, C.reg a = C.reg b ∧ S.s.mark a := by
        refine Classical.byContradiction fun hn => hfr ⟨hy, fun a ha hm => hn ⟨a, ha, hm⟩⟩
      rcases H.mkd (.inr (.inr (.inl hcp))) a hm with hs | hy'
      · exact .inr (.inr ⟨a, hra, hs⟩)
      · rw [hra] at hy'; exact .inr (.inl hy')


/-- **Part (a) of the backstop.** Right after a choose with evacuation set `E`, every address
not available for allocation lies in a region of `E`, in a young region, or in a region that
holds an object reachable at some state of this cycle. -/
theorem abort_justified (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SHB} (hR : ReachHB C D S)
    {E : Nat → Prop} (hcp : S.s.cp = .ended) {b : Nat} (hb : ¬ (chSt C S.s E).avail C b) :
    E (C.reg b) ∨ S.s.young (C.reg b) ∨ ∃ a, C.reg a = C.reg b ∧ S.seen a :=
  abort_justified_of (HInvB.ofReach hf4 hf5 hR) hcp hb

/-- Part (a) with the evacuation set picked among kept regions (every region of `E` holds a
marked object, GUARDS B1'): every address not available right after the choose lies in a
young region or in a region holding an object reachable at some state of this cycle. -/
theorem abort_justified_kept (hf4 : D.f4 = true) (hf5 : D.f5 = true) {S : SHB}
    (hR : ReachHB C D S) {E : Nat → Prop} (hcp : S.s.cp = .ended)
    (hEk : ∀ r, E r → ∃ a, C.reg a = r ∧ S.s.mark a) {b : Nat}
    (hb : ¬ (chSt C S.s E).avail C b) :
    S.s.young (C.reg b) ∨ ∃ a, C.reg a = C.reg b ∧ S.seen a := by
  rcases abort_justified hf4 hf5 hR hcp hb with hE | h | h
  · obtain ⟨a, hra, hm⟩ := hEk _ hE
    rcases (HInvB.ofReach hf4 hf5 hR).mkd (.inr (.inr (.inl hcp))) a hm with hs | hy
    · exact .inr ⟨a, hra, hs⟩
    · rw [hra] at hy; exact .inl hy
  · exact .inl h
  · exact .inr h

end

end Binman
