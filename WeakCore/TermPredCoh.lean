import WeakCore.TermPoolStaging
/-! under window (A) at the unit, with `tw` the lowest own promise and
promises above coherence, the predecessor of `tw` is the coherence message. -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermPool
open WeakMem (Msg Memory Address Ts)

theorem predAt_coh {s : St} {a : Address} {tw : Ts} (hlo : TermPlant.LowOwn s a tw)
    (hA : ∀ t m, s.mem[t]? = some m → m.loc = a → t ≤ tw → t ∈ s.promises ∨ t ≤ s.vs.coh m.loc)
    (hPA : PromAbove s) {m0 : Msg} (h0 : s.mem[s.vs.coh a]? = some m0) (hl0 : m0.loc = a) :
    PredAt s.mem a tw (mw m0) := by
  obtain ⟨hp, ⟨m, hm, hl⟩, hlow⟩ := hlo
  have hlt : s.vs.coh a < tw := by have := hPA tw hp m hm; rw [hl] at this; exact this
  refine ⟨s.vs.coh a, m0, hlt, h0, hl0, rfl, fun t' m' h1 h2 h3 hl' => ?_⟩
  rcases hA t' m' h3 hl' (Nat.le_of_lt h2) with h | h
  · exact absurd (hlow t' m' h h3 hl') (Nat.not_le.2 h2)
  · rw [hl'] at h; exact absurd h (Nat.not_le.2 h1)

end TermGuardA
#print axioms TermGuardA.predAt_coh
