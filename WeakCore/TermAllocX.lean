import WeakCore.TermK5P
import WeakCore.TermK5O

/-! # TermAllocX (Lend): run-invariant facts at an alloc move (`HavocStep.alloc`)

Small facts about `AllocRes` (promises kept, memory extended) and the publish provenances `PfrProvE`/`PfrProvO`
across an alloc move, for the tied typed runs' havoc arms (TermIni, TermNoHold, TermFgnClos/FgnCnt, TermXFO).
The run step itself is `TermTyped.allocX_core`.
-/

namespace TermAllocX
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermCert TermSound TermMem TermStep TermGlob
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)

/-! ## Run-invariant facts at an alloc move (users: TermIni XH/XHP, NoHold XF/XFP, FgnClos/FgnCnt, XFO) -/

/-- An alloc move keeps the thread's promises. -/
theorem allocRes_promises {lb n i : Nat} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (hA : AllocRes lb n i mem pairs th r) : r.2.2.promises = th.promises := by
  obtain ⟨x, nm, a, e, τ, m, us, vals, -, -, -, rfl, -⟩ := hA
  rfl

/-- An alloc move only extends memory. -/
theorem allocRes_memExt {lb n i : Nat} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (hA : AllocRes lb n i mem pairs th r) : TermCert.MemExt mem r.1 := by
  obtain ⟨x, nm, a, e, τ, m, us, vals, -, -, -, rfl, -⟩ := hA
  unfold allocBufL
  exact TermFul.memExt_fold _ _ _

/-- **`PfrProvE` across an alloc move** (`pfrProv_havoc` with the environment moved to `E'`, which keeps
every frontier, and every count at the start's cells, which `FrBound` keeps in `E`). -/
theorem pfrProv_alloc {p : Prog} {k : Promises.Knobs} {arch : Arch} {i : Nat}
    {H : AllocLabel → Nat → Ts → Prop} {E0 E E' : TEnv} {st c0 c0' : Cfg} {n0 v0 : Nat}
    (hP : TermK5Defs.PfrProvE p k arch i H E0 st c0 E) (hs : HavocStep k arch c0 i c0') (hb : TermTyped.FrBound E0 n0 v0 E)
    (hpf : ∀ l, E'.pfr l = E.pfr l) (hini : ∀ l, E.sto l ≠ none → E'.ini l = E.ini l) :
    TermK5Defs.PfrProvE p k arch i H E0 st c0' E' := by
  intro l c hc0 ho hp0
  have hEi : E'.ini l = E.ini l := hini l (by rw [(hb.2.2.2.1.2 l c hc0).1]; exact Option.some_ne_none _)
  rcases hP l c hc0 ho hp0 with ⟨hn, hsolo⟩ | ⟨F, c1, th1, c1', hEF, hsolo, hth1, hpub, hs1, h1c, hu⟩
  · exact .inl ⟨by rw [hpf]; exact hn, TermK5P.soloNP_snocH hsolo hs⟩
  · refine .inr ⟨F, c1, th1, c1', by rw [hpf]; exact hEF, hsolo, hth1, hpub, hs1, solo_trans h1c (.havoc hs (.refl _)),
      fun N e us h1 h2 o ho hno => hu N e us h1 h2 o (by rw [← hEi]; exact ho) hno⟩

/-- **`PfrProvO` across an alloc move** (`pfrProvO_havoc`'s twin, as `pfrProv_alloc`). -/
theorem pfrProvO_alloc {p : Prog} {k : Promises.Knobs} {arch : Arch} {i : Nat}
    {H : AllocLabel → Nat → Ts → Prop} {E0 E E' : TEnv} {st c0 c0' : Cfg} {n0 v0 : Nat}
    (hP : TermK5O.PfrProvO p k arch i H E0 st c0 E) (hs : HavocStep k arch c0 i c0') (hb : TermTyped.FrBound E0 n0 v0 E)
    (hini : ∀ l, E.sto l ≠ none → E'.ini l = E.ini l) :
    TermK5O.PfrProvO p k arch i H E0 st c0' E' := by
  intro l c f hc0 ho hf0
  have hEi : E'.ini l = E.ini l := hini l (by rw [(hb.2.2.2.1.2 l c hc0).1]; exact Option.some_ne_none _)
  rcases hP l c f hc0 ho hf0 with hsolo | ⟨c1, th1, c1', hsolo, hth1, hpub, hs1, h1c, hu⟩
  · exact .inl (TermK5P.soloNP_snocH hsolo hs)
  · exact .inr ⟨c1, th1, c1', hsolo, hth1, hpub, hs1, solo_trans h1c (.havoc hs (.refl _)),
      fun N e us h1 h2 o ho hno => hu N e us h1 h2 o (by rw [← hEi]; exact ho) hno⟩

end TermAllocX

#print axioms TermAllocX.allocRes_promises
#print axioms TermAllocX.allocRes_memExt
#print axioms TermAllocX.pfrProv_alloc
#print axioms TermAllocX.pfrProvO_alloc
