import WeakCore.TermStep

/-! # TermAllocTOutT (Lend): the alloc move's record facts

Alloc twins of `TermStep.hnew_of`, `TermStep.tyOKE_tstep` and `TermTyped.tyRun_threadW` (as `tyOKE_allocRes`, `tyRun_threadWA`), for
`TCtxX.hr`'s alloc side (`AllocRes`).  An alloc move appends no allocation record (`withS` keeps
`tys`), so `tysUpd` is the identity there and the new cell's `hnew` premise holds by `RecFresh`. -/

namespace TermAllocTOut
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)

/-- An alloc result keeps the thread's records. -/
theorem allocRes_tys {lb n i : Nat} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (hA : AllocRes lb n i mem pairs th r) : r.2.2.tys = th.tys := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, rfl, -⟩ := hA
  rfl

/-- An alloc result takes exactly one label. -/
theorem allocRes_nalloc {lb n i : Nat} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (hA : AllocRes lb n i mem pairs th r) : r.2.2.nalloc = th.nalloc + 1 := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, rfl, -⟩ := hA
  rfl

/-- (copy of `TermMainDefs.allocRes_shape`, placed at `TermStep` level) **The memory shape of an
alloc result**: pairs kept, old messages kept, every new message at the move's fresh label, `nalloc`
bumped, no promise. -/
theorem allocRes_shapeT {lb n i : Nat} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (h : AllocRes lb n i mem pairs th r) :
    r.2.1 = pairs ∧ r.2.2.nalloc = th.nalloc + 1 ∧ r.2.2.promises = th.promises ∧ th.promises = [] ∧
      (∀ t, t < mem.size → r.1[t]? = mem[t]?) ∧
      (∀ t (m : Msg), mem.size ≤ t → r.1[t]? = some m → m.loc.label = freshLabel lb n i th.nalloc) := by
  obtain ⟨x, nm, a, e, τ, m, us, vals, -, -, hp, rfl, -⟩ := h
  refine ⟨rfl, rfl, rfl, hp, fun t ht => ?_, fun t msg ht hm => ?_⟩
  · simp only [allocBufL, stOf]
    rw [TermMem.fold_get]
    simp [ht]
  · simp only [allocBufL, stOf] at hm
    rw [TermMem.fold_get] at hm
    simp only [Nat.not_lt.2 ht, if_false] at hm
    split at hm
    · cases hm; rfl
    · cases hm

/-- Every new message of an alloc result is at a label the move takes. -/
theorem allocRes_freshT {g : G} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (h : AllocRes g.lbase g.n g.i mem pairs th r) :
    ∀ t (m : Msg), mem.size ≤ t → r.1[t]? = some m → FreshIn g th.nalloc r.2.2.nalloc m.loc.label := by
  obtain ⟨-, hn, -, -, -, hnew⟩ := allocRes_shapeT h
  intro t m ht hm
  exact ⟨th.nalloc, Nat.le_refl _, by rw [hn]; exact Nat.lt_succ_self _, hnew t m ht hm⟩

/-- At an alloc result the updated records are the old ones. -/
theorem tysUpd_alloc {lb n i : Nat} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (hA : AllocRes lb n i mem pairs th r) (t : AllocLabel → Option (Ty × Bool)) : tysUpd t th r.2.2 = t := by
  funext l
  unfold tysUpd
  rw [allocRes_tys hA, List.drop_length]
  rfl

/-- (twin of `TermStep.hnew_of`) At an alloc result the fresh label has no exact record, so the
new-cell type premise holds outright. -/
theorem hnew_ofA {g : G} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    {ρ : Nat → Nat} {η : TEnv} {E' : TEnv} (hA : AllocRes g.lbase g.n g.i mem pairs th r)
    (hR : RecFresh g g.i th.nalloc)
    (_hDy : DyFr g.p annNew (progTgts g.p) η th.σs th.term) (_hC : ∀ k, Clo (η.wit k))
    (_hN : NewCellSto g ρ η th E') :
    ∀ c t, E'.sto (freshLabel g.lbase g.n g.i th.nalloc) = some c →
      tysUpd g.tys th r.2.2 (freshLabel g.lbase g.n g.i th.nalloc) = some (t, true) → c.ty = clD t := by
  intro c t _ ht
  rw [tysUpd_alloc hA] at ht
  exact absurd ht (hR th.nalloc (Nat.le_refl _) t)

/-- (twin of `TermStep.tyOKE_tstep`) Across an alloc result with footprint `hF`, `TyOKE` and
`RecFresh` move to the result environment. -/
theorem tyOKE_allocRes {W : Ty → Prop} {g : G} {E E' : TEnv} {mem : Memory} {pairs : List Ts} {th : TTh}
    {r : Memory × List Ts × TTh} (_hn : 0 < g.n) (hA : AllocRes g.lbase g.n g.i mem pairs th r)
    (hF : EFootB W g E E' (stOf mem pairs th) (stOf r.1 r.2.1 r.2.2)) (hT : TyOKE g E) (hR : RecFresh g g.i th.nalloc)
    (_hnew : ∀ c t, E'.sto (freshLabel g.lbase g.n g.i th.nalloc) = some c →
      tysUpd g.tys th r.2.2 (freshLabel g.lbase g.n g.i th.nalloc) = some (t, true) → c.ty = clD t) :
    TyOKE { g with tys := tysUpd g.tys th r.2.2 } E' ∧ RecFresh { g with tys := tysUpd g.tys th r.2.2 } g.i r.2.2.nalloc := by
  have hT' : TyOKE g E' := TyOKE_foot hF hT hR
  have hR' : RecFresh g g.i r.2.2.nalloc := RecFresh_mono hR (by rw [allocRes_nalloc hA]; exact Nat.le_succ _)
  rw [tysUpd_alloc hA]
  exact ⟨hT', hR'⟩

/-- An alloc move keeps the configuration's records. -/
theorem tysOf_alloc {c c' : Cfg} {i : Nat} (h : AllocMove c i c') : tysOf c' = tysOf c := by
  obtain ⟨th, _, _, _, _, _, _, _, _, hth, -, -, -, rfl, -⟩ := h
  exact tysOf_set hth rfl rfl

/-- An alloc move keeps `gOf` (the records included). -/
theorem gOf_alloc {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {i : Nat} (h : AllocMove c i c')
    (j : Nat) : gOf p k arch c' j = gOf p k arch c j := by
  have ht := tysOf_alloc h
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, rfl, -⟩ := h
  unfold gOf
  rw [ht]
  rfl

/-- (twin of `TermTyped.tyRun_threadW`) Across an alloc move with footprint `hF`, `TyOKE` and
`RecFresh` move to the next configuration's records (which are the old ones, `gOf_alloc`). -/
theorem tyRun_threadWA {p : Prog} {k : Promises.Knobs} {arch : Arch} {i : Nat} {c c' : Cfg} {th : TTh}
    {W : Ty → Prop} {g : G} {E E' : TEnv} {r : Memory × List Ts × TTh}
    (hs : AllocMove c i c') (_hth : c.ths[i]? = some th) (_hth' : c'.ths[i]? = some r.2.2)
    (hgt : g.tys = tysOf c) (hgl : g.lbase = c.lbase) (hgn : g.n = c.n) (hgi : g.i = i) (_hn : 0 < g.n)
    (hA : AllocRes g.lbase g.n g.i c.mem c.pairs th r) (hF : EFootB W g E E' (stOf c.mem c.pairs th) (stOf r.1 r.2.1 r.2.2))
    (hT : TyOKE (gOf p k arch c i) E) (hR : RecFresh (gOf p k arch c i) i th.nalloc)
    (_hnew : (∀ cl t, E'.sto (freshLabel g.lbase g.n g.i th.nalloc) = some cl →
        tysUpd g.tys th r.2.2 (freshLabel g.lbase g.n g.i th.nalloc) = some (t, true) → cl.ty = clD t)) :
    TyOKE (gOf p k arch c' i) E' ∧ RecFresh (gOf p k arch c' i) i r.2.2.nalloc := by
  have hT0 : TyOKE g E := fun l t c1 h1 h2 => hT l t c1 (by rw [hgt] at h1; exact h1) h2
  have hR0 : RecFresh g g.i th.nalloc := fun j hj t h => hR j hj t (by rw [hgl, hgn, hgi, hgt] at h; exact h)
  have h1 : TyOKE g E' := TyOKE_foot hF hT0 hR0
  have h2 : RecFresh g g.i r.2.2.nalloc := RecFresh_mono hR0 (by rw [allocRes_nalloc hA]; exact Nat.le_succ _)
  rw [gOf_alloc hs]
  refine ⟨fun l t c1 ht hc => h1 l t c1 (by rw [hgt]; exact ht) hc, fun j hj t ht => h2 j hj t ?_⟩
  rw [hgt, hgl, hgn, hgi]
  exact ht

/-- `tyRun_threadWA` without its (unused) new-cell premise. -/
theorem tyRun_alloc {p : Prog} {k : Promises.Knobs} {arch : Arch} {i : Nat} {c c' : Cfg} {th : TTh}
    {W : Ty → Prop} {g : G} {E E' : TEnv} {r : Memory × List Ts × TTh}
    (hs : AllocMove c i c') (hth : c.ths[i]? = some th) (hth' : c'.ths[i]? = some r.2.2)
    (hgt : g.tys = tysOf c) (hgl : g.lbase = c.lbase) (hgn : g.n = c.n) (hgi : g.i = i) (hn : 0 < g.n)
    (hA : AllocRes g.lbase g.n g.i c.mem c.pairs th r) (hF : EFootB W g E E' (stOf c.mem c.pairs th) (stOf r.1 r.2.1 r.2.2))
    (hT : TyOKE (gOf p k arch c i) E) (hR : RecFresh (gOf p k arch c i) i th.nalloc) :
    TyOKE (gOf p k arch c' i) E' ∧ RecFresh (gOf p k arch c' i) i r.2.2.nalloc :=
  tyRun_threadWA hs hth hth' hgt hgl hgn hgi hn hA hF hT hR fun _ _ _ ht => by
    rw [tysUpd_alloc hA] at ht
    exact absurd ht (by rw [hgt, hgl, hgn, hgi]; exact hR th.nalloc (Nat.le_refl _) _)

/-- (twin of `TermStepper.threadSteps_upd`) **An alloc move's update**: thread `i` moves to an alloc result,
memory and pairs are the result's, every other thread is kept. -/
theorem allocMove_upd {c c' : Cfg} {i : Nat} (h : AllocMove c i c') :
    ∃ (th : TTh) (r : Memory × List Ts × TTh), c.ths[i]? = some th ∧ AllocRes c.lbase c.n i c.mem c.pairs th r ∧
      c'.mem = r.1 ∧ c'.pairs = r.2.1 ∧ c'.ths[i]? = some r.2.2 ∧ (∀ i', i' ≠ i → c'.ths[i']? = c.ths[i']?) := by
  obtain ⟨th, th', hth, hth', hA⟩ := h.res
  obtain ⟨_, _, -, -, -, -, hoth, -⟩ := h.st
  exact ⟨th, (c'.mem, c'.pairs, th'), hth, hA, rfl, rfl, hth', hoth⟩

/-- A thread at an alloc result is not done. -/
theorem allocRes_notDone {lb n i : Nat} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (hA : AllocRes lb n i mem pairs th r) : isDone th = false := by
  obtain ⟨_, _, _, _, _, _, _, _, hterm, -⟩ := hA
  simp [isDone, hterm]

/-- An alloc result keeps the thread's label. -/
theorem allocRes_tidLbl {lb n i : Nat} {mem : Memory} {pairs : List Ts} {th : TTh} {r : Memory × List Ts × TTh}
    (hA : AllocRes lb n i mem pairs th r) : r.2.2.tidLbl = th.tidLbl := by
  obtain ⟨_, _, _, _, _, _, _, _, -, -, -, rfl, -⟩ := hA
  rfl

/-- (twin of `TermTyped.gOf_thread`, at every thread) Across an alloc move only the records may change in `gOf`. -/
theorem gOf_allocW {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {i : Nat} (h : AllocMove c i c')
    (j : Nat) : gOf p k arch c' j = { gOf p k arch c j with tys := tysOf c' } := by
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, rfl, -⟩ := h
  simp [gOf, Cfg.n]

end TermAllocTOut

#print axioms TermAllocTOut.hnew_ofA
#print axioms TermAllocTOut.tyOKE_allocRes
#print axioms TermAllocTOut.gOf_alloc
#print axioms TermAllocTOut.tyRun_threadWA
#print axioms TermAllocTOut.tyRun_alloc
