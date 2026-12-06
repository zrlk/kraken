import WeakCore.S4SlQ
/-! The call-site rule at a call/tail of a `loop B` function gives the index argument as a live name holding a
value `≤ B`. -/
namespace TermSound
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv

/-- **(iv)(a), syntactic half**: `callBad = none` at a `loop B` callee pins its loop-position index argument. -/
theorem callBad_entry {p : Prog} {bs : List String} {nam : List (String × Nat)} {f : String} {is : List String}
    {d : Decl} {fu s : Nat} {ro : Bool} {B : Nat} (h : callBad p bs nam f is = none)
    (hd : p.find? (·.name == f) = some d) (hk : d.kind = .restricted fu s ro (some B)) :
    ∃ q j m v, selfBound d d.body = .bounded q j ∧ is[j]? = some m ∧ bs.count m = 1 ∧
      (nam.find? (·.1 == m)).map (·.2) = some v ∧ v ≤ B := by
  simp only [callBad, hd, hk] at h
  split at h
  · rename_i q j hsb
    split at h
    · rename_i m hm
      split at h
      · cases h
      · rename_i hc
        split at h
        · rename_i v hf
          split at h
          · rename_i hv
            refine ⟨q, j, m, v, hsb, hm, by simpa using hc, ?_, hv⟩
            have := List.find?_some hf; simp only [beq_iff_eq] at this; subst this
            simp [hf]
          · cases h
        · cases h
    · cases h
  · cases h

/-- **(iv)(a)**: with the live call-site state, the index argument is bound in the runtime env to a number `≤ B`. -/
theorem callD_entry {p : Prog} {bs : List String} {nam : List (String × Nat)} {f : String} {is : List String}
    {d : Decl} {fu s : Nat} {ro : Bool} {B : Nat} {e : Expr} {env : Env} (h : callBad p bs nam f is = none)
    (hd : p.find? (·.name == f) = some d) (hk : d.kind = .restricted fu s ro (some B)) (hL : LiveL bs e env nam) :
    ∃ q j m v r ws, selfBound d d.body = .bounded q j ∧ is[j]? = some m ∧ lookupE env m = some (r, ws) ∧
      NumW ws v ∧ v ≤ B := by
  obtain ⟨q, j, m, v, hsb, hm, hc, hf, hv⟩ := callBad_entry h hd hk
  obtain ⟨-, -, -, r, ws, hl, hw⟩ := hL m v hf hc
  exact ⟨q, j, m, v, r, ws, hsb, hm, hl, hw, hv⟩

/-- an entry recorded in a live list is not the `let`'s binder. -/
theorem liveL_ne {bs : List String} {x : String} {op : Op} {e : Expr} {env : Env} {l : List (String × Nat)}
    (h : LiveL bs (.let_ x op e) env l) : ∀ c, c ∈ l.map (·.1) → bs.count c = 1 → c ≠ x := by
  intro c hc h1 hcx
  obtain ⟨⟨c0, v⟩, hm, hc0⟩ := List.mem_map.1 hc
  simp only at hc0; subst hc0
  cases hf : l.find? (·.1 == c0) with
  | none => exact absurd (List.find?_eq_none.1 hf _ hm) (by simp)
  | some y =>
    obtain ⟨hn, -⟩ := h c0 y.2 (by simp [hf]) h1
    exact hn (by rw [hcx]; simp [Expr.binders])

/-- the live lists across a `let` binding `x` (nothing recorded). -/
theorem callD_let_gen {p : Prog} {self : String} {bs : List String} {lits nam} {x : String} {op : Op} {e : Expr}
    {env : Env} (h : CallD p self bs lits nam (.let_ x op e) env) (hl : ∀ v, op ≠ .atom (.lit v)) (hn : ∀ a, op ≠ .nameI a) :
    ∀ t ws, CallD p self bs lits nam e ((x, t, ws) :: env) :=
  fun t ws => callD_child (new := [(x, t, ws)]) h (child_let hl hn)

theorem count_let (x : String) (op : Op) (e : Expr) (z : String) :
    (e.binders ++ e.idxBinders).count z + [x].count z ≤ ((Expr.let_ x op e).binders ++ (Expr.let_ x op e).idxBinders).count z := by
  simp only [Expr.binders, Expr.idxBinders, List.count_append, List.count_cons, List.count_nil]; split <;> omega

/-- a recorded `let` (`atom (lit v)` into `lits`, `nameI` into `nam`): the new entry is live. -/
theorem callD_let_rec {p : Prog} {self : String} {bs : List String} {lits nam lits' nam'} {x : String} {op : Op}
    {e : Expr} {env : Env} {t : Ty} {ws : List Word} (h : CallD p self bs lits nam (.let_ x op e) env)
    (hb : loopCallBad p self bs lits nam (.let_ x op e) = loopCallBad p self bs lits' nam' e)
    (hli : LiveL bs e ((x, t, ws) :: env) lits') (hna : LiveL bs e ((x, t, ws) :: env) nam') :
    CallD p self bs lits' nam' e ((x, t, ws) :: env) :=
  ⟨hb ▸ h.1, fun z => by have := count_let x op e z; have := h.2.1 z; simp only [List.count_append] at *; omega, hli, hna⟩

theorem liveL_let {bs : List String} {x : String} {op : Op} {e : Expr} {env : Env} {t : Ty} {ws : List Word}
    {l : List (String × Nat)} (h : LiveL bs (.let_ x op e) env l) : LiveL bs e ((x, t, ws) :: env) l :=
  liveL_tr (new := [(x, t, ws)]) (count_let x op e) h

theorem liveL_down {bs : List String} {x : String} {op : Op} {e : Expr} {env : Env} {l : List (String × Nat)}
    (h : LiveL bs (.let_ x op e) env l) : LiveL bs e env l :=
  liveL_tr (new := []) (fun z => by have := count_let x op e z; simp only [List.map_nil, List.count_nil] at *; omega) h

/-- **The `let` arms**: every non-call `let` step keeps a call-site state. -/
theorem tstep_callD_let {p : Prog} {self : String} {bs : List String} {lits nam} {g : G} {mem : WeakMem.Memory}
    {pairs : List WeakMem.Ts} {th : TTh} {x : String} {op : Op} {e : Expr} (hterm : th.term = .let_ x op e)
    (hc : ∀ f is a ts, op ≠ .call f is a ts) (hcc : ∀ f a, op ≠ .callc f a) (h : CallD p self bs lits nam th.term th.env) :
    ∀ r ∈ tstep g mem pairs th, ∃ lits' nam', CallD p self bs lits' nam' r.2.2.term r.2.2.env := by
  intro r hr
  rw [hterm] at h
  have hc' : ∀ z, (checkerIdxNames ++ (Expr.let_ x op e).binders ++ (Expr.let_ x op e).idxBinders).count z ≤
    bs.count z := h.2.1
  have gen : (∀ v, op ≠ .atom (.lit v)) → (∀ a, op ≠ .nameI a) → ∃ lits' nam', CallD p self bs lits' nam' r.2.2.term r.2.2.env :=
    fun hl hn => by
      obtain ⟨he, t, ws, hv⟩ := tstep_let_env hterm hc hcc r hr
      exact ⟨lits, nam, he ▸ hv ▸ callD_let_gen h hl hn t ws⟩
  have hnum : ∀ v, NumW [cst (.num v)] v := fun v => by simp [NumW, cst, Promises.TVal.mk0]
  cases op
  case atom a =>
    cases a
    case lit v =>
      obtain ⟨t, ws, hv, he, ht⟩ := tstep_rec_words (Or.inl rfl) hterm r hr
      simp only [evalAt, Option.some.injEq, Prod.mk.injEq] at hv; obtain ⟨rfl, rfl⟩ := hv
      rw [he, ht]
      exact ⟨_, _, callD_let_rec (lits' := (x, v) :: lits) (nam' := nam) h (by simp only [loopCallBad])
        (liveL_rec hc' (hnum v) (liveL_down h.2.2.1) (liveL_ne h.2.2.1)) (liveL_let h.2.2.2)⟩
    all_goals exact gen (fun v he => by cases he) (fun a he => by cases he)
  case nameI a =>
    obtain ⟨t, ws, hv, he, ht⟩ := tstep_rec_words (Or.inr rfl) hterm r hr
    rw [he, ht]
    cases a with
    | lit v =>
      simp only [evalAt, Option.some.injEq, Prod.mk.injEq] at hv; obtain ⟨rfl, rfl⟩ := hv
      exact ⟨_, _, callD_let_rec (lits' := lits) (nam' := (x, v) :: nam) h (by simp only [loopCallBad])
        (liveL_let h.2.2.1) (liveL_rec hc' (hnum v) (liveL_down h.2.2.2) (liveL_ne h.2.2.2))⟩
    | unit => exact ⟨_, _, callD_let_rec (lits' := lits) (nam' := nam) h (by simp only [loopCallBad])
        (liveL_let h.2.2.1) (liveL_let h.2.2.2)⟩
    | var c =>
      refine ⟨_, _, callD_let_rec (lits' := lits) h (by simp only [loopCallBad]; rfl) (liveL_let h.2.2.1) ?_⟩
      split
      · rename_i y v hf
        split at hf
        · rename_i hcnt
          have h1 : bs.count c = 1 := by simpa using hcnt
          have hfv : (lits.find? (·.1 == c)).map (·.2) = some v := by simp [hf]
          obtain ⟨-, -, -, r0, w0, hl0, hw0⟩ := h.2.2.1 c v hfv h1
          simp only [evalAt] at hv; rw [hv] at hl0; cases hl0
          exact liveL_rec hc' hw0 (liveL_down h.2.2.2) (liveL_ne h.2.2.2)
        · cases hf
      · exact liveL_let h.2.2.2
  all_goals exact gen (fun v he => by cases he) (fun a he => by cases he)

end TermSound

#print axioms TermSound.callBad_entry
#print axioms TermSound.callD_entry
#print axioms TermSound.tstep_callD_let
