import WeakCore.S4ArgDefs
/-! The call-site invariant `CallD` (the checker's `loopCallBad` state, live in the runtime env) and its
preservation along every non-frame step. -/
namespace TermSound
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv

/-- recorded literal / `nameI` entries of a once-bound name are live: not rebound later, bound in env to their value. -/
def LiveL (bs : List String) (e : Expr) (env : Env) (l : List (String × Nat)) : Prop :=
  ∀ c v, (l.find? (·.1 == c)).map (·.2) = some v → bs.count c = 1 →
    c ∉ e.binders ∧ c ∉ e.idxBinders ∧ c ∉ checkerIdxNames ∧ ∃ r ws, lookupE env c = some (r, ws) ∧ NumW ws v

/-- the call-site rule's state at code `e` over `env`. -/
def CallD (p : Prog) (self : String) (bs : List String) (lits nam : List (String × Nat)) (e : Expr) (env : Env) : Prop :=
  loopCallBad p self bs lits nam e = none ∧ (∀ z, (checkerIdxNames ++ e.binders ++ e.idxBinders).count z ≤ bs.count z) ∧ LiveL bs e env lits ∧
    LiveL bs e env nam

/-- `e` continues as `e'` binding `ns`; the call-site rule descends. -/
def Child (p : Prog) (e e' : Expr) (ns : List String) : Prop :=
  (∀ z, (e'.binders ++ e'.idxBinders).count z + ns.count z ≤ (e.binders ++ e.idxBinders).count z) ∧
  ∀ self bs lits nam, loopCallBad p self bs lits nam e = none → loopCallBad p self bs lits nam e' = none

/-- the argument pass descends from `e` to `e'` with the same records. -/
def ChildA (p : Prog) (e e' : Expr) : Prop :=
  ∀ self bs lits prs, loopArgBad p self bs lits prs e = none → loopArgBad p self bs lits prs e' = none

theorem lookupE_app_ne {c : String} {env : Env} : ∀ {new : Env}, c ∉ new.map (·.1) →
    lookupE (new ++ env) c = lookupE env c
  | [], _ => rfl
  | (x, t, ws) :: new, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    rw [List.cons_append, lookupE_cons_ne (Ne.symm h.1)]; exact lookupE_app_ne h.2

theorem liveL_tr {bs : List String} {e e' : Expr} {env : Env} {new : Env} {l : List (String × Nat)}
    (hc : ∀ z, (e'.binders ++ e'.idxBinders).count z + (new.map (·.1)).count z ≤ (e.binders ++ e.idxBinders).count z)
    (h : LiveL bs e env l) : LiveL bs e' (new ++ env) l := by
  intro c v hf h1
  obtain ⟨hn, hi, hk, hl⟩ := h c v hf h1
  have h0 := List.count_eq_zero.2 hn
  have h0' := List.count_eq_zero.2 hi
  have := hc c
  simp only [List.count_append] at this
  exact ⟨List.count_eq_zero.1 (by omega), List.count_eq_zero.1 (by omega), hk,
    by rw [lookupE_app_ne (List.count_eq_zero.1 (by omega))]; exact hl⟩

theorem callD_child {p : Prog} {self : String} {bs : List String} {lits nam} {e e' : Expr} {env new : Env}
    (h : CallD p self bs lits nam e env) (hc : Child p e e' (new.map (·.1))) : CallD p self bs lits nam e' (new ++ env) :=
  ⟨hc.2 _ _ _ _ h.1, fun z => by
    have := hc.1 z; have := h.2.1 z; simp only [List.count_append] at *; omega, liveL_tr hc.1 h.2.2.1, liveL_tr hc.1 h.2.2.2⟩

macro "child_tac" : tactic => `(tactic| exact ⟨fun z => by
    simp only [Expr.binders, Expr.idxBinders, List.count_cons, List.count_append, List.count_nil, List.map_cons, List.map_nil, List.cons_append, withS]
    repeat' split
    all_goals omega,
  fun _ _ _ _ h => by simp only [loopCallBad] at h; first | exact h | (split at h <;> first | (cases h; done) | assumption)⟩)

macro "childA_tac" : tactic => `(tactic| exact fun _ _ _ _ h => by
    simp only [loopArgBad] at h; first | exact h | (split at h <;> first | (cases h; done) | assumption))

/-- `Child` and `ChildA` together. -/
macro "childB_tac" : tactic => `(tactic| exact ⟨by child_tac, by childA_tac⟩)

/-- every non-`let`, non-frame step continues in a child, binding only on top of the env. -/
theorem tstep_child {p : Prog} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh}
    (hnl : ∀ x op e, th.term ≠ .let_ x op e) (hnr : ∀ a, th.term ≠ .ret a) (hnt : ∀ f is a ts, th.term ≠ .tail f is a ts) :
    ∀ r ∈ tstep g mem pairs th, ∃ new, r.2.2.env = new ++ th.env ∧ Child p th.term r.2.2.term (new.map (·.1)) ∧
      ChildA p th.term r.2.2.term := by
  intro r hr
  generalize ht : th.term = t at hnl hnr hnt
  cases t with
  | let_ => exact absurd rfl (hnl _ _ _)
  | ret => exact absurd rfl (hnr _)
  | tail => exact absurd rfl (hnt _ _ _ _)
  | _ =>
    simp only [tstep, ht] at hr
    repeat' split at hr
    all_goals first
      | (simp at hr; done)
      | (simp only [List.mem_singleton] at hr; subst hr
         first | exact ⟨[], rfl, by childB_tac⟩ | exact ⟨[_], rfl, by childB_tac⟩ | exact ⟨[_, _], rfl, by childB_tac⟩)
      | skip
    all_goals
      simp only [List.mem_flatMap, List.mem_map, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hr
      first
        | (obtain ⟨⟨s1, j, q⟩, -, _, -, rfl⟩ := hr
           split <;> exact ⟨[_], rfl, by childB_tac⟩)
        | (obtain ⟨_, -, rfl⟩ := hr
           repeat' split
           all_goals first | exact ⟨[], rfl, by childB_tac⟩ | exact ⟨[_], rfl, by childB_tac⟩)
        | (subst hr; exact ⟨[_, _], rfl, by childB_tac⟩)

/-- a `let` whose op the call-site rule does not record descends to its body, binding `x`. -/
theorem child_let {p : Prog} {x : String} {op : Op} {e : Expr} (hl : ∀ v, op ≠ .atom (.lit v)) (hn : ∀ a, op ≠ .nameI a) :
    Child p (.let_ x op e) e [x] := by
  cases op
  case atom a => cases a <;> first | exact absurd rfl (hl _) | child_tac
  case nameI => exact absurd rfl (hn _)
  all_goals child_tac

/-- the step of a recorded `let` binds the literal's (or the source's) words. -/
theorem tstep_rec_words {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {x : String} {a : At}
    {e : Expr} {op : Op} (hop : op = .atom a ∨ op = .nameI a) (hterm : th.term = .let_ x op e) :
    ∀ r ∈ tstep g mem pairs th, ∃ t ws, evalAt th.env a = some (t, ws) ∧ r.2.2.env = (x, t, ws) :: th.env ∧ r.2.2.term = e := by
  intro r hr
  rcases hop with rfl | rfl <;>
  · simp only [tstep, hterm, evalOp, ol, List.mem_map] at hr
    obtain ⟨⟨s', t, ws⟩, hm, rfl⟩ := hr
    cases hv : evalAt th.env a with
    | none => simp [hv] at hm
    | some v => obtain ⟨t', ws'⟩ := v; simp only [hv, Option.map_some, Option.toList_some, List.mem_singleton,
        Prod.mk.injEq] at hm; obtain ⟨-, rfl, rfl⟩ := hm; exact ⟨t, ws, rfl, rfl, rfl⟩

theorem liveL_rec {bs : List String} {x : String} {op : Op} {e : Expr} {env : Env} {t : Ty} {ws : List Word}
    {l : List (String × Nat)} {v : Nat} (hc : ∀ z, (checkerIdxNames ++ (Expr.let_ x op e).binders ++
      (Expr.let_ x op e).idxBinders).count z ≤ bs.count z) (hw : NumW ws v) (h : LiveL bs e env l)
    (hn : ∀ c, c ∈ l.map (·.1) → bs.count c = 1 → c ≠ x) :
    LiveL bs e ((x, t, ws) :: env) ((x, v) :: l) := by
  intro c v' hf h1
  simp only [List.find?_cons] at hf
  cases hx : x == c with
  | true =>
    have := beq_iff_eq.1 hx; subst this
    simp only [hx, Option.map_some, Option.some.injEq] at hf; subst hf
    have := hc x
    simp only [Expr.binders, Expr.idxBinders, List.count_append, List.count_cons_self] at this
    refine ⟨List.count_eq_zero.1 (by omega), List.count_eq_zero.1 (by omega), fun hm => ?_, t, ws, ?_, hw⟩
    · have := List.count_pos_iff.2 hm; omega
    · simp [lookupE, List.find?]
  | false =>
    simp only [hx] at hf
    have hne : x ≠ c := by simpa using hx
    obtain ⟨a1, a2, a3, a4⟩ := h c v' hf h1
    exact ⟨a1, a2, a3, by rw [lookupE_cons_ne hne]; exact a4⟩

end TermSound

#print axioms TermSound.tstep_child
#print axioms TermSound.callD_child
#print axioms TermSound.child_let
#print axioms TermSound.tstep_rec_words
#print axioms TermSound.liveL_rec
