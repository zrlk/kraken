import WeakCore.S4SlN
/-! The frame predicate `FrQ` (∀ return binding) is established at a call/callc push and kept at a return. -/
namespace TermSound
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv

/-- every pending frame, tagged with the (ghost) name of the function it resumes, satisfies `Q` at its depth for ANY
return binding. -/
def FrQ (Q : Nat → String → Expr → Env → Prop) (stack : List (String × Frame)) : Prop :=
  ∀ pre f rest, stack = pre ++ f :: rest → ∀ t ws, Q rest.length f.1 f.2.body ((f.2.x, t, ws) :: f.2.env)

/-- the names the walk has tested nonzero (`ifeq k 0` took the body branch): each holds one nonzero number. -/
def GuardE (guard : List String) (env : Env) : Prop :=
  ∀ k ∈ guard, ∃ rk wk, lookupE env k = some (rk, wk) ∧ ∃ n, NumW wk n ∧ n ≠ 0

/-- the env-level loop predicate for code `e` of the `loop` declaration `d`, at counter bound `B`: coherent
accumulators, all read names bound, the tested names nonzero, the code's binders fresh. -/
def LoopQB (d : Decl) (B : Nat) (e : Expr) (env : Env) : Prop :=
  ∃ q j vs dec nam tup guard, selfBound d d.body = .bounded q j ∧
    (selfBoundW d vs dec nam tup guard e = .noTail ∨ selfBoundW d vs dec nam tup guard e = .bounded q j) ∧
    LoopCohE d B j q env vs dec tup ∧ (∀ z ∈ cohNames vs dec tup, lookupE env z ≠ none) ∧ GuardE guard env ∧
    e.binders.Nodup ∧ ∀ z ∈ e.binders, lookupE env z = none

/-- a larger counter bound. -/
theorem loopQB_mono {d : Decl} {c c' : Nat} {e : Expr} {env : Env} (h : LoopQB d c e env) (hc : c ≤ c') :
    LoopQB d c' e env := by
  obtain ⟨q, j, vs, dec, nam, tup, guard, h1, h2, ⟨hd, ht, hv⟩, h4, hg, h5, h6⟩ := h
  refine ⟨q, j, vs, dec, nam, tup, guard, h1, h2, ⟨hd, ht, fun k q0 hq => ?_⟩, h4, hg, h5, h6⟩
  obtain ⟨rk, wk, hl, hb⟩ := hv k q0 hq
  exact ⟨rk, wk, hl, fun q' w n e1 e2 e3 e4 => Nat.le_trans (hb q' w n e1 e2 e3 e4) hc⟩

/-- a fresh binding keeps the tested names. -/
theorem guardE_cons {guard : List String} {env : Env} {x : String} {t : Ty} {ws : List Word}
    (hx : lookupE env x = none) (h : GuardE guard env) : GuardE guard ((x, t, ws) :: env) := fun k hk => by
  obtain ⟨rk, wk, hl, hn⟩ := h k hk
  refine ⟨rk, wk, ?_, hn⟩
  rw [lookupE_cons_ne (fun he => by subst he; rw [hx] at hl; cases hl)]; exact hl

/-- a newly tested name. -/
theorem guardE_add {guard : List String} {env : Env} {k : String} {rk : Ty} {wk : List Word}
    (hl : lookupE env k = some (rk, wk)) (hn : ∃ n, NumW wk n ∧ n ≠ 0) (h : GuardE guard env) :
    GuardE (k :: guard) env := fun z hz => by
  rcases List.mem_cons.1 hz with rfl | hz
  · exact ⟨rk, wk, hl, hn⟩
  · exact h z hz

/-- the env-level loop predicate for code `e` of the function named `fn`: if `fn` is a `loop B` function, coherent
accumulators, all read names bound, the code's binders fresh. -/
def LoopQE (p : Prog) (fn : String) (e : Expr) (env : Env) : Prop :=
  ∀ d, p.find? (·.name == fn) = some d → ∀ fu st ro B, d.kind = .restricted fu st ro (some B) → LoopQB d B e env

/-- a `let` whose op `selfBoundW` passes through: the predicate holds after it at EVERY binding. -/
theorem loopQB_let {d : Decl} {B : Nat} {x : String} {op : Op} {e : Expr} {env : Env}
    (hop : ∀ {vs dec nam tup guard}, selfBoundW d vs dec nam tup guard (.let_ x op e) = selfBoundW d vs dec nam tup guard e)
    (h : LoopQB d B (.let_ x op e) env) : ∀ t ws, LoopQB d B e ((x, t, ws) :: env) := by
  intro t ws
  obtain ⟨q, j, vs, dec, nam, tup, guard, h1, h2, h3, h4, hg, h5, h6⟩ := h
  simp only [Expr.binders, List.nodup_cons, List.mem_cons, forall_eq_or_imp] at h5 h6
  have hfr : x ∉ cohNames vs dec tup := fun hm => h4 x hm h6.1
  refine ⟨q, j, vs, dec, nam, tup, guard, h1, hop ▸ h2, loopCohE_cons hfr h3, fun z hz => ?_, guardE_cons h6.1 hg, h5.2,
    fun z hz => ?_⟩
  · have hne : x ≠ z := fun he => hfr (he ▸ hz)
    rw [lookupE_cons_ne hne]; exact h4 z hz
  · have hne : x ≠ z := fun he => h5.1 (he ▸ hz)
    rw [lookupE_cons_ne hne]; exact h6.2 z hz

theorem loopQE_let {p : Prog} {fn x : String} {op : Op} {e : Expr} {env : Env}
    (hop : ∀ {d vs dec nam tup guard}, selfBoundW d vs dec nam tup guard (.let_ x op e) = selfBoundW d vs dec nam tup guard e)
    (h : LoopQE p fn (.let_ x op e) env) : ∀ t ws, LoopQE p fn e ((x, t, ws) :: env) :=
  fun t ws d hd fu st ro B hk => loopQB_let hop (h d hd fu st ro B hk) t ws

theorem loopQE_call {p : Prog} {fn x f : String} {is : List String} {a : At} {ts : List Ty} {e : Expr} {env : Env}
    (h : LoopQE p fn (.let_ x (.call f is a ts) e) env) : ∀ t ws, LoopQE p fn e ((x, t, ws) :: env) :=
  loopQE_let (by intros; simp only [selfBoundW]) h

theorem loopQE_callc {p : Prog} {fn x : String} {f a : At} {e : Expr} {env : Env}
    (h : LoopQE p fn (.let_ x (.callc f a) e) env) : ∀ t ws, LoopQE p fn e ((x, t, ws) :: env) :=
  loopQE_let (by intros; simp only [selfBoundW]) h

/-- **push**: a tagged frame satisfying `Q` at the current depth extends `FrQ`. -/
theorem frQ_push {Q : Nat → String → Expr → Env → Prop} {stack : List (String × Frame)} {nf : String × Frame}
    (hs : FrQ Q stack) (hfr : ∀ t ws, Q stack.length nf.1 nf.2.body ((nf.2.x, t, ws) :: nf.2.env)) :
    FrQ Q (nf :: stack) := by
  intro pre f rest he t ws
  cases pre with
  | nil => simp only [List.nil_append, List.cons.injEq] at he; obtain ⟨rfl, rfl⟩ := he; exact hfr t ws
  | cons g pre => simp only [List.cons_append, List.cons.injEq] at he; exact hs pre f rest he.2 t ws

/-- **return**: popping keeps `FrQ` of the rest and gives `Q` at the resumed frame. -/
theorem frQ_pop {Q : Nat → String → Expr → Env → Prop} {f : String × Frame} {rest : List (String × Frame)}
    (hs : FrQ Q (f :: rest)) : FrQ Q rest ∧ ∀ t ws, Q rest.length f.1 f.2.body ((f.2.x, t, ws) :: f.2.env) :=
  ⟨fun pre g r he => hs (f :: pre) g r (by simp [he]), hs [] f rest rfl⟩

end TermSound

#print axioms TermSound.loopQE_callc
#print axioms TermSound.frQ_pop
