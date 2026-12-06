import WeakCore.S4SlR
/-! The wiring. `ThInvSX Q` = `ThInvRE` + `Q` on every pending frame (any return binding) + `Q` on the running
code; one step keeps the two `Q` parts given `QStep`. -/
namespace TermSound
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv

/-- The invariant: the base layer's `ThInvRE`, plus a ghost stack `gs` (each frame tagged with the name of the function it resumes)
over the real stack with `Q` at every frame, and `Q` at the running code for SOME current function name. `Q n fn e env`:
code `e` of function `fn` at stack depth `n` (option P: the loop part may exempt depth 0). -/
def ThInvSX (Q : Nat → String → Expr → Env → Prop) (p : Prog) (E : TEnv) (th : TTh) (Tot : Res) : Prop :=
  ThInvRE p E th Tot ∧ ∃ gs : List (String × Frame), gs.map (·.2) = th.stack ∧ FrQ Q gs ∧
    ∃ fn, Q th.stack.length fn th.term th.env

/-- What `Q` must survive, per step form. A call/callc enters the callee's NAME at depth `n + 1`; its frame resumes the
caller at depth `n`; a tail call enters at the same depth. The `call` entry clause may use the base layer's invariant. -/
structure QStep (p : Prog) (Q : Nat → String → Expr → Env → Prop) : Prop where
  let_ : ∀ {g mem pairs th x op e n fn E Tot}, ThInvRE p E th Tot → th.term = .let_ x op e → (∀ f is a ts, op ≠ .call f is a ts) →
    (∀ f a, op ≠ .callc f a) → Q n fn th.term th.env → ∀ r ∈ tstep g mem pairs th, Q n fn r.2.2.term r.2.2.env
  frame : ∀ {x op e env n fn}, ((∃ f is a ts, op = .call f is a ts) ∨ ∃ f a, op = .callc f a) →
    Q n fn (.let_ x op e) env → ∀ t ws, Q n fn e ((x, t, ws) :: env)
  enterT : ∀ {g th f is a ts th' E Tot n fn}, g.p = p → ThInvRE p E th Tot → th.term = .tail f is a ts → Q n fn th.term th.env →
    enter g th f ts a = some th' → Q n f th'.term th'.env
  enterC : ∀ {g th s f ts a th' E Tot x op e n fn}, g.p = p → ThInvRE p E th Tot → th.term = .let_ x op e →
    ((∃ is, op = .call f is a ts) ∨ ∃ fa tf w ca t d, op = .callc fa a ∧ evalAt th.env fa = some (tf, [w]) ∧
      w.val = .loc ca t ∧ g.p[ca.label]? = some d ∧ f = d.name ∧ ts = []) → Q n fn th.term th.env →
    enter g { th with stack := s } f ts a = some th' → Q (n + 1) f th'.term th'.env
  child : ∀ {g mem pairs th n fn}, (∀ x op e, th.term ≠ .let_ x op e) → (∀ a, th.term ≠ .ret a) →
    (∀ f is a ts, th.term ≠ .tail f is a ts) → Q n fn th.term th.env →
    ∀ r ∈ tstep g mem pairs th, Q n fn r.2.2.term r.2.2.env

theorem enter_stack {g : G} {th th' : TTh} {f : String} {ts : List Ty} {a : At} (h : enter g th f ts a = some th') :
    th'.stack = th.stack := by
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, ⟨_, _⟩, -, rfl⟩ := h; rfl

/-- every step that is not a call, callc or return keeps the stack. -/
theorem tstep_stack {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh}
    (hc : ∀ x f is a ts e, th.term ≠ .let_ x (.call f is a ts) e) (hcc : ∀ x f a e, th.term ≠ .let_ x (.callc f a) e)
    (hnr : ∀ a, th.term ≠ .ret a) : ∀ r ∈ tstep g mem pairs th, r.2.2.stack = th.stack := by
  intro r hr
  generalize ht : th.term = t at hc hcc hnr
  simp only [tstep, ht] at hr
  repeat' split at hr
  all_goals first
    | exact absurd rfl (hc _ _ _ _ _ _) | exact absurd rfl (hcc _ _ _ _) | exact absurd rfl (hnr _)
    | (simp at hr; done)
    | skip
  all_goals
    simp only [ol, List.mem_flatMap, List.mem_map, List.mem_cons, List.not_mem_nil, or_false,
      Option.mem_toList, Option.map_eq_some_iff] at hr
    first
      | (subst hr; rfl)
      | (obtain ⟨_, h1, rfl⟩ := hr; first | rfl | exact enter_stack h1 | (repeat' split) <;> rfl)
      | (obtain ⟨⟨s1, j, q⟩, -, _, -, rfl⟩ := hr; split <;> rfl)
      | (rcases hr with rfl | rfl <;> rfl)

/-- the post-step ghost state. -/
def GQ (Q : Nat → String → Expr → Env → Prop) (th : TTh) : Prop :=
  ∃ gs : List (String × Frame), gs.map (·.2) = th.stack ∧ FrQ Q gs ∧ ∃ fn, Q th.stack.length fn th.term th.env

/-- **ghost pinning**: how one step moves the ghost (frame names `gs`, running name `fn`). A call pushes the caller's
name and runs the callee's (for `callc`, the name of the declaration its code word selects); `ret` resumes the top
frame's name; a tail call runs its target's name; every other step keeps both. -/
inductive GhostStep (g : G) (th : TTh) (gs : List (String × Frame)) (fn : String) :
    TTh → List (String × Frame) → String → Prop
  | call {x f is a ts e th' fr} : th.term = .let_ x (.call f is a ts) e → th'.stack = fr :: th.stack →
      GhostStep g th gs fn th' ((fn, fr) :: gs) f
  | callc {x fa a e tf w ca t d th' fr} : th.term = .let_ x (.callc fa a) e → evalAt th.env fa = some (tf, [w]) →
      w.val = .loc ca t → g.p[ca.label]? = some d → th'.stack = fr :: th.stack →
      GhostStep g th gs fn th' ((fn, fr) :: gs) d.name
  | ret {a th' fn' fr gs'} : th.term = .ret a → gs = (fn', fr) :: gs' → th'.stack = gs'.map (·.2) →
      GhostStep g th gs fn th' gs' fn'
  | tail {f is a ts th'} : th.term = .tail f is a ts → th'.stack = th.stack → GhostStep g th gs fn th' gs f
  | other {th'} : (∀ x f is a ts e, th.term ≠ .let_ x (.call f is a ts) e) → (∀ x f a e, th.term ≠ .let_ x (.callc f a) e) →
      (∀ a, th.term ≠ .ret a) → (∀ f is a ts, th.term ≠ .tail f is a ts) → th'.stack = th.stack →
      GhostStep g th gs fn th' gs fn

/-- **the wiring step, pinned**: one step keeps the ghost stack's `FrQ` and `Q` at the running code, the new ghost being
the `GhostStep` successor of the old. -/
theorem tstep_frQP {p : Prog} {Q : Nat → String → Expr → Env → Prop} (hQ : QStep p Q) {E : TEnv} {Tot : Res} {g : G}
    {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {gs : List (String × Frame)} {fn : String}
    (hp : g.p = p) (hre : ThInvRE p E th Tot) (hg : gs.map (·.2) = th.stack) (hs : FrQ Q gs)
    (hq : Q th.stack.length fn th.term th.env) : ∀ r ∈ tstep g mem pairs th, ∃ gs' fn', GhostStep g th gs fn r.2.2 gs' fn' ∧
      gs'.map (·.2) = r.2.2.stack ∧ FrQ Q gs' ∧ Q r.2.2.stack.length fn' r.2.2.term r.2.2.env := by
  intro r hr
  have hl : gs.length = th.stack.length := by rw [← hg, List.length_map]
  have keep : (∀ x f is a ts e, th.term ≠ .let_ x (.call f is a ts) e) → (∀ x f a e, th.term ≠ .let_ x (.callc f a) e) →
      (∀ a, th.term ≠ .ret a) → (∀ f is a ts, th.term ≠ .tail f is a ts) → Q th.stack.length fn r.2.2.term r.2.2.env →
      ∃ gs' fn', GhostStep g th gs fn r.2.2 gs' fn' ∧ gs'.map (·.2) = r.2.2.stack ∧ FrQ Q gs' ∧
        Q r.2.2.stack.length fn' r.2.2.term r.2.2.env :=
    fun h1 h2 h3 h5 h4 => ⟨gs, fn, .other h1 h2 h3 h5 (tstep_stack h1 h2 h3 r hr), by rw [tstep_stack h1 h2 h3 r hr, hg],
      hs, by rw [tstep_stack h1 h2 h3 r hr]; exact h4⟩
  have push : ∀ {x : String} {op : Op} {e : Expr} {th' : TTh} {fr : Frame} (f : String),
      ((∃ f is a ts, op = .call f is a ts) ∨ ∃ f a, op = .callc f a) →
      th.term = .let_ x op e → th'.stack = fr :: th.stack → fr.body = e → fr.x = x → fr.env = th.env →
      GhostStep g th gs fn th' ((fn, fr) :: gs) f → Q (th.stack.length + 1) f th'.term th'.env →
      ∃ gs' fn', GhostStep g th gs fn th' gs' fn' ∧ gs'.map (·.2) = th'.stack ∧ FrQ Q gs' ∧
        Q th'.stack.length fn' th'.term th'.env := by
    intro x op e th' fr f hop ht hst h2 h3 h4 hgs hq'
    refine ⟨(fn, fr) :: gs, f, hgs, by simp [hst, hg], frQ_push hs fun t ws => ?_, by rw [hst]; exact hq'⟩
    simp only; rw [h2, h3, h4, hl]; exact hQ.frame hop (ht ▸ hq) t ws
  generalize ht : th.term = t at hq
  cases t with
  | let_ x op e =>
    cases op
    case call f is a ts =>
      simp only [tstep, ht, ol, Option.mem_toList, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
      obtain ⟨th', ⟨fr, hfr, hen⟩, rfl⟩ := hr
      simp only [callFrame, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hfr
      obtain ⟨_, -, rfl⟩ := hfr
      exact push f (Or.inl ⟨f, is, a, ts, rfl⟩) ht (enter_stack hen) rfl rfl rfl (.call ht (enter_stack hen))
        (hQ.enterC hp hre ht (Or.inl ⟨is, rfl⟩) (ht ▸ hq) hen)
    case callc f a =>
      simp only [tstep, ht] at hr
      repeat' split at hr
      all_goals try (simp [ol] at hr; done)
      simp only [ol, Option.mem_toList, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
      obtain ⟨th', ⟨fr, hfr, hen⟩, rfl⟩ := hr
      simp only [callFrame, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hfr
      obtain ⟨_, -, rfl⟩ := hfr
      exact push _ (Or.inr ⟨f, a, rfl⟩) ht (enter_stack hen) rfl rfl rfl
        (.callc ht (by assumption) (by assumption) (by assumption) (enter_stack hen))
        (hQ.enterC hp hre ht (Or.inr ⟨f, _, _, _, _, _, rfl, by assumption, by assumption, by assumption, rfl, rfl⟩) (ht ▸ hq) hen)
    all_goals
      exact keep (fun _ _ _ _ _ _ he => by cases ht.symm.trans he) (fun _ _ _ _ he => by cases ht.symm.trans he)
        (fun _ he => by cases ht.symm.trans he) (fun _ _ _ _ he => by cases ht.symm.trans he)
        (hQ.let_ hre ht (fun _ _ _ _ he => by cases he) (fun _ _ he => by cases he) (ht ▸ hq) r hr)
  | ret a =>
    simp only [tstep, ht] at hr
    cases hst : th.stack with
    | nil => simp [hst] at hr
    | cons f rest =>
      cases hv : evalAt th.env a with
      | none => simp [hst, hv] at hr
      | some v =>
        simp only [hst, hv, List.mem_singleton] at hr; subst hr
        rw [hst] at hg
        cases gs with
        | nil => simp at hg
        | cons fr gs' =>
          simp only [List.map_cons, List.cons.injEq] at hg
          obtain ⟨rfl, hr'⟩ := hg
          have hlr : gs'.length = rest.length := by rw [← hr', List.length_map]
          exact ⟨gs', fr.1, .ret ht rfl hr'.symm, hr', (frQ_pop hs).1, by simpa [hlr] using (frQ_pop hs).2 _ _⟩
  | tail f is a ts =>
    simp only [tstep, ht, ol, Option.mem_toList, Option.map_eq_some_iff] at hr
    obtain ⟨th', hen, rfl⟩ := hr
    exact ⟨gs, f, .tail ht (enter_stack hen), by rw [enter_stack hen, hg], hs,
      by rw [enter_stack hen]; exact hQ.enterT hp hre ht (ht ▸ hq) hen⟩
  | _ =>
    exact keep (fun _ _ _ _ _ _ h => by cases ht.symm.trans h) (fun _ _ _ _ h => by cases ht.symm.trans h)
      (fun _ h => by cases ht.symm.trans h) (fun _ _ _ _ h => by cases ht.symm.trans h)
      (hQ.child (fun _ _ _ h => by cases ht.symm.trans h)
        (fun _ h => by cases ht.symm.trans h) (fun _ _ _ _ h => by cases ht.symm.trans h) (ht ▸ hq) r hr)

/-- **the wiring step**: one step keeps the ghost stack's `FrQ` and `Q` at the running code. -/
theorem tstep_frQ {p : Prog} {Q : Nat → String → Expr → Env → Prop} (hQ : QStep p Q) {E : TEnv} {Tot : Res} {g : G}
    {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {gs : List (String × Frame)} {fn : String}
    (hp : g.p = p) (hre : ThInvRE p E th Tot) (hg : gs.map (·.2) = th.stack) (hs : FrQ Q gs)
    (hq : Q th.stack.length fn th.term th.env) : ∀ r ∈ tstep g mem pairs th, GQ Q r.2.2 := fun r hr => by
  obtain ⟨gs', fn', -, h1, h2, h3⟩ := tstep_frQP hQ hp hre hg hs hq r hr
  exact ⟨gs', h1, h2, fn', h3⟩

/-- **`ThInvSX` step**: any W step result for `ThInvRE` (e.g. `tstepR_step`'s) lifts to `ThInvSX`, since the ghost part
reads only the thread's term, env and stack. -/
theorem thInvSX_step {p : Prog} {Q : Nat → String → Expr → Env → Prop} (hQ : QStep p Q) {E : TEnv} {g : G}
    {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {Tot : Res} {P : Res → Prop} (hp : g.p = p)
    (h : ThInvSX Q p E th Tot) (hW : ∀ r ∈ tstep g mem pairs th, ∃ Tot', ThInvRE p E r.2.2 Tot' ∧ P Tot') :
    ∀ r ∈ tstep g mem pairs th, ∃ Tot', ThInvSX Q p E r.2.2 Tot' ∧ P Tot' := fun r hr => by
  obtain ⟨Tot', h1, h2⟩ := hW r hr
  obtain ⟨gs, hg, hs, fn, hq⟩ := h.2
  exact ⟨Tot', ⟨h1, tstep_frQ hQ hp h.1 hg hs hq r hr⟩, h2⟩

/-- **transport**: a `ThInvRE` fact about a thread with the same term, env and stack is a `ThInvSX` fact (interference,
spawn bookkeeping and env-extension lemmas of W change none of the three). -/
theorem thInvSX_of {p : Prog} {Q : Nat → String → Expr → Env → Prop} {E E' : TEnv} {th th' : TTh} {Tot Tot' : Res}
    (h : ThInvSX Q p E th Tot) (hre : ThInvRE p E' th' Tot') (ht : th'.term = th.term) (he : th'.env = th.env)
    (hs : th'.stack = th.stack) : ThInvSX Q p E' th' Tot' :=
  ⟨hre, by rw [ht, he, hs]; exact h.2⟩

end TermSound

#print axioms TermSound.tstep_stack
#print axioms TermSound.tstep_frQ
#print axioms TermSound.thInvSX_step
#print axioms TermSound.tstep_frQP
