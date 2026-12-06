import WeakCore.RCoarse
import WeakCore.KindSound

/-!
# RSkel — the checker-context skeleton invariant (general `callc` rule)

`SkC cx σs env`: every variable and torn read of the checker's context `cx` is bound in the run-time
environment at a type with the coarse erasure (`RCoarse.cs`) of its static type closed at `σs`.
`Sim cx c`: `c`'s entries are among `cx`'s, up to `cs` (what `use`, `push`, `endCx`, `handOffR`, the
torn-phase and fact updates do).  `KT cx tbl`: every variable's code kind is its binder-table entry's.
-/

namespace RSkel
open CoreLang CoreTerm CoreTyping TermRun TermSound RCoarse

/-! ### Code kinds -/

/-- The code kind of a code type; `none` for anything else. -/
def codeK : Ty → Option CodeKind
  | .code _ _ k => some k
  | _ => none

theorem codeK_rf (t : Ty) : codeK (rf t) = none := by cases t <;> rfl

theorem codeK_cs (t : Ty) : codeK (cs t) = codeK t := by
  cases t <;> first | rfl | exact codeK_rf _

theorem codeK_shiftI (t : Ty) (c : Nat) : codeK (t.shiftI c) = codeK t := by cases t <;> rfl

theorem codeK_shiftT (t : Ty) (c : Nat) : codeK (t.shiftT c) = codeK t := by
  cases t <;> (try simp only [Ty.shiftT]) <;> (try split) <;> rfl

theorem codeK_of_cs {t u : Ty} (h : cs t = cs u) : codeK t = codeK u := by
  rw [← codeK_cs t, h, codeK_cs]

/-! ### Agreement of one binding -/

theorem cs_close_congr (σs : List Ty) {T U : Ty} (h : cs T = cs U) : cs (close σs T) = cs (close σs U) := by
  simp only [close, cs_substTs, h]

/-- The run-time binding of `y` has the erasure of `T` closed at `σs`. -/
def AgT (σs : List Ty) (env : Env) (y : String) (T : Ty) : Prop :=
  ∃ rt ws, lookupE env y = some (rt, ws) ∧ cs rt = cs (close σs T)

theorem agT_cs {σs : List Ty} {env : Env} {y : String} {T U : Ty} (h : cs T = cs U) (hA : AgT σs env y U) :
    AgT σs env y T := by
  obtain ⟨rt, ws, h1, h2⟩ := hA
  exact ⟨rt, ws, h1, by rw [h2, cs_close_congr σs h]⟩

theorem lookupE_cons_ne6 {env : Env} {x y : String} {t : Ty} {ws : List Word} (h : y ≠ x) :
    lookupE ((x, t, ws) :: env) y = lookupE env y := by
  have hb : (x == y) = false := beq_false_of_ne (Ne.symm h)
  simp only [lookupE, List.find?_cons, hb]

theorem lookupE_cons_eq {env : Env} {x : String} {t : Ty} {ws : List Word} :
    lookupE ((x, t, ws) :: env) x = some (t, ws) := by
  simp [lookupE]

theorem agT_cons {σs : List Ty} {env : Env} {x y : String} {T t : Ty} {ws : List Word} (h : y ≠ x)
    (hA : AgT σs env y T) : AgT σs ((x, t, ws) :: env) y T := by
  obtain ⟨rt, ws', h1, h2⟩ := hA
  exact ⟨rt, ws', by rw [lookupE_cons_ne6 h]; exact h1, h2⟩

/-! ### The invariants -/

/-- A torn read agrees with its run-time binding, or its static type (closed) is a protocol word: a torn read of a
region cell whose type variable was instantiated to a word reads the word as an `Int`; `validate`'s
`affine … = false` with `KindsOK` excludes the second case when the read is used. -/
def TAg (σs : List Ty) (env : Env) (tn : Torn) : Prop :=
  AgT σs env tn.x tn.ty ∨ ∃ P, cs (close σs tn.ty) = .word (.lit 0) P

theorem tAg_cs {σs : List Ty} {env : Env} {tn tn' : Torn} (hx : tn.x = tn'.x) (h : cs tn.ty = cs tn'.ty)
    (hA : TAg σs env tn') : TAg σs env tn := by
  rcases hA with hA | ⟨P, hP⟩
  · exact .inl (hx ▸ agT_cs h hA)
  · exact .inr ⟨P, by rw [cs_close_congr σs h]; exact hP⟩

theorem tAg_cons {σs : List Ty} {env : Env} {x : String} {t : Ty} {ws : List Word} {tn : Torn} (h : tn.x ≠ x)
    (hA : TAg σs env tn) : TAg σs ((x, t, ws) :: env) tn := by
  rcases hA with hA | hP
  · exact .inl (agT_cons h hA)
  · exact .inr hP

/-- **The skeleton invariant**: every static variable and torn read agrees with its run-time binding. -/
structure SkC (cx : Cx) (σs : List Ty) (env : Env) : Prop where
  vars : ∀ y T b, (y, T, b) ∈ cx.vars → AgT σs env y T
  torn : ∀ tn ∈ cx.torn, TAg σs env tn

/-- `c`'s entries are among `cx`'s, up to `cs`. -/
structure Sim (cx c : Cx) : Prop where
  vars : ∀ y T b, (y, T, b) ∈ c.vars → ∃ U b', (y, U, b') ∈ cx.vars ∧ cs T = cs U
  torn : ∀ tn ∈ c.torn, ∃ tn' ∈ cx.torn, tn.x = tn'.x ∧ cs tn.ty = cs tn'.ty

abbrev Tbl := List (String × Ty)

/-- Every variable's code kind is the code kind of an entry for it in the binder table. -/
def KT (cx : Cx) (tbl : Tbl) : Prop :=
  ∀ y T b, (y, T, b) ∈ cx.vars → ∃ U, (y, U) ∈ tbl ∧ codeK T = codeK U

theorem sim_refl (cx : Cx) : Sim cx cx :=
  ⟨fun y T b h => ⟨T, b, h, rfl⟩, fun tn h => ⟨tn, h, rfl, rfl⟩⟩

theorem sim_trans {a b c : Cx} (h1 : Sim a b) (h2 : Sim b c) : Sim a c := by
  refine ⟨fun y T bb h => ?_, fun tn h => ?_⟩
  · obtain ⟨U, b', hU, e1⟩ := h2.vars y T bb h
    obtain ⟨V, b'', hV, e2⟩ := h1.vars y U b' hU
    exact ⟨V, b'', hV, e1.trans e2⟩
  · obtain ⟨tn', h', e1, e2⟩ := h2.torn tn h
    obtain ⟨tn'', h'', e3, e4⟩ := h1.torn tn' h'
    exact ⟨tn'', h'', e1.trans e3, e2.trans e4⟩

theorem sim_of_eq {cx c : Cx} (hv : c.vars = cx.vars) (ht : c.torn = cx.torn) : Sim cx c := by
  refine ⟨fun y T b hm => ⟨T, b, hv ▸ hm, rfl⟩, fun tn hm => ⟨tn, ht ▸ hm, rfl, rfl⟩⟩

theorem skc_sim {cx c : Cx} {σs : List Ty} {env : Env} (hS : SkC cx σs env) (h : Sim cx c) : SkC c σs env := by
  refine ⟨fun y T b hm => ?_, fun tn hm => ?_⟩
  · obtain ⟨U, b', hU, e⟩ := h.vars y T b hm
    exact agT_cs e (hS.vars y U b' hU)
  · obtain ⟨tn', h', e1, e2⟩ := h.torn tn hm
    exact tAg_cs e1 e2 (hS.torn tn' h')

theorem kt_sim {cx c : Cx} {tbl : Tbl} (hK : KT cx tbl) (h : Sim cx c) : KT c tbl := by
  intro y T b hm
  obtain ⟨U, b', hU, e⟩ := h.vars y T b hm
  obtain ⟨V, hV, e2⟩ := hK y U b' hU
  exact ⟨V, hV, (codeK_of_cs e).trans e2⟩

/-! ### The context operations -/

theorem use_inv {cx c : Cx} {a : At} {t : Ty} (h : cx.use a = .ok (t, c)) :
    cx.peek a = .ok t ∧ Sim cx c ∧ c.ke = cx.ke := by
  unfold Cx.use at h
  simp only [bind_ok_iff] at h
  obtain ⟨t1, hp, h⟩ := h
  split at h
  · split at h
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨hp, ⟨fun y T b hm => ?_, fun tn hm => ⟨tn, hm, rfl, rfl⟩⟩, rfl⟩
      simp only [List.mem_map] at hm
      obtain ⟨⟨y', u, b'⟩, h0, he⟩ := hm
      split at he <;> simp only [Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl, rfl⟩ := he <;> exact ⟨_, _, h0, rfl⟩
    · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨hp, sim_refl _, rfl⟩
  · simp only [pure, Except.pure, Except.ok.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨hp, sim_refl _, rfl⟩

theorem sim_use {cx c : Cx} {a : At} {t : Ty} (h : cx.use a = .ok (t, c)) : Sim cx c := (use_inv h).2.1

theorem sim_push (cx : Cx) (n : String) : Sim cx (cx.push n) := by
  refine ⟨fun y T b hm => ?_, fun tn hm => ?_⟩
  · simp only [Cx.push, List.mem_map] at hm
    obtain ⟨⟨y', u, b'⟩, h0, he⟩ := hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, rfl⟩ := he
    exact ⟨u, b', h0, cs_shiftI u 0⟩
  · simp only [Cx.push, List.mem_map] at hm
    obtain ⟨tn0, h0, rfl⟩ := hm
    exact ⟨tn0, h0, rfl, cs_shiftI _ 0⟩

theorem sim_tornMap (cx : Cx) (f : Torn → Torn) (hx : ∀ tn, (f tn).x = tn.x) (hy : ∀ tn, (f tn).ty = tn.ty) :
    Sim cx { cx with torn := cx.torn.map f } := by
  refine ⟨fun y T b hm => ⟨T, b, hm, rfl⟩, fun tn hm => ?_⟩
  simp only [List.mem_map] at hm
  obtain ⟨tn0, h0, rfl⟩ := hm
  exact ⟨tn0, h0, hx tn0, by rw [hy]⟩

theorem sim_observe (cx : Cx) (x w : String) (acq : Bool) : Sim cx (observeCx cx x w acq) := by
  refine sim_trans (sim_push cx x) ?_
  unfold observeCx
  refine ⟨fun y T b hm => ⟨T, b, hm, rfl⟩, fun tn hm => ?_⟩
  simp only [List.mem_map] at hm
  obtain ⟨tn0, h0, rfl⟩ := hm
  refine ⟨tn0, h0, ?_, ?_⟩ <;> split <;> rfl

theorem sim_fence (cx : Cx) (f : Fence) : Sim cx (fenceCx cx f) := by
  unfold fenceCx
  dsimp only
  have h1 : Sim cx (if f != .st then
      { cx with torn := cx.torn.map fun (tn : Torn) => { tn with φ := phaseFence tn.φ }
                saws := cx.saws.map fun (w, s, _) => (w, s, true) } else cx) := by
    split
    · refine ⟨fun y T b hm => ⟨T, b, hm, rfl⟩, fun tn hm => ?_⟩
      simp only [List.mem_map] at hm
      obtain ⟨tn0, h0, rfl⟩ := hm
      exact ⟨tn0, h0, rfl, rfl⟩
    · exact sim_refl cx
  split
  · exact sim_trans h1 (sim_of_eq rfl rfl)
  · exact h1

theorem sim_filter (cx : Cx) (q : String × Ty × Bool → Bool) :
    Sim cx { cx with vars := cx.vars.filter q } := by
  refine ⟨fun y T b hm => ⟨T, b, (List.mem_filter.1 hm).1, rfl⟩, fun tn hm => ⟨tn, hm, rfl, rfl⟩⟩

theorem sim_endCx (cx : Cx) (y : String) : Sim cx (cx.endCx y) := by
  refine ⟨fun z T b hm => ?_, fun tn hm => ⟨tn, hm, rfl, rfl⟩⟩
  simp only [Cx.endCx, List.mem_map, List.mem_filter] at hm
  obtain ⟨⟨z', u, b'⟩, ⟨h0, -⟩, he⟩ := hm
  split at he <;> simp only [Prod.mk.injEq] at he <;> obtain ⟨rfl, rfl, rfl⟩ := he <;> exact ⟨_, _, h0, rfl⟩

theorem sim_handOffR (cx : Cx) (T : Ty) : Sim cx (cx.handOffR T) := by
  unfold Cx.handOffR
  split
  · exact sim_refl cx
  · split
    · unfold Cx.handOff
      split
      · exact sim_trans (sim_filter cx _) (sim_of_eq rfl rfl)
      · exact sim_refl cx
    · exact sim_trans (sim_filter cx _) (sim_of_eq rfl rfl)

theorem sim_iteH (b : Bool) (T : Ty) (cx : Cx) : Sim cx (if b = true then cx.handOffR T else cx) := by
  cases b
  · exact sim_refl cx
  · exact sim_handOffR cx T

/-! ### Binding -/

theorem bind_inv {cx c : Cx} {x : String} {t : Ty} (h : cx.bind x t = .ok c) :
    c = { cx with vars := (x, t, true) :: cx.vars } ∧ (∀ y T b, (y, T, b) ∈ cx.vars → y ≠ x) ∧
      (∀ tn ∈ cx.torn, tn.x ≠ x) := by
  refine ⟨bind_eq h, ?_⟩
  cases hv : (cx.vars.any (·.1 == x) || cx.torn.any (·.x == x)) with
  | true => simp [Cx.bind, hv, throw, throwThe, MonadExceptOf.throw] at h
  | false =>
    simp only [Bool.or_eq_false_iff, List.any_eq_false, beq_iff_eq] at hv
    exact ⟨fun y T b hm he => hv.1 (y, T, b) hm he, fun tn hm he => hv.2 tn hm he⟩

/-- What a `let x = op` does to the checker's context: a `Sim` frame, then `x` bound (or a torn read of
`x`), at a type whose erasure, closed at `σs`, is the run-time result's. -/
def OpRes (cx c' : Cx) (σs : List Ty) (x : String) (rt : Ty) : Prop :=
  ∃ c0, Sim cx c0 ∧ (∀ y T b, (y, T, b) ∈ c0.vars → y ≠ x) ∧ (∀ tn ∈ c0.torn, tn.x ≠ x) ∧
    ((∃ T, c'.vars = (x, T, true) :: c0.vars ∧ c'.torn = c0.torn ∧ cs rt = cs (close σs T)) ∨
     (∃ tn : Torn, tn.x = x ∧ c'.vars = c0.vars ∧ c'.torn = tn :: c0.torn ∧
       (cs rt = cs (close σs tn.ty) ∨ ∃ P, cs (close σs tn.ty) = .word (.lit 0) P)))

theorem opRes_bind {cx c0 c' : Cx} {σs : List Ty} {x : String} {rt T : Ty} (hs : Sim cx c0)
    (hb : c0.bind x T = .ok c') (hcs : cs rt = cs (close σs T)) : OpRes cx c' σs x rt := by
  obtain ⟨rfl, h1, h2⟩ := bind_inv hb
  exact ⟨c0, hs, h1, h2, Or.inl ⟨T, rfl, rfl, hcs⟩⟩

theorem skc_opRes {cx c' : Cx} {σs : List Ty} {env : Env} {x : String} {rt : Ty} {ws : List Word}
    (h : OpRes cx c' σs x rt) (hS : SkC cx σs env) : SkC c' σs ((x, rt, ws) :: env) := by
  obtain ⟨c0, hs, hv, ht, hc⟩ := h
  have h0 := skc_sim hS hs
  rcases hc with ⟨T, e1, e2, hcs⟩ | ⟨tn, rfl, e1, e2, hcs⟩
  · refine ⟨fun y U b hm => ?_, fun tn hm => ?_⟩
    · rw [e1] at hm
      rcases List.mem_cons.1 hm with he | hm
      · simp only [Prod.mk.injEq] at he
        obtain ⟨rfl, rfl, rfl⟩ := he
        exact ⟨rt, ws, lookupE_cons_eq, hcs⟩
      · exact agT_cons (hv y U b hm) (h0.vars y U b hm)
    · rw [e2] at hm
      exact tAg_cons (ht tn hm) (h0.torn tn hm)
  · refine ⟨fun y U b hm => ?_, fun tn' hm => ?_⟩
    · rw [e1] at hm
      exact agT_cons (hv y U b hm) (h0.vars y U b hm)
    · rw [e2] at hm
      rcases List.mem_cons.1 hm with rfl | hm
      · rcases hcs with hcs | hP
        · exact .inl ⟨rt, ws, lookupE_cons_eq, hcs⟩
        · exact .inr hP
      · exact tAg_cons (ht tn' hm) (h0.torn tn' hm)

/-- The checker's binder record for `x` after the `let` (`bindersOf`). -/
theorem kt_opRes {cx c' : Cx} {σs : List Ty} {x : String} {rt : Ty} {tbl : Tbl} (h : OpRes cx c' σs x rt)
    (hK : KT cx tbl) (hb : ∀ z ∈ bindersOf c' x, z ∈ tbl) : KT c' tbl := by
  obtain ⟨c0, hs, hv, ht, hc⟩ := h
  have h0 := kt_sim hK hs
  rcases hc with ⟨T, e1, e2, -⟩ | ⟨tn, rfl, e1, -, -⟩
  · intro y U b hm
    rw [e1] at hm
    rcases List.mem_cons.1 hm with he | hm
    · simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      refine ⟨U, hb _ ?_, rfl⟩
      simp [bindersOf, e1]
    · exact h0 y U b hm
  · intro y U b hm
    rw [e1] at hm
    exact h0 y U b hm

/-! ### Operands -/

theorem cs_close_intS (σs : List Ty) (i : Idx) : cs (close σs (.intS i)) = .int := rfl

theorem peek_mem {cx : Cx} {y : String} {t : Ty} (h : cx.peek (.var y) = .ok t) : (y, t, true) ∈ cx.vars :=
  List.mem_of_find?_eq_some (peek_var h)

/-- An operand's run-time value has the erasure of its static type, closed. -/
theorem at_ag {cx : Cx} {σs : List Ty} {env : Env} {a : At} {t : Ty} (hS : SkC cx σs env) (h : cx.peek a = .ok t) :
    ∃ rt ws, evalAt env a = some (rt, ws) ∧ cs rt = cs (close σs t) := by
  cases a with
  | var y => exact hS.vars y t true (peek_mem h)
  | lit n =>
      simp only [Cx.peek, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact ⟨_, _, rfl, rfl⟩
  | unit =>
      simp only [Cx.peek, pure, Except.pure, Except.ok.injEq] at h
      subst h; exact ⟨_, _, rfl, rfl⟩

theorem use_ag {cx c : Cx} {σs : List Ty} {env : Env} {a : At} {t : Ty} (hS : SkC cx σs env)
    (h : cx.use a = .ok (t, c)) : ∃ rt ws, evalAt env a = some (rt, ws) ∧ cs rt = cs (close σs t) :=
  at_ag hS (use_inv h).1

end RSkel
