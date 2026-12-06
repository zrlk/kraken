import WeakCore.S4Start
/-! The loop half of `Q`. `LoopQD` = the call-site part, and at depth ≥ 1 the env-level loop predicate `LoopQE`
plus a call-site state of the running function. One explicit internal hypothesis: `EntryOK` (callee entry); the
tuple tail at `[1]` is `tailLen1`. -/
namespace TermSound
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv

/-- `eraseDups` keeps the length only of a duplicate-free list. -/
theorem eraseDups_len {α : Type} [BEq α] [LawfulBEq α] : ∀ (l : List α),
    l.eraseDups.length ≤ l.length ∧ (l.eraseDups.length = l.length → l.Nodup)
  | [] => by simp
  | a :: l => by
    have hf := List.length_filter_le (fun b => !b == a) l
    obtain ⟨h1, h2⟩ := eraseDups_len (l.filter fun b => !b == a)
    rw [List.eraseDups_cons]
    refine ⟨by simp only [List.length_cons]; omega, fun he => ?_⟩
    simp only [List.length_cons, Nat.add_right_cancel_iff] at he
    have hall := List.length_filter_eq_length_iff.1 (show (l.filter fun b => !b == a).length = l.length by omega)
    have hn := h2 (by omega)
    rw [List.filter_eq_self.2 hall] at hn
    exact List.nodup_cons.2 ⟨fun hm => by simpa using hall a hm, hn⟩
termination_by l => l.length
decreasing_by all_goals (simp only [List.length_cons]; have := List.length_filter_le (fun b => !b == a) l; omega)

/-- a restricted `loop` declaration's body binds distinct names, none of them the argument (`noShadow`). -/
theorem body_fresh {p : Prog} (hR : S4Core.LoopShapeOK p) {d : Decl} (hd : d ∈ p) {fu st ro B}
    (hk : d.kind = .restricted fu st ro (some B)) : d.body.binders.Nodup ∧ d.arg ∉ d.body.binders := by
  have h0 : noShadow d = true := (hR.2 d hd fu st ro B hk).1
  simp only [noShadow, beq_iff_eq] at h0
  have hn := (eraseDups_len _).2 h0
  rw [List.cons_append, List.nodup_cons, List.nodup_append] at hn
  exact ⟨hn.2.2.1, fun hm => hn.1 (List.mem_append_right _ hm)⟩

/-- what `enter` builds. -/
theorem enter_body {g : G} {th th' : TTh} {f : String} {ts : List Ty} {a : At} (h : enter g th f ts a = some th') :
    ∃ d t ws, g.p.find? (·.name == f) = some d ∧ d.name = f ∧ evalAt th.env a = some (t, ws) ∧ th'.term = d.body ∧
      th'.env = [(d.arg, close th'.σs d.argTy, ws)] := by
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨d, hd, ⟨t, ws⟩, hev, rfl⟩ := h
  exact ⟨d, t, ws, hd, by simpa using List.find?_some hd, hev, rfl, rfl⟩

theorem wordsAt_nil (rt : Shp) (ws : List Word) : wordsAt rt ws [] = some ws := by cases rt <;> rfl

/-- a component position of a type is a pair position of its closed shape. -/
theorem shp_close_at {σs : List Ty} {u : Ty} : ∀ (t : Ty) (c : Nat) (q : Pos), tyAt t (c :: q) = some u →
    ∃ a b, shp (close σs t) = .prod (shp (close σs a)) (shp (close σs b)) ∧
      ((c = 0 ∧ tyAt a q = some u) ∨ (c = 1 ∧ tyAt b q = some u)) := by
  intro t
  induction t with
  | prod a b _ _ =>
    intro c q h
    match c, h with
    | 0, h => exact ⟨a, b, rfl, Or.inl ⟨rfl, h⟩⟩
    | 1, h => exact ⟨a, b, rfl, Or.inr ⟨rfl, h⟩⟩
    | _ + 2, h => simp [tyAt] at h
  | refine t ψ ih => intro c q h; exact ih c q (by simpa only [tyAt] using h)
  | _ => intro c q h; simp [tyAt] at h

/-- an integer component is one word. -/
theorem wc_close_int {σs : List Ty} {a : Ty} {i : Idx} (h : tyAt a [] = some (.intS i)) : (shp (close σs a)).wc = some 1 := by
  simp only [tyAt, Option.some.injEq] at h; subst h; rfl

/-- a merge that is not `bad` has branches that are not `bad` (and agree). -/
theorem merge_ok {a b : Tail} {q : Pos} {j : Nat} (h : a.merge b = .noTail ∨ a.merge b = .bounded q j) :
    (a = .noTail ∨ a = .bounded q j) ∧ (b = .noTail ∨ b = .bounded q j) := by
  cases a <;> cases b <;> simp_all [Tail.merge] <;> (split at h <;> simp_all)

/-- a judged self tail passes a variable. -/
theorem sbw_self_var {d : Decl} {vs dec nam tup guard} {is : List String} {a : At} {ts : List Ty} {q : Pos} {j : Nat}
    (h : selfBoundW d vs dec nam tup guard (.tail d.name is a ts) = .noTail ∨
      selfBoundW d vs dec nam tup guard (.tail d.name is a ts) = .bounded q j) :
    ∃ x, a = .var x ∧ selfBoundW d vs dec nam tup guard (.tail d.name is (.var x) ts) = .bounded q j := by
  cases a with
  | var x =>
    refine ⟨x, rfl, h.resolve_left fun h0 => ?_⟩
    simp only [selfBoundW, bne_self_eq_false, Bool.false_eq_true, ite_false] at h0
    repeat' split at h0
    all_goals cases h0
  | _ => simp [selfBoundW] at h

/-- The type substitution installed by `enter`. -/
theorem enter_σs {g : G} {th th' : TTh} {f : String} {ts : List Ty} {a : At}
    (h : enter g th f ts a = some th') : th'.σs = (ts.map (close th.σs)).reverse := by
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, ⟨_, _⟩, -, rfl⟩ := h; rfl

/-- A callee's instantiated argument type has the shape of the passed value. -/
theorem arg_shp {p : Prog} (hT : ProgT p) {d : Decl} (hd : d ∈ p) {cx c₁ is ts at_ rt t σs rt0 ws0}
    (hinst : instantiate cx d is ts = .ok (at_, rt)) (hsub : SubS c₁ t at_) (hl0 : Lay σs t rt0 ws0) :
    shp (close (ts.map (close σs)).reverse d.argTy) = shp rt0 := by
  obtain ⟨us, hlen, rfl, -⟩ := instantiate_ok hinst
  obtain ⟨hwa, -⟩ := hT d hd
  rw [(Lay_canon hsub hl0).1]
  exact (shp_of_skel (skel_call σs ts us d.argTy (hlen ▸ TvB_skel _ _ _ hwa))).symm

/-- the callee's closed argument type has the shape of the call argument's runtime type (call arm). -/
theorem argShp_call {p : Prog} (hT : ProgT p) {th : TTh} {E Tot} {x f : String} {is : List String} {a : At}
    {ts : List Ty} {e : Expr} {d : Decl} {t : Ty} {ws : List Word} (hre : ThInvRE p E th Tot)
    (ht : th.term = .let_ x (.call f is a ts) e) (hd : p.find? (·.name == f) = some d)
    (hev : evalAt th.env a = some (t, ws)) : shp (close (ts.map (close th.σs)).reverse d.argTy) = shp t := by
  obtain ⟨ρ, η, cx, Rf, Rs, -, hE, hTK, -, hi, -⟩ := hre
  have hTy := hTK.1
  rw [ht] at hTy
  cases hTy with
  | let_ hop he =>
    cases hop with
    | call hfind hinst hu _ hsub hb =>
      have hd' := find_ok hfind
      rw [hd] at hd'; cases hd'
      obtain ⟨rt0, ws0, -, -, hea, -, hl0, -⟩ := useR hu hi hE.2.2.1
      rw [hev] at hea; cases hea
      exact arg_shp hT (List.mem_of_find?_eq_some hd) hinst hsub hl0

/-- the callee's closed argument type has the shape of the tail argument's runtime type (tail arm). -/
theorem argShp_tail {p : Prog} (hT : ProgT p) {th : TTh} {E Tot} {f : String} {is : List String} {a : At}
    {ts : List Ty} {d : Decl} {t : Ty} {ws : List Word} (hre : ThInvRE p E th Tot)
    (ht : th.term = .tail f is a ts) (hd : p.find? (·.name == f) = some d)
    (hev : evalAt th.env a = some (t, ws)) : shp (close (ts.map (close th.σs)).reverse d.argTy) = shp t := by
  obtain ⟨ρ, η, cx, Rf, Rs, -, hE, hTK, -, hi, -⟩ := hre
  have hTy := hTK.1
  rw [ht] at hTy
  cases hTy with
  | @tail _ _ _ _ _ _ d' at_ rt t hfind hinst hu _ hsub hsubr =>
    have hd' := find_ok hfind
    rw [hd] at hd'; cases hd'
    obtain ⟨rt0, ws0, -, -, hea, -, hl0, -⟩ := useR hu hi hE.2.2.1
    rw [hev] at hea; cases hea
    exact arg_shp hT (List.mem_of_find?_eq_some hd) hinst hsub hl0

/-- **the tuple tail at `[1]`** (formerly the hole `TailLen1`): the callee's closed argument type has the shape of the
tail argument's runtime type, so its left part is the shape of the runtime left part. One-step typing of the tail
(`ThInvRE`'s `cx`) + `ProgT`, as inside the base layer's `tstep_tailR`. -/
theorem tailLen1 {p : Prog} (hT : ProgT p) {g : G} {th th' : TTh} {E Tot} {f : String} {is : List String} {a : String}
    {ts : List Ty} {d : Decl} {rs rk : Ty} {ws : List Word} {R0 R1 : Shp} (hg : g.p = p) (hre : ThInvRE p E th Tot)
    (ht : th.term = .tail f is (.var a) ts) (hen : enter g th f ts (.var a) = some th')
    (hd : p.find? (·.name == f) = some d) (hl : lookupE th.env a = some (.prod rs rk, ws))
    (hs : shp (close th'.σs d.argTy) = .prod R0 R1) : R0 = shp rs := by
  rw [enter_σs hen, argShp_tail hT hre ht hd hl] at hs
  simp only [shp] at hs
  cases hs; rfl

/-- the pair step: the left source's words have its runtime width (its `Lay`, one-step typing). -/
theorem pair_len {p : Prog} {E Tot} {th : TTh} {x a b : String} {e : Expr} {ra : Ty} {wa : List Word}
    (hre : ThInvRE p E th Tot) (ht : th.term = .let_ x (.pair (.var a) (.var b)) e)
    (ha : lookupE th.env a = some (ra, wa)) : (shp ra).wc = some wa.length := by
  obtain ⟨ρ, η, cx, Rf, Rs, -, hE, hTK, -, hi, -⟩ := hre
  have hTy := hTK.1
  rw [ht] at hTy
  cases hTy with
  | let_ hop he =>
    cases hop with
    | pair hua hub hbind =>
      obtain ⟨rt0, ws0, -, -, hea, -, hl0, -⟩ := useR hua hi hE.2.2.1
      simp only [evalAt] at hea
      rw [ha] at hea; cases hea
      obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 hl0.2.2.1
      obtain ⟨us, hus, rfl⟩ := wc_some hn
      rw [shp_wc, hn, hl0.1 us hus]

/-- A `loop` body entered with an argument whose counter words are within the bound satisfies `LoopQE`. -/
theorem loopQB_body {d : Decl} {c : Nat} {σs : List Ty} {ws : List Word} {q : Pos} {j : Nat}
    (hfr : d.body.binders.Nodup ∧ d.arg ∉ d.body.binders) (h1 : selfBound d d.body = .bounded q j)
    (hcq : ∀ w n, wordsAt (shp (close σs d.argTy)) ws q = some w → NumW w n → n ≤ c) :
    LoopQB d c d.body [(d.arg, close σs d.argTy, ws)] := by
  obtain ⟨hnd, hna⟩ := hfr
  refine ⟨q, j, [(d.arg, [])], [], [], [], [], h1, Or.inr h1,
    ⟨fun _ _ h => by simp at h, fun _ _ h => by simp at h, fun k0 q0 hq0 => ?_⟩, fun z hz => ?_, (fun _ h => by cases h),
    hnd, fun z hz => ?_⟩
  · cases hb : (d.arg == k0) with
    | false => simp [argPosOf, hb] at hq0
    | true =>
      obtain rfl := beq_iff_eq.1 hb
      simp only [argPosOf, List.find?_cons, hb, Option.map_some, Option.some.injEq] at hq0
      subst hq0
      refine ⟨close σs d.argTy, ws, by simp [lookupE], fun q' w n hq' _ hw hnw => ?_⟩
      simp only [List.nil_append] at hq'; subst hq'
      exact hcq w n hw hnw
  · simp only [cohNames, List.map_cons, List.map_nil, List.append_nil, List.flatMap_nil,
      List.mem_singleton] at hz
    subst hz; simp [lookupE]
  · have hne : d.arg ≠ z := fun he => hna (he ▸ hz)
    simp [lookupE, hne]

theorem loopQE_body {p : Prog} (hR : S4Core.LoopShapeOK p) {fn : String} {d0 : Decl} {σs : List Ty} {ws : List Word}
    (hd0 : p.find? (·.name == fn) = some d0)
    (hc : ∀ d, p.find? (·.name == fn) = some d → ∀ fu st ro B, d.kind = .restricted fu st ro (some B) →
      ∃ q j, selfBound d d.body = .bounded q j ∧
        ∀ w n, wordsAt (shp (close σs d.argTy)) ws q = some w → NumW w n → n ≤ B) :
    LoopQE p fn d0.body [(d0.arg, close σs d0.argTy, ws)] := by
  intro d hd fu st ro B hk
  have hdd : d = d0 := Option.some.inj (hd.symm.trans hd0)
  subst hdd
  obtain ⟨q, j, h1, hcq⟩ := hc d hd fu st ro B hk
  exact loopQB_body (body_fresh hR (List.mem_of_find?_eq_some hd) hk) h1 hcq

/-- **the loop self tail**: at counter bound `c` the tested index is a nonzero number at most `c`, so `1 ≤ c`, and the
new body holds at `c - 1`. -/
theorem loopQB_self {p : Prog} (hT : ProgT p) {g : G} {th th' : TTh} {E Tot} {d : Decl} {c : Nat}
    {is : List String} {a : At} {ts : List Ty} (hg : g.p = p) (hre : ThInvRE p E th Tot)
    (hd : p.find? (·.name == d.name) = some d) (hfr : d.body.binders.Nodup ∧ d.arg ∉ d.body.binders)
    (ht : th.term = .tail d.name is a ts) (hq : LoopQB d c th.term th.env) (hen : enter g th d.name ts a = some th') :
    1 ≤ c ∧ LoopQB d (c - 1) th'.term th'.env := by
  obtain ⟨d0, t, ws, hd0, -, hev, hterm, henv⟩ := enter_body hen
  rw [hterm, henv]
  rw [hg, hd] at hd0; cases hd0
  obtain ⟨q, j, vs, dec, nam, tup, guard, h1, h2, h3, -, hgd, -, -⟩ := hq
  rw [ht] at h2
  obtain ⟨x, rfl, hb⟩ := sbw_self_var h2
  obtain ⟨k', k, hkk, -, hkg, hpos, hty, hcase⟩ := sbw_tail hb
  obtain ⟨hdec, htup, hvs⟩ := h3
  obtain ⟨rk, wk, rx, wx, hlk, hlx, hlen, hn⟩ := hdec k' k hkk
  obtain ⟨rk2, wk2, hlk2, hB⟩ := hvs k q hpos
  rw [hlk] at hlk2; cases hlk2
  obtain ⟨rk3, wk3, hlk3, m0, hm0, hm0z⟩ := hgd k hkg
  rw [hlk] at hlk3; cases hlk3
  have hc1 : 1 ≤ c := by
    have := hB [] wk m0 (by simp) hty (wordsAt_nil _ _) hm0
    omega
  have hkB : ∀ n, NumW wx n → n ≤ c - 1 := fun n hw => by
    obtain ⟨m, hm, rfl⟩ := hn n hw
    have := hB [] wk m (by simp) hty (wordsAt_nil _ _) hm
    omega
  simp only [evalAt] at hev
  -- the words at `q` of the new argument are `k'`'s
  have hwx : wordsAt (shp (close th'.σs d.argTy)) ws q = some wx := by
    rcases hcase with ⟨rfl, rfl⟩ | ⟨x', ps, s, hf, rfl⟩ | ⟨x', ps, s, hf, rfl⟩
    · rw [hev] at hlx; cases hlx; exact wordsAt_nil _ _
    · obtain ⟨_, _, _, _, _, _, e1, e2, -, -, e5, -⟩ := htup x _ hf k' s rfl
      rw [hev] at e1; cases e1; rw [hlx] at e2; cases e2; subst e5
      obtain ⟨a0, b0, hs, hc⟩ := shp_close_at (σs := th'.σs) d.argTy 0 [] hty
      rcases hc with ⟨-, ha⟩ | ⟨h01, -⟩
      · simp only [hs, wordsAt, wc_close_int ha, Option.bind_some, wordsAt_nil, List.take_left' hlen]
      · cases h01
    · obtain ⟨_, _, _, _, _, _, e1, e2, e3, e4, e5, e6⟩ := htup x _ hf s k' rfl
      rw [hev] at e1; cases e1; rw [hlx] at e3; cases e3; subst e5 e4
      obtain ⟨a0, b0, hs, -⟩ := shp_close_at (σs := th'.σs) d.argTy 1 [] hty
      have hl := (tailLen1 hT hg hre ht hen hd hev hs) ▸ e6
      simp only [hs, wordsAt, hl, Option.bind_some, wordsAt_nil, List.drop_left]
  exact ⟨hc1, loopQB_body hfr h1 fun w n hw hnw => by rw [hwx] at hw; cases hw; exact hkB n hnw⟩

theorem loopQE_self {p : Prog} (hT : ProgT p) (hR : S4Core.LoopShapeOK p) {g : G} {th th' : TTh} {E Tot}
    {fn : String} {is : List String} {a : At} {ts : List Ty} (hg : g.p = p) (hre : ThInvRE p E th Tot)
    (ht : th.term = .tail fn is a ts) (hq : LoopQE p fn th.term th.env) (hen : enter g th fn ts a = some th') :
    LoopQE p fn th'.term th'.env := by
  intro d hd fu st ro B hk
  have hname : d.name = fn := by simpa using List.find?_some hd
  subst hname
  exact loopQB_mono (loopQB_self hT hg hre hd (body_fresh hR (List.mem_of_find?_eq_some hd) hk) ht
    (hq d hd fu st ro B hk) hen).2 (Nat.sub_le B 1)

/-- the `let` forms `selfBoundW` records; every other `let` passes through. -/
theorem sbw_let (x : String) (op : Op) (e : Expr) :
    (∀ d vs dec nam tup guard, selfBoundW d vs dec nam tup guard (.let_ x op e) = selfBoundW d vs dec nam tup guard e) ∨
    (∃ k, op = .sub (.var k) (.lit 1)) ∨ (∃ k, op = .nameI (.var k)) ∨ (∃ a b, op = .pair (.var a) (.var b)) := by
  cases op with
  | sub a b =>
    rcases a with k | n | _ <;> rcases b with k2 | (_ | _ | n2) | _
    all_goals first | exact Or.inr (Or.inl ⟨_, rfl⟩) | (left; intros; simp [selfBoundW])
  | nameI a =>
    rcases a with k | n | _
    all_goals first | exact Or.inr (Or.inr (Or.inl ⟨_, rfl⟩)) | (left; intros; simp [selfBoundW])
  | pair a b =>
    rcases a with k | n | _ <;> rcases b with k2 | n2 | _
    all_goals first | exact Or.inr (Or.inr (Or.inr ⟨_, _, rfl⟩)) | (left; intros; simp [selfBoundW])
  | _ => left; intros; simp [selfBoundW]

/-- the step of `let x = k − 1`: one word, the truncated decrement of `k`'s value when that is a number. -/
theorem tstep_dec_words {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {x k : String} {e : Expr}
    (hterm : th.term = .let_ x (.sub (.var k) (.lit 1)) e) :
    ∀ r ∈ tstep g mem pairs th, ∃ t ws rk wk, lookupE th.env k = some (rk, wk) ∧ r.2.2.env = (x, t, ws) :: th.env ∧
      ws.length = 1 ∧ ∀ n, NumW ws n → ∃ m, NumW wk m ∧ n = m - 1 := by
  intro r hr
  simp only [tstep, hterm, evalOp, evalAt, ol, List.mem_map] at hr
  obtain ⟨⟨s', t, ws⟩, hm, rfl⟩ := hr
  cases hk : lookupE th.env k with
  | none => simp [hk] at hm
  | some v =>
    obtain ⟨rk, wk⟩ := v
    simp only [hk, Option.bind_eq_bind, Option.bind_some] at hm
    split at hm
    · rename_i x0 y0 hy
      simp only [Option.pure_def, Option.toList_some, List.mem_singleton, Prod.mk.injEq] at hm
      obtain ⟨-, -, rfl⟩ := hm
      simp only [List.cons.injEq, and_true] at hy; subst hy
      refine ⟨t, _, rk, [x0], rfl, rfl, rfl, fun n hn => ?_⟩
      simp only [NumW, List.map_cons, List.map_nil, subW, cst, Promises.TVal.mk0] at hn ⊢
      split at hn
      · rename_i n0 m0 hx h1
        cases h1; simp only [List.cons.injEq, WeakMem.Val.num.injEq, and_true] at hn
        exact ⟨n0, by rw [hx], hn.symm⟩
      · simp at hn
    · simp at hm

/-- the step of `let x = (a, b)`: `x` holds `a`'s words then `b`'s, at the pair type. -/
theorem tstep_pair_words {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {x a b : String} {e : Expr}
    (hterm : th.term = .let_ x (.pair (.var a) (.var b)) e) :
    ∀ r ∈ tstep g mem pairs th, ∃ ra wa rb wb, lookupE th.env a = some (ra, wa) ∧ lookupE th.env b = some (rb, wb) ∧
      r.2.2.env = (x, .prod ra rb, wa ++ wb) :: th.env := by
  intro r hr
  simp only [tstep, hterm, evalOp, evalAt, ol, List.mem_map] at hr
  obtain ⟨⟨s', t, ws⟩, hm, rfl⟩ := hr
  cases ha : lookupE th.env a with
  | none => simp [ha] at hm
  | some va =>
    cases hb : lookupE th.env b with
    | none => simp [ha, hb] at hm
    | some vb =>
      obtain ⟨ra, wa⟩ := va; obtain ⟨rb, wb⟩ := vb
      simp [ha, hb] at hm
      obtain ⟨-, rfl, rfl⟩ := hm
      exact ⟨ra, wa, rb, wb, rfl, rfl, rfl⟩

/-- a new decrement entry `x ↦ k`. -/
theorem loopCohE_dec {d : Decl} {B j : Nat} {qc : Pos} {env : Env} {vs dec tup} {x k : String}
    (h : LoopCohE d B j qc env vs dec tup)
    (hk : ∃ rk wk rx wx, lookupE env k = some (rk, wk) ∧ lookupE env x = some (rx, wx) ∧ wx.length = 1 ∧
      ∀ n, NumW wx n → ∃ m, NumW wk m ∧ n = m - 1) :
    LoopCohE d B j qc env vs ((x, k) :: dec) tup := by
  refine ⟨fun y k' hy => ?_, h.2.1, h.2.2⟩
  cases hxy : (x == y) with
  | true => obtain rfl := beq_iff_eq.1 hxy; simp at hy; subst hy; exact hk
  | false => simp only [List.find?_cons, hxy] at hy; exact h.1 y k' hy

/-- a new pair entry `x ↦ (a, b)`. -/
theorem loopCohE_tup {d : Decl} {B j : Nat} {qc : Pos} {env : Env} {vs dec tup} {x a b : String} {ps : List (Option Pos)}
    (h : LoopCohE d B j qc env vs dec tup)
    (hx : ∃ rx wx ra wa rb wb, lookupE env x = some (rx, wx) ∧ lookupE env a = some (ra, wa) ∧
      lookupE env b = some (rb, wb) ∧ rx = .prod ra rb ∧ wx = wa ++ wb ∧ (shp ra).wc = some wa.length) :
    LoopCohE d B j qc env vs dec ((x, ps, [a, b]) :: tup) := by
  refine ⟨h.1, fun y e he a' b' hab => ?_, h.2.2⟩
  cases hxy : (x == y) with
  | true =>
    obtain rfl := beq_iff_eq.1 hxy; simp at he; subst he
    simp only [List.cons.injEq, and_true] at hab; obtain ⟨rfl, rfl⟩ := hab; exact hx
  | false => simp only [List.find?_cons, hxy] at he; exact h.2.1 y e he a' b' hab

/-- a new argument component `z` at position `pz`. -/
theorem loopCohE_vs {d : Decl} {B j : Nat} {qc : Pos} {env : Env} {vs dec tup} {z : String} {pz : Pos}
    (h : LoopCohE d B j qc env vs dec tup)
    (hz : ∃ rk wk, lookupE env z = some (rk, wk) ∧ ∀ q' w n, pz ++ q' = qc →
      tyAt d.argTy qc = some (.intS (.var (d.idx.length - 1 - j))) → wordsAt (shp rk) wk q' = some w → NumW w n → n ≤ B) :
    LoopCohE d B j qc env ((z, pz) :: vs) dec tup := by
  refine ⟨h.1, h.2.1, fun k q hq => ?_⟩
  cases hxy : (z == k) with
  | true => obtain rfl := beq_iff_eq.1 hxy; simp [argPosOf] at hq; subst hq; exact hz
  | false => simp only [argPosOf, List.find?_cons, hxy] at hq; exact h.2.2 k q hq

/-- binding names the coherence does not read keeps it. -/
theorem loopCohE_app {d : Decl} {B j : Nat} {qc : Pos} {env : Env} {vs dec tup} : ∀ {new : Env},
    (∀ z ∈ new.map (·.1), z ∉ cohNames vs dec tup) → LoopCohE d B j qc env vs dec tup →
    LoopCohE d B j qc (new ++ env) vs dec tup
  | [], _, h => h
  | (x, t, ws) :: new, hf, h =>
    loopCohE_cons (hf x (by simp)) (loopCohE_app (fun z hz => hf z (by simp [hz])) h)

/-- **descend**: code `t` over `env` continues as `e'` over `new ++ env`, `new` and `e'` binding names of `t`; given the
new walk state, `LoopQE` holds at `e'`. -/
theorem loopQB_desc {d : Decl} {B : Nat} {t e' : Expr} {env new : Env} (hq : LoopQB d B t env)
    (hsl : List.Sublist ((new.map (·.1)).reverse ++ e'.binders) t.binders)
    (hstep : ∀ q j vs dec nam tup guard,
      (selfBoundW d vs dec nam tup guard t = .noTail ∨ selfBoundW d vs dec nam tup guard t = .bounded q j) →
      t.binders.Nodup → (∀ z ∈ t.binders, lookupE env z = none) → (∀ z ∈ cohNames vs dec tup, lookupE env z ≠ none) →
      (∀ z ∈ cohNames vs dec tup, lookupE (new ++ env) z ≠ none) → LoopCohE d B j q (new ++ env) vs dec tup →
      GuardE guard (new ++ env) →
      ∃ vs' dec' nam' tup' guard', (selfBoundW d vs' dec' nam' tup' guard' e' = .noTail ∨
        selfBoundW d vs' dec' nam' tup' guard' e' = .bounded q j) ∧ LoopCohE d B j q (new ++ env) vs' dec' tup' ∧
        (∀ z ∈ cohNames vs' dec' tup', lookupE (new ++ env) z ≠ none) ∧ GuardE guard' (new ++ env)) :
    LoopQB d B e' (new ++ env) := by
  obtain ⟨q, j, vs, dec, nam, tup, guard, h1, h2, h3, h4, hg, h5, h6⟩ := hq
  have hnd' := List.nodup_append.1 (h5.sublist hsl)
  have hfr : ∀ z ∈ new.map (·.1), z ∉ cohNames vs dec tup := fun z hz hc =>
    h4 z hc (h6 z (hsl.subset (List.mem_append_left _ (List.mem_reverse.2 hz))))
  have h4' : ∀ z ∈ cohNames vs dec tup, lookupE (new ++ env) z ≠ none := fun z hz => by
    rw [lookupE_app_ne (fun hm => hfr z hm hz)]; exact h4 z hz
  have hg' : GuardE guard (new ++ env) := fun k hk => by
    obtain ⟨rk, wk, hl, hn⟩ := hg k hk
    refine ⟨rk, wk, ?_, hn⟩
    rw [lookupE_app_ne (fun hm => by
      rw [h6 k (hsl.subset (List.mem_append_left _ (List.mem_reverse.2 hm)))] at hl; cases hl)]
    exact hl
  obtain ⟨vs', dec', nam', tup', guard', g2, g3, g4, g5⟩ :=
    hstep q j vs dec nam tup guard h2 h5 h6 h4 h4' (loopCohE_app hfr h3) hg'
  refine ⟨q, j, vs', dec', nam', tup', guard', h1, g2, g3, g4, g5, hnd'.2.1, fun z hz => ?_⟩
  have hn : z ∉ new.map (·.1) := fun hm => hnd'.2.2 z (List.mem_reverse.2 hm) z hz rfl
  rw [lookupE_app_ne hn]; exact h6 z (hsl.subset (List.mem_append_right _ hz))

/-- membership in the coherence names after a new `dec` entry. -/
theorem mem_cohNames_dec {vs dec tup} {x k z : String} (h : z ∈ cohNames vs ((x, k) :: dec) tup) :
    z = x ∨ z = k ∨ z ∈ cohNames vs dec tup := by
  simp only [cohNames, List.map_cons, List.mem_append, List.mem_cons] at h ⊢; grind

/-- membership in the coherence names after a new `tup` entry. -/
theorem mem_cohNames_tup {vs dec tup} {x a b z : String} {ps : List (Option Pos)}
    (h : z ∈ cohNames vs dec ((x, ps, [a, b]) :: tup)) : z = x ∨ z = a ∨ z = b ∨ z ∈ cohNames vs dec tup := by
  simp only [cohNames, List.map_cons, List.flatMap_cons, List.mem_append, List.mem_cons, List.not_mem_nil] at h ⊢
  grind

/-- membership in the coherence names after a new `vs` entry. -/
theorem mem_cohNames_vs {vs dec tup} {x z : String} {px : Pos} (h : z ∈ cohNames ((x, px) :: vs) dec tup) :
    z = x ∨ z ∈ cohNames vs dec tup := by
  simp only [cohNames, List.map_cons, List.mem_append, List.mem_cons] at h ⊢; grind

theorem lookupE_cons_self (x : String) (t : Ty) (ws : List Word) (env : Env) :
    lookupE ((x, t, ws) :: env) x = some (t, ws) := by
  simp [lookupE]

/-- a name the code binds differs from every name `env` already holds. -/
theorem binder_ne {t : Expr} {env : Env} {x k : String} {v : Ty × List Word}
    (h6 : ∀ z ∈ t.binders, lookupE env z = none) (hx : x ∈ t.binders) (hk : lookupE env k = some v) : x ≠ k := by
  rintro rfl; rw [h6 x hx] at hk; cases hk

/-- the plain `let` step keeps `LoopQE`. -/
theorem loopQB_let_step {p : Prog} {d : Decl} {B : Nat} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh}
    {x : String} {op : Op} {e : Expr} {E Tot} (hre : ThInvRE p E th Tot) (hterm : th.term = .let_ x op e) (hc : ∀ f is a ts, op ≠ .call f is a ts)
    (hcc : ∀ f a, op ≠ .callc f a) (hq : LoopQB d B th.term th.env) :
    ∀ r ∈ tstep g mem pairs th, LoopQB d B r.2.2.term r.2.2.env := by
  intro r hr
  rw [hterm] at hq
  have hsl : ∀ t ws, List.Sublist ((([(x, t, ws)] : Env).map (·.1)).reverse ++ e.binders) (Expr.let_ x op e).binders :=
    fun _ _ => List.Sublist.refl _
  have hxb : x ∈ (Expr.let_ x op e).binders := List.mem_cons_self ..
  rw [(tstep_let_env hterm hc hcc r hr).1]
  rcases sbw_let x op e with hp | ⟨k, rfl⟩ | ⟨k, rfl⟩ | ⟨a, b, rfl⟩
  · obtain ⟨t, ws, he⟩ := (tstep_let_env hterm hc hcc r hr).2
    rw [he]; exact loopQB_let (fun {vs dec nam tup guard} => hp d vs dec nam tup guard) hq t ws
  · obtain ⟨t, ws, rk, wk, hk, he, hl, hn⟩ := tstep_dec_words hterm r hr
    rw [he]
    refine loopQB_desc (new := [(x, t, ws)]) hq (hsl t ws) fun q j vs dec nam tup guard h2 _ h6 _ h4' h3 hg => ?_
    have hk' : lookupE ((x, t, ws) :: th.env) k = some (rk, wk) := by
      rw [lookupE_cons_ne (binder_ne h6 hxb hk)]; exact hk
    refine ⟨vs, (x, k) :: dec, nam, tup, guard, by simpa only [selfBoundW] using h2,
      loopCohE_dec h3 ⟨rk, wk, t, ws, hk', lookupE_cons_self .., hl, hn⟩, fun z hz => ?_, hg⟩
    show lookupE ((x, t, ws) :: th.env) z ≠ none
    rcases mem_cohNames_dec hz with rfl | rfl | hz
    · rw [lookupE_cons_self]; simp
    · rw [hk']; simp
    · exact h4' z hz
  · obtain ⟨t, ws, he⟩ := (tstep_let_env hterm hc hcc r hr).2
    rw [he]
    exact loopQB_desc (new := [(x, t, ws)]) hq (hsl t ws) fun q j vs dec nam tup guard h2 _ _ _ h4' h3 hg =>
      ⟨vs, dec, (x, k) :: nam, tup, guard, by simpa only [selfBoundW] using h2, h3, h4', hg⟩
  · obtain ⟨ra, wa, rb, wb, ha, hb, he⟩ := tstep_pair_words hterm r hr
    rw [he]
    refine loopQB_desc (new := [(x, .prod ra rb, wa ++ wb)]) hq (hsl _ _)
      fun q j vs dec nam tup guard h2 _ h6 _ h4' h3 hg => ?_
    have ha' : lookupE ((x, .prod ra rb, wa ++ wb) :: th.env) a = some (ra, wa) := by
      rw [lookupE_cons_ne (binder_ne h6 hxb ha)]; exact ha
    have hb' : lookupE ((x, .prod ra rb, wa ++ wb) :: th.env) b = some (rb, wb) := by
      rw [lookupE_cons_ne (binder_ne h6 hxb hb)]; exact hb
    refine ⟨vs, dec, nam, (x, [argPosOf vs a, argPosOf vs b], [a, b]) :: tup, guard,
      by simpa only [selfBoundW] using h2,
      loopCohE_tup h3 ⟨_, _, ra, wa, rb, wb, lookupE_cons_self .., ha', hb', rfl, rfl, pair_len hre hterm ha⟩, fun z hz => ?_, hg⟩
    show lookupE ((x, .prod ra rb, wa ++ wb) :: th.env) z ≠ none
    rcases mem_cohNames_tup hz with rfl | rfl | rfl | hz
    · rw [lookupE_cons_self]; simp
    · rw [ha']; simp
    · rw [hb']; simp
    · exact h4' z hz

theorem loopQE_let_step {p : Prog} {fn : String} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh}
    {x : String} {op : Op} {e : Expr} {E Tot} (hre : ThInvRE p E th Tot) (hterm : th.term = .let_ x op e) (hc : ∀ f is a ts, op ≠ .call f is a ts)
    (hcc : ∀ f a, op ≠ .callc f a) (hq : LoopQE p fn th.term th.env) :
    ∀ r ∈ tstep g mem pairs th, LoopQE p fn r.2.2.term r.2.2.env :=
  fun r hr d hd fu st ro B hk => loopQB_let_step hre hterm hc hcc (hq d hd fu st ro B hk) r hr

/-- the non-`let` descents: `t` continues as `e'`, the env gaining `ns` (newest first). -/
inductive DSub : Expr → Expr → List String → Prop
  | split (a : At) (x y : String) (e : Expr) : DSub (.split a x y e) e [y, x]
  | unpack (a : At) (i x : String) (e : Expr) : DSub (.unpack a i x e) e [x]
  | unpackT (a : At) (α x : String) (e : Expr) : DSub (.unpackT a α x e) e [x]
  | region (a : At) (r p t : String) (e : Expr) : DSub (.region a r p t e) e [t, p]
  | openPub (a : At) (r p c : String) (e : Expr) : DSub (.openPub a r p c e) e [c, p]
  | case1 (a : At) (x : String) (e₁ : Expr) (y : String) (e₂ : Expr) : DSub (.case a x e₁ y e₂) e₁ [x]
  | case2 (a : At) (x : String) (e₁ : Expr) (y : String) (e₂ : Expr) : DSub (.case a x e₁ y e₂) e₂ [y]
  | ifnull1 (a : At) (e₁ : Expr) (y : String) (e₂ : Expr) : DSub (.ifnull a e₁ y e₂) e₁ []
  | ifnull2 (a : At) (e₁ : Expr) (y : String) (e₂ : Expr) : DSub (.ifnull a e₁ y e₂) e₂ [y]
  | parity1 (a : At) (k : String) (e₁ e₂ : Expr) : DSub (.parity a k e₁ e₂) e₁ []
  | parity2 (a : At) (k : String) (e₁ e₂ : Expr) : DSub (.parity a k e₁ e₂) e₂ []
  | ifeq1 (a b : At) (e₁ e₂ : Expr) : DSub (.ifeq a b e₁ e₂) e₁ []
  | ifeq2 (a b : At) (e₁ e₂ : Expr) : DSub (.ifeq a b e₁ e₂) e₂ []
  | iflt1 (a b : At) (x : String) (e₁ e₂ : Expr) : DSub (.iflt a b x e₁ e₂) e₁ [x]
  | iflt2 (a b : At) (x : String) (e₁ e₂ : Expr) : DSub (.iflt a b x e₁ e₂) e₂ [x]
  | cas1 (acq rel : Bool) (w e v : At) (t : String) (ok fail : Expr) : DSub (.cas acq rel w e v t ok fail) ok [t]
  | cas2 (acq rel : Bool) (w e v : At) (t : String) (ok fail : Expr) : DSub (.cas acq rel w e v t ok fail) fail []
  | casp1 (acq rel : Bool) (w e0 e1 v0 v1 : At) (t : String) (ok fail : Expr) :
      DSub (.casp acq rel w e0 e1 v0 v1 t ok fail) ok [t]
  | casp2 (acq rel : Bool) (w e0 e1 v0 v1 : At) (t : String) (ok fail : Expr) :
      DSub (.casp acq rel w e0 e1 v0 v1 t ok fail) fail []

/-- a descent's new names, then the child's binders, are a sublist of the parent's binders. -/
theorem dsub_sl {t e' : Expr} {ns : List String} (h : DSub t e' ns) : List.Sublist (ns.reverse ++ e'.binders) t.binders := by
  cases h <;> simp only [Expr.binders, List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append]
  all_goals first
    | exact List.Sublist.refl _
    | exact List.Sublist.cons _ (List.Sublist.refl _)
    | exact List.sublist_append_left _ _
    | exact List.sublist_append_right _ _
    | exact List.Sublist.cons _ (List.sublist_append_left _ _)
    | exact List.Sublist.cons _ (List.sublist_append_right _ _)
    | exact List.Sublist.cons₂ _ (List.sublist_append_left _ _)
    | exact List.Sublist.cons₂ _ (List.sublist_append_right _ _)

macro "dsub_tac" : tactic => `(tactic| first
  | constructor | (split <;> constructor) | (simp only [withS]; constructor) | (simp only [withS]; split <;> constructor))

/-- every non-`let`, non-frame step is a descent. -/
theorem tstep_sub {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh}
    (hnl : ∀ x op e, th.term ≠ .let_ x op e) (hnr : ∀ a, th.term ≠ .ret a) (hnt : ∀ f is a ts, th.term ≠ .tail f is a ts) :
    ∀ r ∈ tstep g mem pairs th, ∃ new, r.2.2.env = new ++ th.env ∧ DSub th.term r.2.2.term (new.map (·.1)) := by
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
         first | exact ⟨[], rfl, by dsub_tac⟩ | exact ⟨[_], rfl, by dsub_tac⟩ | exact ⟨[_, _], rfl, by dsub_tac⟩)
      | skip
    all_goals
      simp only [List.mem_flatMap, List.mem_map, List.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hr
      first
        | (obtain ⟨⟨s1, j, q⟩, -, _, -, rfl⟩ := hr
           split <;> exact ⟨[_], rfl, by dsub_tac⟩)
        | (obtain ⟨_, -, rfl⟩ := hr
           repeat' split
           all_goals first | exact ⟨[], rfl, by dsub_tac⟩ | exact ⟨[_], rfl, by dsub_tac⟩)
        | (subst hr; exact ⟨[_, _], rfl, by dsub_tac⟩)

/-- the step of `split a x y e`: the left part's words, then the rest. -/
theorem tstep_split_words {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {a : At} {x y : String}
    {e : Expr} (hterm : th.term = .split a x y e) :
    ∀ r ∈ tstep g mem pairs th, ∃ u w ws us, evalAt th.env a = some (.prod u w, ws) ∧ accs u = some us ∧
      r.2.2.env = (y, w, ws.drop (nWords us)) :: (x, u, ws.take (nWords us)) :: th.env := by
  intro r hr
  simp only [tstep, hterm] at hr
  split at hr
  · rename_i u w ws hev
    split at hr
    · rename_i us hus
      simp only [List.mem_singleton] at hr; subst hr; exact ⟨u, w, ws, us, hev, hus, rfl⟩
    · simp at hr
  · simp at hr

/-- `split (var a0)` with `a0` at `pa`: the parts enter `vs` at `pa ++ [0]`, `pa ++ [1]`. -/
theorem loopCohE_split {d : Decl} {B j : Nat} {qc : Pos} {vs dec tup} {env : Env} {a0 x y : String} {u w : Ty}
    {ws : List Word} {us} {pa : Pos} (hus : accs u = some us) (hxy : x ≠ y) (hax : a0 ≠ x) (hay : a0 ≠ y)
    (hpa : argPosOf vs a0 = some pa) (ha : lookupE env a0 = some (.prod u w, ws))
    (h3 : LoopCohE d B j qc ((y, w, ws.drop (nWords us)) :: (x, u, ws.take (nWords us)) :: env) vs dec tup)
    (h4 : ∀ z ∈ cohNames vs dec tup, lookupE ((y, w, ws.drop (nWords us)) :: (x, u, ws.take (nWords us)) :: env) z ≠ none) :
    LoopCohE d B j qc ((y, w, ws.drop (nWords us)) :: (x, u, ws.take (nWords us)) :: env)
        ((x, pa ++ [0]) :: (y, pa ++ [1]) :: vs) dec tup ∧
      ∀ z ∈ cohNames ((x, pa ++ [0]) :: (y, pa ++ [1]) :: vs) dec tup,
        lookupE ((y, w, ws.drop (nWords us)) :: (x, u, ws.take (nWords us)) :: env) z ≠ none := by
  obtain ⟨rk, wk, hl, hb⟩ := h3.2.2 a0 pa hpa
  rw [lookupE_cons_ne (Ne.symm hay), lookupE_cons_ne (Ne.symm hax), ha] at hl
  simp only [Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
  have hn : (shp u).wc = some (nWords us) := by rw [shp_wc]; simp [wc, hus]
  have hlx : lookupE ((y, w, ws.drop (nWords us)) :: (x, u, ws.take (nWords us)) :: env) x = some (u, ws.take (nWords us)) := by
    rw [lookupE_cons_ne (Ne.symm hxy), lookupE_cons_self]
  have hly := lookupE_cons_self y w (ws.drop (nWords us)) ((x, u, ws.take (nWords us)) :: env)
  refine ⟨loopCohE_vs (loopCohE_vs h3 ⟨_, _, hly, fun q' w' n hq ht hw hn' => hb (1 :: q') w' n (by rw [← hq]; simp) ht
      (by simp only [shp, wordsAt, hn, Option.bind_some]; exact hw) hn'⟩)
    ⟨_, _, hlx, fun q' w' n hq ht hw hn' => hb (0 :: q') w' n (by rw [← hq]; simp) ht
      (by simp only [shp, wordsAt, hn, Option.bind_some]; exact hw) hn'⟩, fun z hz => ?_⟩
  rcases mem_cohNames_vs hz with rfl | hz
  · rw [hlx]; simp
  rcases mem_cohNames_vs hz with rfl | hz
  · rw [hly]; simp
  exact h4 z hz

/-- the walk state descends through every non-`let` descent. -/
theorem sbw_dsub {d : Decl} {B : Nat} {q : Pos} {j : Nat} {vs dec nam tup guard} {t e' : Expr} {env new : Env}
    (hds : DSub t e' (new.map (·.1)))
    (hsp : ∀ a0 x y e, t = .split (.var a0) x y e → ∃ u w ws us, lookupE env a0 = some (.prod u w, ws) ∧
      accs u = some us ∧ new = [(y, w, ws.drop (nWords us)), (x, u, ws.take (nWords us))])
    (hif : ∀ k e₁, t = .ifeq (.var k) (.lit 0) e₁ e' → e' = e₁ ∨
      ∃ rk wk, lookupE env k = some (rk, wk) ∧ ∃ n, NumW wk n ∧ n ≠ 0)
    (h2 : selfBoundW d vs dec nam tup guard t = .noTail ∨ selfBoundW d vs dec nam tup guard t = .bounded q j)
    (h5 : t.binders.Nodup) (h6 : ∀ z ∈ t.binders, lookupE env z = none)
    (h4 : ∀ z ∈ cohNames vs dec tup, lookupE (new ++ env) z ≠ none) (h3 : LoopCohE d B j q (new ++ env) vs dec tup)
    (hg : GuardE guard (new ++ env)) :
    ∃ vs' dec' nam' tup' guard', (selfBoundW d vs' dec' nam' tup' guard' e' = .noTail ∨
        selfBoundW d vs' dec' nam' tup' guard' e' = .bounded q j) ∧ LoopCohE d B j q (new ++ env) vs' dec' tup' ∧
        (∀ z ∈ cohNames vs' dec' tup', lookupE (new ++ env) z ≠ none) ∧ GuardE guard' (new ++ env) := by
  generalize hns : new.map (·.1) = ns at hds
  cases hds with
  | split a x y e =>
    rcases a with a0 | n | _
    · obtain ⟨u, w, ws, us, ha, hus, rfl⟩ := hsp a0 x y _ rfl
      cases hpa : argPosOf vs a0 with
      | none => exact ⟨vs, dec, nam, tup, guard, by simpa only [selfBoundW, hpa] using h2, h3, h4, hg⟩
      | some pa =>
        have hxy : x ≠ y := fun hh => by simp [Expr.binders, hh] at h5
        have hax := binder_ne (x := x) h6 (by simp [Expr.binders]) ha
        have hay := binder_ne (x := y) h6 (by simp [Expr.binders]) ha
        obtain ⟨g3, g4⟩ := loopCohE_split hus hxy (Ne.symm hax) (Ne.symm hay) hpa ha h3 h4
        exact ⟨_, dec, nam, tup, guard, by simpa only [selfBoundW, hpa] using h2, g3, g4, hg⟩
    all_goals exact ⟨vs, dec, nam, tup, guard, by simpa only [selfBoundW] using h2, h3, h4, hg⟩
  | ifeq1 a b e₁ e₂ | ifeq2 a b e₁ e₂ =>
    rcases a with k | n | _ <;> rcases b with k2 | (_ | n2) | _
    all_goals first
      | exact ⟨vs, dec, nam, tup, guard, (merge_ok (by simpa only [selfBoundW] using h2)).1, h3, h4, hg⟩
      | exact ⟨vs, dec, nam, tup, guard, (merge_ok (by simpa only [selfBoundW] using h2)).2, h3, h4, hg⟩
      | skip
    all_goals
      simp only [selfBoundW] at h2
      split at h2
      · first
          | exact ⟨vs, dec, nam, tup, guard, Or.inl ‹_›, h3, h4, hg⟩
          | (obtain rfl := List.map_eq_nil_iff.1 hns
             rcases hif _ _ rfl with he | ⟨rk, wk, hl, hn⟩
             · subst he; exact ⟨vs, dec, nam, tup, guard, Or.inl ‹_›, h3, h4, hg⟩
             · exact ⟨vs, dec, nam, tup, _, h2, h3, h4, guardE_add hl hn hg⟩)
      · rcases h2 with h2 | h2 <;> cases h2
  | _ =>
    first
      | exact ⟨vs, dec, nam, tup, guard, by simpa only [selfBoundW] using h2, h3, h4, hg⟩
      | exact ⟨vs, dec, nam, tup, guard, (merge_ok (by simpa only [selfBoundW] using h2)).1, h3, h4, hg⟩
      | exact ⟨vs, dec, nam, tup, guard, (merge_ok (by simpa only [selfBoundW] using h2)).2, h3, h4, hg⟩

/-- the step of `ifeq k 0 e₁ e₂`: it continues at `e₁`, or `k` holds one nonzero number. -/
theorem tstep_ifeq0 {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {k : String} {e₁ e₂ : Expr}
    (ht : th.term = .ifeq (.var k) (.lit 0) e₁ e₂) : ∀ r ∈ tstep g mem pairs th,
      r.2.2.term = e₁ ∨ ∃ rk wk, lookupE th.env k = some (rk, wk) ∧ ∃ n, NumW wk n ∧ n ≠ 0 := by
  intro r hr
  simp only [tstep, ht, evalAt] at hr
  cases hk : lookupE th.env k with
  | none => simp [hk] at hr
  | some v =>
    obtain ⟨rk, wk⟩ := v
    match wk, hk with
    | [w], hk =>
      cases hw : w.val with
      | num n =>
        simp only [hk, hw, cst, Promises.TVal.mk0, List.mem_singleton] at hr
        subst hr
        cases hn : (n == 0) with
        | true => left; simp [hn]
        | false => right; exact ⟨rk, [w], rfl, n, by simp [NumW, hw], by simpa using hn⟩
      | _ => simp [hk, hw, cst, Promises.TVal.mk0] at hr
    | [], hk => simp [hk] at hr
    | _ :: _ :: _, hk => simp [hk] at hr

/-- every non-`let`, non-frame step keeps `LoopQB`. -/
theorem loopQB_child {d : Decl} {B : Nat} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh}
    (hnl : ∀ x op e, th.term ≠ .let_ x op e) (hnr : ∀ a, th.term ≠ .ret a) (hnt : ∀ f is a ts, th.term ≠ .tail f is a ts)
    (hq : LoopQB d B th.term th.env) : ∀ r ∈ tstep g mem pairs th, LoopQB d B r.2.2.term r.2.2.env := by
  intro r hr
  have hif : ∀ k e₁, th.term = .ifeq (.var k) (.lit 0) e₁ r.2.2.term → r.2.2.term = e₁ ∨
      ∃ rk wk, lookupE th.env k = some (rk, wk) ∧ ∃ n, NumW wk n ∧ n ≠ 0 := fun k e₁ ht => tstep_ifeq0 ht r hr
  obtain ⟨new, henv, hds⟩ := tstep_sub hnl hnr hnt r hr
  have hsp : ∀ a0 x y e, th.term = .split (.var a0) x y e → ∃ u w ws us, lookupE th.env a0 = some (.prod u w, ws) ∧
      accs u = some us ∧ new = [(y, w, ws.drop (nWords us)), (x, u, ws.take (nWords us))] := by
    intro a0 x y e ht
    obtain ⟨u, w, ws, us, hev, hus, he⟩ := tstep_split_words ht r hr
    exact ⟨u, w, ws, us, hev, hus, List.append_cancel_right (henv.symm.trans he)⟩
  rw [henv]
  exact loopQB_desc hq (dsub_sl hds) fun q j vs dec nam tup guard h2 h5 h6 _ h4 h3 hg =>
    sbw_dsub hds hsp hif h2 h5 h6 h4 h3 hg

/-- every non-`let`, non-frame step keeps `LoopQE`. -/
theorem loopQE_child {p : Prog} {fn : String} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh}
    (hnl : ∀ x op e, th.term ≠ .let_ x op e) (hnr : ∀ a, th.term ≠ .ret a) (hnt : ∀ f is a ts, th.term ≠ .tail f is a ts)
    (hq : LoopQE p fn th.term th.env) : ∀ r ∈ tstep g mem pairs th, LoopQE p fn r.2.2.term r.2.2.env :=
  fun r hr d hd fu st ro B hk => loopQB_child hnl hnr hnt (hq d hd fu st ro B hk) r hr

/-- an entered block starts a call-site state of its own name. -/
theorem callD_enter {p : Prog} (hp : ∀ d ∈ p, loopCallsOK p d = true) {g : G} {th th' : TTh} {f : String}
    {ts : List Ty} {a : At} (hg : g.p = p) (hen : enter g th f ts a = some th') :
    ∃ bs lits nam, CallD p f bs lits nam th'.term th'.env := by
  obtain ⟨d, -, -, hd, hn, -, ht, -⟩ := enter_body hen
  rw [ht, ← hn]
  exact ⟨_, _, _, callD_decl (hp d (List.mem_of_find?_eq_some (hg ▸ hd))) _⟩

/-- names are unique, so finding `d`'s name finds `d`. -/
theorem find_name_eq {d d' : Decl} : ∀ {p : Prog}, (p.map (·.name)).Nodup → d ∈ p →
    p.find? (·.name == d.name) = some d' → d' = d
  | [], _, hd, _ => by simp at hd
  | c :: p, hn, hd, hf => by
    simp only [List.map_cons, List.nodup_cons] at hn
    cases hc : (c.name == d.name) with
    | true =>
      simp only [List.find?_cons, hc, Option.some.injEq] at hf; subst hf
      rcases List.mem_cons.1 hd with rfl | hd
      · rfl
      · exact absurd (beq_iff_eq.1 hc ▸ List.mem_map_of_mem hd) hn.1
    | false =>
      simp only [List.find?_cons, hc] at hf
      rcases List.mem_cons.1 hd with rfl | hd
      · simp at hc
      · exact find_name_eq hn.2 hd hf

/-- **(iv)(d) at a step**: a typed `callc` whose code word is `i` enters a declaration that is not `loop B`
(`callc_not_loop` with the runtime type of the code value free). -/
theorem callc_nl {p : Prog} (hT : ProgT p) (hR : S4Core.LoopShapeOK p) {E : TEnv} {th : TTh} {Tot : Res} {x : String}
    {fa a : At} {e : Expr} {tf : Ty} {w : Word} {ca : WeakMem.Address} {t : Nat} {d : Decl} (hre : ThInvRE p E th Tot)
    (ht : th.term = .let_ x (.callc fa a) e) (hev : evalAt th.env fa = some (tf, [w])) (hw : w.val = .loc ca t)
    (hd : p[ca.label]? = some d) : ∀ fu s ro B, d.kind ≠ .restricted fu s ro (some B) := by
  obtain ⟨ρ, η, cx, Rf, Rs, -, hE, hTK, -, hi, -⟩ := hre
  have hTy := hTK.1
  rw [ht] at hTy
  cases hTy with
  | let_ hop he =>
    cases hop with
    | @callc c₁ _ _ _ _ tf' σ τ t htf hc hu _ hsub hb =>
      cases fa with
      | lit n => simp [Cx.peek, pure, Except.pure] at htf; subst htf; simp [codeOf] at hc
      | unit => simp [Cx.peek, pure, Except.pure] at htf; subst htf; simp [codeOf] at hc
      | var y =>
        obtain ⟨rt, ws, hl, hvr, -⟩ := hi.1.2.1 y _ (peek_var htf)
        simp only [evalAt] at hev
        rw [hev] at hl; cases hl
        cases tf' with
        | code σ' τ' k =>
          obtain ⟨i', d', hws, hd', -, -, hidx, -⟩ := hvr
          simp only [List.map_cons, List.map_nil, hw, List.cons.injEq, and_true, WeakMem.Val.loc.injEq] at hws
          obtain ⟨rfl, rfl⟩ := hws
          have hd0 : p[i']? = some d := hd
          rw [hE.1, hd0] at hd'; cases hd'
          exact S4Core.not_loop_of_idx_nil hT hR (List.mem_of_getElem? hd0) hidx
        | _ => simp [codeOf] at hc

/-- a `callc` entry: the entered block is not `loop B`, so `LoopQE` holds vacuously. -/
theorem loopQE_callc_entry {p : Prog} (hT : ProgT p) (hR : S4Core.LoopShapeOK p) {g : G} {E : TEnv} {th : TTh} {Tot : Res}
    {x : String} {fa a : At} {e : Expr} {tf : Ty} {w : Word} {ca : WeakMem.Address} {t : Nat} {d : Decl} (hg : g.p = p)
    (hre : ThInvRE p E th Tot) (ht : th.term = .let_ x (.callc fa a) e) (hev : evalAt th.env fa = some (tf, [w]))
    (hw : w.val = .loc ca t) (hd : g.p[ca.label]? = some d) (e' : Expr) (env' : Env) : LoopQE p d.name e' env' := by
  rw [hg] at hd
  intro d' hd' fu st ro B hk
  obtain rfl := find_name_eq hR.1 (List.mem_of_getElem? hd) hd'
  exact absurd hk (callc_nl hT hR hre ht hev hw hd fu st ro B)

/-- **entry into a callee from a call site**, for a side state `A`: a call (or a non-self tail inside a block) from a
state satisfying `A` enters a body satisfying `LoopQE`. -/
def EntryOK (p : Prog) (A : Nat → String → Expr → Env → Prop) : Prop :=
  ∀ {g : G} {th th' : TTh} {s : List Frame} {f : String} {a : At} {ts : List Ty} {E Tot} {n : Nat} {fn : String},
    g.p = p → ThInvRE p E th Tot → A n fn th.term th.env →
    ((∃ x is e, th.term = .let_ x (.call f is a ts) e) ∨ (f ≠ fn ∧ 1 ≤ n ∧ ∃ is, th.term = .tail f is a ts)) →
    enter g { th with stack := s } f ts a = some th' → LoopQE p f th'.term th'.env
def LoopQD (p : Prog) (n : Nat) (fn : String) (e : Expr) (env : Env) : Prop :=
  CallQ p n fn e env ∧ (1 ≤ n → LoopQE p fn e env ∧ ∃ bs lits nam, CallD p fn bs lits nam e env)

/-- **`LoopQD` is preserved** by every step, given the two holes. -/
theorem loopQD_step {p : Prog} (hT : ProgT p) (hR : S4Core.LoopShapeOK p) (hp : ∀ d ∈ p, loopCallsOK p d = true) {A : Nat → String → Expr → Env → Prop}
    (hA : QStep p A) (hent : EntryOK p A) : QStep p (fun n fn e env => LoopQD p n fn e env ∧ A n fn e env) :=
  { let_ := fun hre ht hc hcc hq r hr => ⟨⟨(callQ_step hp).let_ hre ht hc hcc hq.1.1 r hr, fun hn => by
      obtain ⟨hl, _, _, _, h⟩ := hq.1.2 hn
      obtain ⟨_, _, h'⟩ := tstep_callD_let ht hc hcc h r hr
      exact ⟨loopQE_let_step hre ht hc hcc hl r hr, _, _, _, h'⟩⟩, hA.let_ hre ht hc hcc hq.2 r hr⟩
    frame := fun hop hq t ws => ⟨⟨(callQ_step hp).frame hop hq.1.1 t ws, fun hn => by
      obtain ⟨hl, _, _, _, h⟩ := hq.1.2 hn
      rcases hop with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩
      · exact ⟨loopQE_call hl t ws, _, _, _, callD_let_gen h (fun v he => by cases he) (fun a he => by cases he) t ws⟩
      · exact ⟨loopQE_callc hl t ws, _, _, _, callD_let_gen h (fun v he => by cases he) (fun a he => by cases he) t ws⟩⟩,
      hA.frame hop hq.2 t ws⟩
    enterT := fun {g th f is a ts th' E Tot n fn} hg hre ht hq hen =>
      ⟨⟨(callQ_step hp).enterT hg hre ht hq.1.1 hen, fun hn => by
        obtain ⟨hl, -⟩ := hq.1.2 hn
        refine ⟨?_, callD_enter hp hg hen⟩
        cases hb : (f == fn) with
        | true =>
          obtain rfl := beq_iff_eq.1 hb
          exact loopQE_self hT hR hg hre ht hl hen
        | false =>
          exact hent (s := th.stack) hg hre hq.2 (Or.inr ⟨fun he => by simp [he] at hb, hn, is, ht⟩) hen⟩,
        hA.enterT hg hre ht hq.2 hen⟩
    enterC := fun {g th s f ts a th' E Tot x op e n fn} hg hre ht hop hq hen =>
      ⟨⟨(callQ_step hp).enterC hg hre ht hop hq.1.1 hen, fun _ => by
        refine ⟨?_, callD_enter hp hg hen⟩
        rcases hop with ⟨is, rfl⟩ | ⟨fa, tf, w, ca, t, d, rfl, hev, hw, hd, rfl, rfl⟩
        · exact hent hg hre hq.2 (Or.inl ⟨x, is, e, ht⟩) hen
        · exact loopQE_callc_entry hT hR hg hre ht hev hw hd _ _⟩,
        hA.enterC hg hre ht hop hq.2 hen⟩
    child := fun hnl hnr hnt hq r hr => ⟨⟨(callQ_step hp).child hnl hnr hnt hq.1.1 r hr, fun hn => by
      obtain ⟨hl, _, _, _, h⟩ := hq.1.2 hn
      obtain ⟨new, he, hc, -⟩ := tstep_child (p := p) hnl hnr hnt r hr
      exact ⟨loopQE_child hnl hnr hnt hl r hr, _, _, _, he ▸ callD_child h hc⟩⟩, hA.child hnl hnr hnt hq.2 r hr⟩ }
end TermSound

#print axioms TermSound.loopQE_self
#print axioms TermSound.loopQE_let_step
#print axioms TermSound.loopQE_child
#print axioms TermSound.loopQD_step
#print axioms TermSound.tailLen1
#print axioms TermSound.pair_len
