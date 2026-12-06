import WeakCore.S4Loop
/-! The argument pass: the state `ArgD` of the two-pass rule's `loopArgBad` (records `lits`, `prs` live in the
runtime env), its preservation (`argQ_step`), the entry clause it gives (`entryOK_arg`), the assembly `loopQA_step`
under `RestrictedProg`, and the start case under `StartCallsOK`. -/

namespace TermSound
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv

/-- an atom's value: a once-bound name's lookup, or a literal's / unit's own value. -/
def AtLive (bs : List String) (env : Env) : At → Ty → List Word → Prop
  | .var y, r, w => bs.count y = 1 → lookupE env y = some (r, w)
  | a, r, w => evalAt env a = some (r, w)

/-- every once-bound recorded pair holds its components' words side by side. -/
def LivePN (bs : List String) (env : Env) (prs : Prs) : Prop :=
  ∀ x a b, (prs.find? (·.1 == x)).map (·.2) = some (a, b) → bs.count x = 1 →
    ∃ ra wa rb wb, lookupE env x = some (.prod ra rb, wa ++ wb) ∧ (shp ra).wc = some wa.length ∧
      AtLive bs env a ra wa ∧ AtLive bs env b rb wb

/-- env names, checker names, and the rest's binders are together counted at most `bs` times. -/
def EnvN (bs : List String) (e : Expr) (env : Env) : Prop :=
  ∀ z, (env.map (·.1)).count z + (checkerIdxNames ++ e.binders ++ e.idxBinders).count z ≤ bs.count z

/-- the argument pass's state at code `e` over `env`. -/
def ArgD (p : Prog) (self : String) (bs : List String) (lits : List (String × Nat)) (prs : Prs) (e : Expr)
    (env : Env) : Prop :=
  loopArgBad p self bs lits prs e = none ∧ EnvN bs e env ∧ LiveL bs e env lits ∧ LivePN bs env prs

/-- the argument part of `Q`: some argument-pass state, whose `self` is the running function inside a block. -/
def ArgQ (p : Prog) (n : Nat) (fn : String) (e : Expr) (env : Env) : Prop :=
  ∃ self bs lits prs, ArgD p self bs lits prs e env ∧ (1 ≤ n → self = fn)

theorem mem_of_lookupE {env : Env} {y : String} {v : Ty × List Word} (h : lookupE env y = some v) :
    y ∈ env.map (·.1) := by
  simp only [lookupE, Option.map_eq_some_iff] at h
  obtain ⟨⟨z, v'⟩, hf, -⟩ := h
  have := List.find?_some hf
  simp only [beq_iff_eq] at this; subst this
  exact List.mem_map_of_mem (List.mem_of_find?_eq_some hf)

/-- a once-bound name in `env` is not shadowed by names added on top within the count. -/
theorem lookupE_ext {bs : List String} {env new : Env} {y : String} {v : Ty × List Word}
    (hN : ∀ z, ((new ++ env).map (·.1)).count z ≤ bs.count z) (h1 : bs.count y = 1) (hl : lookupE env y = some v) :
    lookupE (new ++ env) y = some v := by
  have hm := List.count_pos_iff.2 (mem_of_lookupE hl)
  have := hN y
  simp only [List.map_append, List.count_append] at this
  rw [lookupE_app_ne (List.count_eq_zero.1 (by omega))]; exact hl

theorem atLive_ext {bs : List String} {env new : Env} {a : At} {r : Ty} {w : List Word}
    (hN : ∀ z, ((new ++ env).map (·.1)).count z ≤ bs.count z) (h : AtLive bs env a r w) : AtLive bs (new ++ env) a r w := by
  cases a with
  | var y => exact fun h1 => lookupE_ext hN h1 (h h1)
  | lit _ => exact h
  | unit => exact h

theorem livePN_ext {bs : List String} {env new : Env} {prs : Prs}
    (hN : ∀ z, ((new ++ env).map (·.1)).count z ≤ bs.count z) (h : LivePN bs env prs) : LivePN bs (new ++ env) prs := by
  intro x a b hf h1
  obtain ⟨ra, wa, rb, wb, hl, hwc, ha, hb⟩ := h x a b hf h1
  exact ⟨ra, wa, rb, wb, lookupE_ext hN h1 hl, hwc, atLive_ext hN ha, atLive_ext hN hb⟩

theorem envN_names {bs : List String} {e : Expr} {env : Env} (h : EnvN bs e env) :
    ∀ z, (env.map (·.1)).count z ≤ bs.count z := fun z => by have := h z; omega

theorem envN_cons {bs : List String} {x : String} {op : Op} {e : Expr} {env : Env} {t : Ty} {ws : List Word}
    (h : EnvN bs (.let_ x op e) env) : EnvN bs e ((x, t, ws) :: env) := by
  intro z
  have h1 := h z; have h2 := count_let x op e z
  simp only [List.map_cons, List.count_cons, List.count_nil, List.count_append] at h1 h2 ⊢
  omega

theorem livePN_cons {bs : List String} {e : Expr} {env : Env} {x : String} {t : Ty} {ws : List Word} {prs : Prs}
    (hN : EnvN bs e ((x, t, ws) :: env)) (h : LivePN bs env prs) : LivePN bs ((x, t, ws) :: env) prs :=
  livePN_ext (new := [(x, t, ws)]) (envN_names hN) h

theorem atLive_of_eval {bs : List String} {env : Env} {a : At} {r : Ty} {w : List Word}
    (h : evalAt env a = some (r, w)) : AtLive bs env a r w := by
  cases a <;> first | exact fun _ => h | exact h

theorem atLive_cons {bs : List String} {env : Env} {x : String} {t : Ty} {ws : List Word} {a : At} {r : Ty}
    {w : List Word} (hne : a ≠ .var x) (h : AtLive bs env a r w) : AtLive bs ((x, t, ws) :: env) a r w := by
  cases a with
  | var y => exact fun h1 => by rw [lookupE_cons_ne (fun e => hne (by rw [e]))]; exact h h1
  | lit _ => exact h
  | unit => exact h

theorem numW_inj {ws : List Word} {n m : Nat} (h1 : NumW ws n) (h2 : NumW ws m) : n = m := by
  simp only [NumW] at h1 h2; rw [h1] at h2; simpa using h2

/-- **the counter bound at any depth** from live records. -/
theorem argLeN_count {bs : List String} {lits : List (String × Nat)} {prs : Prs} {B : Nat} {e : Expr} {env : Env}
    (hL : LiveL bs e env lits) (hP : LivePN bs env prs) :
    ∀ (q : Pos) (a : At) (t : Ty) (ws : List Word), argLeN bs lits prs B q a = true → AtLive bs env a t ws →
      ∀ w n, wordsAt (shp t) ws q = some w → NumW w n → n ≤ B
  | [], .lit v, t, ws, h, hl, w, n, hw, hn => by
    simp only [AtLive, evalAt, Option.some.injEq, Prod.mk.injEq] at hl; obtain ⟨rfl, rfl⟩ := hl
    rw [wordsAt_nil] at hw; cases hw
    have : n = v := by simpa [NumW, cst, Promises.TVal.mk0] using hn.symm
    simp only [argLeN, decide_eq_true_eq] at h; omega
  | [], .var c, t, ws, h, hl, w, n, hw, hn => by
    rw [wordsAt_nil] at hw; cases hw
    simp only [argLeN, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨h1, hm⟩ := h
    cases hf : lits.find? (·.1 == c) with
    | none => simp [hf] at hm
    | some cv =>
      obtain ⟨c', v⟩ := cv
      simp only [hf, decide_eq_true_eq] at hm
      obtain ⟨-, -, -, r', w', hl', hw'⟩ := hL c v (by simp [hf]) h1
      rw [hl h1] at hl'; cases hl'
      rw [numW_inj hn hw']; exact hm
  | i :: q, .var x, t, ws, h, hl, w, n, hw, hn => by
    simp only [argLeN, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨hx, hm⟩ := h
    cases hf : prs.find? (·.1 == x) with
    | none => simp [hf] at hm
    | some r =>
      obtain ⟨x', a, b⟩ := r
      obtain ⟨ra, wa, rb, wb, hlx, hwc, ha, hb⟩ := hP x a b (by simp [hf]) hx
      rw [hl hx] at hlx; cases hlx
      rcases i with _ | _ | i <;> simp only [hf] at hm
      · simp only [shp, wordsAt, hwc, Option.bind_some, List.take_left'] at hw
        exact argLeN_count hL hP q a ra wa hm ha w n hw hn
      · simp only [Nat.zero_add, shp, wordsAt, hwc, Option.bind_some, List.drop_left'] at hw
        exact argLeN_count hL hP q b rb wb hm hb w n hw hn
      · simp at hm
  | [], .unit, _, _, h, _, _, _, _, _ | _ :: _, .lit _, _, _, h, _, _, _, _, _
  | _ :: _, .unit, _, _, h, _, _, _, _, _ => by simp [argLeN] at h

/-- `pair_len` for any atom. -/
theorem pairAt_len {p : Prog} {E Tot} {th : TTh} {x : String} {a b : At} {e : Expr} {ra : Ty} {wa : List Word}
    (hre : ThInvRE p E th Tot) (ht : th.term = .let_ x (.pair a b) e)
    (ha : evalAt th.env a = some (ra, wa)) : (shp ra).wc = some wa.length := by
  obtain ⟨ρ, η, cx, Rf, Rs, -, hE, hTK, -, hi, -⟩ := hre
  have hTy := hTK.1
  rw [ht] at hTy
  cases hTy with
  | let_ hop he =>
    cases hop with
    | pair hua hub hbind =>
      obtain ⟨rt0, ws0, -, -, hea, -, hl0, -⟩ := useR hua hi hE.2.2.1
      rw [ha] at hea; cases hea
      obtain ⟨n, hn⟩ := Option.ne_none_iff_exists'.1 hl0.2.2.1
      obtain ⟨us, hus, rfl⟩ := wc_some hn
      rw [shp_wc, hn, hl0.1 us hus]

/-- the step of a pair `let` binds the two atoms' words side by side. -/
theorem tstep_pairAt {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {x : String} {a b : At}
    {e : Expr} (hterm : th.term = .let_ x (.pair a b) e) :
    ∀ r ∈ tstep g mem pairs th, ∃ ra wa rb wb, evalAt th.env a = some (ra, wa) ∧ evalAt th.env b = some (rb, wb) ∧
      r.2.2.env = (x, .prod ra rb, wa ++ wb) :: th.env ∧ r.2.2.term = e := by
  intro r hr
  simp only [tstep, hterm, evalOp, ol, List.mem_map] at hr
  obtain ⟨⟨s', t, ws⟩, hm, rfl⟩ := hr
  cases ha : evalAt th.env a with
  | none => simp [ha] at hm
  | some va =>
    cases hb : evalAt th.env b with
    | none => simp [ha, hb] at hm
    | some vb =>
      obtain ⟨ra, wa⟩ := va; obtain ⟨rb, wb⟩ := vb
      simp [ha, hb] at hm
      obtain ⟨-, rfl, rfl⟩ := hm
      exact ⟨ra, wa, rb, wb, rfl, rfl, rfl, rfl⟩

/-- a passed call's counter test and its rest. -/
theorem argBad_call {p : Prog} {self : String} {bs : List String} {lits : List (String × Nat)} {prs : Prs}
    {x f : String} {is : List String} {a : At} {ts : List Ty} {e : Expr}
    (h : loopArgBad p self bs lits prs (.let_ x (.call f is a ts) e) = none) :
    argBad p bs lits prs f a = none ∧ loopArgBad p self bs lits prs e = none := by
  simp only [loopArgBad] at h
  cases hb : argBad p bs lits prs f a with
  | none => simp only [hb] at h; exact ⟨rfl, h⟩
  | some r => simp [hb] at h

theorem argD_child {p : Prog} {self : String} {bs : List String} {lits : List (String × Nat)} {prs : Prs}
    {e e' : Expr} {env new : Env} (h : ArgD p self bs lits prs e env) (hc : Child p e e' (new.map (·.1)))
    (hcA : ChildA p e e') : ArgD p self bs lits prs e' (new ++ env) := by
  have hN : EnvN bs e' (new ++ env) := by
    intro z
    have := hc.1 z; have := h.2.1 z
    simp only [List.map_append, List.count_append] at *; omega
  exact ⟨hcA _ _ _ _ h.1, hN, liveL_tr hc.1 h.2.2.1, livePN_ext (envN_names hN) h.2.2.2⟩

theorem argD_frame {p : Prog} {self : String} {bs : List String} {lits : List (String × Nat)} {prs : Prs}
    {x : String} {op : Op} {e : Expr} {env : Env}
    (hop : (∃ f is a ts, op = .call f is a ts) ∨ ∃ f a, op = .callc f a)
    (h : ArgD p self bs lits prs (.let_ x op e) env) (t : Ty) (ws : List Word) :
    ArgD p self bs lits prs e ((x, t, ws) :: env) := by
  obtain ⟨hb, hN, hL, hP⟩ := h
  refine ⟨?_, envN_cons hN, liveL_let hL, livePN_cons (envN_cons hN) hP⟩
  rcases hop with ⟨f, is, a, ts, rfl⟩ | ⟨f, a, rfl⟩
  · exact (argBad_call hb).2
  · simpa only [loopArgBad] using hb

/-- a declaration body starts an argument-pass state. -/
theorem argD_decl {p : Prog} {d : Decl} (h : loopArgBad p d.name d.allNames [] [] d.body = none) (r : Ty)
    (ws : List Word) : ArgD p d.name d.allNames [] [] d.body [(d.arg, r, ws)] := by
  refine ⟨h, ?_, fun c v hv => by simp at hv, fun x a b hf => by simp at hf⟩
  intro z
  simp only [Decl.allNames, List.map_cons, List.map_nil, List.cons_append, List.append_assoc, List.count_cons,
    List.count_nil, List.count_append]
  omega

theorem argQ_enter {p : Prog} (hA : ∀ d ∈ p, loopArgBad p d.name d.allNames [] [] d.body = none) {g : G}
    {th th' : TTh} {f : String} {ts : List Ty} {a : At} {n : Nat} (hg : g.p = p) (hen : enter g th f ts a = some th') :
    ArgQ p n f th'.term th'.env := by
  obtain ⟨d, t, ws, hd, hn, -, ht, he⟩ := enter_body hen
  rw [ht, he]
  exact ⟨d.name, d.allNames, [], [], argD_decl (hA d (List.mem_of_find?_eq_some (hg ▸ hd))) _ _, fun _ => hn⟩

/-- a `let` the argument pass does not record descends with the same records. -/
theorem argBad_let_gen {p : Prog} {self : String} {bs : List String} {lits : List (String × Nat)} {prs : Prs}
    {x : String} {op : Op} {e : Expr} (hl : ∀ v, op ≠ .atom (.lit v)) (hpr : ∀ a b, op ≠ .pair a b)
    (hc : ∀ f is a ts, op ≠ .call f is a ts) :
    loopArgBad p self bs lits prs (.let_ x op e) = loopArgBad p self bs lits prs e := by
  cases op
  case atom a => cases a <;> first | exact absurd rfl (hl _) | simp only [loopArgBad]
  case pair => exact absurd rfl (hpr _ _)
  case call => exact absurd rfl (hc _ _ _ _)
  all_goals simp only [loopArgBad]

/-- **the argument pass along a non-call `let`**. -/
theorem tstep_argD_let {p : Prog} {E Tot} {self : String} {bs : List String} {lits : List (String × Nat)}
    {prs : Prs} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {x : String} {op : Op}
    {e : Expr} (hre : ThInvRE p E th Tot) (hterm : th.term = .let_ x op e) (hc : ∀ f is a ts, op ≠ .call f is a ts)
    (hcc : ∀ f a, op ≠ .callc f a) (h : ArgD p self bs lits prs th.term th.env) :
    ∀ r ∈ tstep g mem pairs th, ∃ lits' prs', ArgD p self bs lits' prs' r.2.2.term r.2.2.env := by
  intro r hr
  rw [hterm] at h
  obtain ⟨hb, hN, hL, hP⟩ := h
  have hc' : ∀ z, (checkerIdxNames ++ (Expr.let_ x op e).binders ++ (Expr.let_ x op e).idxBinders).count z ≤
      bs.count z := fun z => by have := hN z; omega
  have gen : loopArgBad p self bs lits prs e = none →
      ∃ lits' prs', ArgD p self bs lits' prs' r.2.2.term r.2.2.env := fun hb' => by
    obtain ⟨he, t, ws, hv⟩ := tstep_let_env hterm hc hcc r hr
    rw [he, hv]
    exact ⟨lits, prs, hb', envN_cons hN, liveL_let hL, livePN_cons (envN_cons hN) hP⟩
  have hgen : (∀ v, op ≠ .atom (.lit v)) → (∀ a b, op ≠ .pair a b) →
      ∃ lits' prs', ArgD p self bs lits' prs' r.2.2.term r.2.2.env := fun hl hpr =>
    gen (by rw [← argBad_let_gen hl hpr hc]; exact hb)
  cases op
  case atom a =>
    cases a
    case lit v =>
      obtain ⟨t, ws, hv, he, ht⟩ := tstep_rec_words (Or.inl rfl) hterm r hr
      simp only [evalAt, Option.some.injEq, Prod.mk.injEq] at hv; obtain ⟨rfl, rfl⟩ := hv
      rw [he, ht]
      exact ⟨(x, v) :: lits, prs, by simpa only [loopArgBad] using hb, envN_cons hN,
        liveL_rec hc' (by simp [NumW, cst, Promises.TVal.mk0]) (liveL_down hL) (liveL_ne hL),
        livePN_cons (envN_cons hN) hP⟩
    all_goals exact hgen (fun v he => by cases he) (fun a b he => by cases he)
  case pair a b =>
    simp only [loopArgBad] at hb
    cases hab : (a == .var x || b == .var x) with
    | true => rw [hab] at hb; exact gen (by simpa using hb)
    | false =>
      rw [hab] at hb
      have hab' : a ≠ .var x ∧ b ≠ .var x := by simpa using hab
      obtain ⟨ra, wa, rb, wb, ha, hb2, he, ht⟩ := tstep_pairAt hterm r hr
      rw [he, ht]
      refine ⟨lits, (x, a, b) :: prs, by simpa using hb, envN_cons hN, liveL_let hL, ?_⟩
      intro z c d hf h1
      cases hzx : (x == z) with
      | true =>
        obtain rfl := beq_iff_eq.1 hzx
        simp only [List.find?_cons, hzx, Option.map_some, Option.some.injEq, Prod.mk.injEq] at hf
        obtain ⟨rfl, rfl⟩ := hf
        exact ⟨ra, wa, rb, wb, by simp [lookupE, List.find?], pairAt_len hre hterm ha,
          atLive_cons hab'.1 (atLive_of_eval ha), atLive_cons hab'.2 (atLive_of_eval hb2)⟩
      | false =>
        simp only [List.find?_cons, hzx] at hf
        exact livePN_cons (envN_cons hN) hP z c d hf h1
  case call => exact absurd rfl (hc _ _ _ _)
  all_goals exact hgen (fun v he => by cases he) (fun a b he => by cases he)

/-- **the argument pass is a `QStep` invariant** under the argument pass of every declaration. -/
theorem argQ_step {p : Prog} (hA : ∀ d ∈ p, loopArgBad p d.name d.allNames [] [] d.body = none) :
    QStep p (ArgQ p) where
  let_ := fun hre ht hc hcc hq r hr => by
    obtain ⟨_, _, _, _, h, hs⟩ := hq
    obtain ⟨_, _, h'⟩ := tstep_argD_let hre ht hc hcc h r hr
    exact ⟨_, _, _, _, h', hs⟩
  frame := fun hop hq t ws => by
    obtain ⟨_, _, _, _, h, hs⟩ := hq
    exact ⟨_, _, _, _, argD_frame hop h t ws, hs⟩
  enterT := fun hg _ _ _ hen => argQ_enter hA hg hen
  enterC := fun hg _ _ _ _ hen => argQ_enter hA hg hen
  child := fun hnl hnr hnt hq r hr => by
    obtain ⟨_, _, _, _, h, hs⟩ := hq
    obtain ⟨new, he, hc, hcA⟩ := tstep_child (p := p) hnl hnr hnt r hr
    rw [he]; exact ⟨_, _, _, _, argD_child h hc hcA, hs⟩

/-- a call whose counter test passed, with live records, enters a body satisfying `LoopQE`. -/
theorem loopQE_enter_arg {p : Prog} (hR : S4Core.LoopShapeOK p) {g : G} {th th' : TTh} {s : List Frame} {f : String}
    {a : At} {ts : List Ty} {e : Expr} {bs : List String} {lits : List (String × Nat)} {prs : Prs}
    (hg : g.p = p) (hL : LiveL bs e th.env lits) (hP : LivePN bs th.env prs) (hb : argBad p bs lits prs f a = none)
    (hsh : ∀ d t ws, p.find? (·.name == f) = some d → evalAt th.env a = some (t, ws) →
      shp (close (ts.map (close th.σs)).reverse d.argTy) = shp t)
    (hen : enter g { th with stack := s } f ts a = some th') : LoopQE p f th'.term th'.env := by
  obtain ⟨d0, t, ws, hd0, -, hev, hterm, henv⟩ := enter_body hen
  have hσ : th'.σs = (ts.map (close th.σs)).reverse := enter_σs (th := { th with stack := s }) hen
  have hev' : evalAt th.env a = some (t, ws) := hev
  rw [hterm, henv]
  rw [hg] at hd0
  refine loopQE_body hR hd0 (fun d hd fu st ro B hk => ?_)
  have hdd : d = d0 := Option.some.inj (hd.symm.trans hd0)
  subst hdd
  simp only [argBad, hd, hk] at hb
  cases hsb : selfBound d d.body with
  | noTail => simp [hsb] at hb
  | bad => simp [hsb] at hb
  | bounded q j =>
    simp only [hsb] at hb
    refine ⟨q, j, rfl, ?_⟩
    have hle : argLeN bs lits prs B q a = true := by
      revert hb; cases argLeN bs lits prs B q a <;> simp
    rw [hσ, hsh d t ws hd hev']
    exact argLeN_count hL hP q a t ws hle (atLive_of_eval hev')

/-- **the entry clause from the argument pass**. -/
theorem entryOK_arg {p : Prog} (hT : ProgT p) (hR : S4Core.LoopShapeOK p) : EntryOK p (ArgQ p) := by
  intro g th th' s f a ts E Tot n fn hg hre hq hc hen
  obtain ⟨self, bs, lits, prs, ⟨hb, -, hL, hP⟩, hs⟩ := hq
  have hb' : argBad p bs lits prs f a = none := by
    rcases hc with ⟨x, is, e, ht⟩ | ⟨hne, hn, is, ht⟩
    · rw [ht] at hb; exact (argBad_call hb).1
    · rw [ht] at hb
      have hf : (f == self) = false := by rw [hs hn]; simpa using hne
      simpa [loopArgBad, hf] using hb
  refine loopQE_enter_arg hR hg hL hP hb' (fun d t ws hd hev => ?_) hen
  rcases hc with ⟨x, is, e, ht⟩ | ⟨-, -, is, ht⟩
  · exact argShp_call hT hre ht hd hev
  · exact argShp_tail hT hre ht hd hev

/-- the loop part of `Q` with the argument pass. -/
def LoopQA (p : Prog) (n : Nat) (fn : String) (e : Expr) (env : Env) : Prop := LoopQD p n fn e env ∧ ArgQ p n fn e env

/-- **assembly**: under `RestrictedProg`, `LoopQA` is a `QStep` invariant (no entry hypothesis). -/
theorem loopQA_step {p : Prog} (hT : ProgT p) (hR : RestrictedProg p) : QStep p (LoopQA p) :=
  loopQD_step hT (S4Core.RestrictedProg.shape hR)
    (fun d hd => (hR.2 d hd).2) (argQ_step (RestrictedProg.arg hR))
    (entryOK_arg hT (S4Core.RestrictedProg.shape hR))

/-- start code passing the argument pass starts an argument-pass state over an env with names `vs`. -/
theorem argD_start {p : Prog} {vs : List String} {e : Expr} {env : Env}
    (h : loopArgBad p (startSelf p) (startNames vs e) [] [] e = none) (hv : env.map (·.1) = vs) :
    ArgD p (startSelf p) (startNames vs e) [] [] e env := by
  refine ⟨h, ?_, fun c v hc => by simp at hc, fun x a b hf => by simp at hf⟩
  intro z
  simp only [hv, startNames, List.append_assoc, List.count_append]
  omega

/-- the start case: a thread passing `startThOK` satisfies the argument part on its stack and code. -/
theorem startThOK_argQ {p : Prog} {th : TTh} (h : startThOK p th = true) :
    FrQ (ArgQ p) (th.stack.map (startSelf p, ·)) ∧ ArgQ p th.stack.length (startSelf p) th.term th.env := by
  simp only [startThOK, startCodeOK, Bool.and_eq_true, List.all_eq_true, Option.isNone_iff_eq_none] at h
  refine ⟨fun pre f rest he t ws => ?_, ⟨_, _, _, _, argD_start h.1.2 rfl, fun _ => rfl⟩⟩
  have hm : f ∈ th.stack.map (startSelf p, ·) := by simp [he]
  obtain ⟨fr, hfr, rfl⟩ := List.mem_map.1 hm
  exact ⟨_, _, _, _, argD_start (h.2 fr hfr).2 rfl, fun _ => rfl⟩

/-- every thread of a start configuration with `StartCallsOK`. -/
theorem startCallsOK_argQ {p : Prog} {c0 : Cfg} (h : StartCallsOK p c0) :
    ∀ th ∈ c0.ths, FrQ (ArgQ p) (th.stack.map (startSelf p, ·)) ∧
      ArgQ p th.stack.length (startSelf p) th.term th.env := fun th hth => by
  simp only [StartCallsOK, Array.all_eq_true_iff_forall_mem] at h; exact startThOK_argQ (h th hth)


end TermSound

#print axioms TermSound.argQ_step
#print axioms TermSound.entryOK_arg
#print axioms TermSound.loopQA_step
#print axioms TermSound.startCallsOK_argQ
