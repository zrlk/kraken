import WeakCore.S4RunRE
import WeakCore.S4Split
/-! The ghost half of the loop invariant: `GQ (LoopQA p)` holds on every
thread of every `TrustedStep ∨ Ext` run from a start satisfying `StartCallsOK`, under `RestrictedCoreProg`. With
`thInvRE_runH` this is `ThInvSX (LoopQA p)` along runs (`thInvSX_runH`). Arms: the own step (`tstep_frQ`), a promise,
another thread's step (code untouched), a trusted step (the parent binds `x`; the child starts at a `tail` with an
empty stack), an extern step (binds `x`; `wake` only sets a permit). No premise beyond the handler theorems' own. -/
namespace S4Run
open CoreLang CoreTerm TermRun TermSound TermMain TermSys TermCut TermSpawnStep TermExtStep TermLiveMach TermLiveL3
open WeakMem (Arch)

variable {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {c0 : Cfg}

/-! ### `LoopQA` under the handler premise -/

/-- The handler premise gives the shape facts of the loop lemmas. -/
theorem restrictedCoreProg_shape (h : RestrictedCoreProg p) : S4Core.LoopShapeOK p := by
  refine ⟨h.1, fun d hd fu st ro B hk => ?_⟩
  have hok := (h.2 d hd).1
  simp only [restrictedCoreDeclOK, hk, Bool.and_eq_true] at hok
  obtain ⟨⟨⟨⟨h0, hsb⟩, -⟩, -⟩, -⟩ := hok
  refine ⟨h0, ?_⟩
  cases hb : selfBound d d.body with
  | bounded q j => exact ⟨q, j, rfl⟩
  | _ => simp [hb] at hsb

/-- `loopQA_step` under the handler premise `RestrictedCoreProg` (it reads only the shape facts and both passes). -/
theorem loopQA_stepC (hT : CoreTyping.ProgT p) (hR : RestrictedCoreProg p) : QStep p (LoopQA p) :=
  have hp : ∀ d ∈ p, (loopCallBad p d.name d.allNames [] [] d.body).isNone = true ∧
      loopArgBad p d.name d.allNames [] [] d.body = none := fun d hd => by
    have := (hR.2 d hd).2
    simpa only [loopCallsOK, Bool.and_eq_true, Option.isNone_iff_eq_none] using this
  loopQD_step hT (restrictedCoreProg_shape hR) (fun d hd => (hR.2 d hd).2) (argQ_step (fun d hd => (hp d hd).2))
    (entryOK_arg hT (restrictedCoreProg_shape hR))

/-- An op the two passes and the self-tail judge step over: bound by a `let`, it records nothing. -/
def PlainOp (op : Op) : Prop :=
  (∀ v, op ≠ .atom (.lit v)) ∧ (∀ a, op ≠ .nameI a) ∧ (∀ a b, op ≠ .pair a b) ∧ (∀ f is a ts, op ≠ .call f is a ts) ∧
    ∀ x e d vs dec nam tup guard, selfBoundW d vs dec nam tup guard (.let_ x op e) = selfBoundW d vs dec nam tup guard e

theorem plainOp_tcall (t : Trusted) (f : String) (is : List String) (a : At) (T : Ty) (ts : List Ty) :
    PlainOp (.tcall t f is a T ts) :=
  ⟨fun _ => nofun, fun _ => nofun, fun _ _ => nofun, fun _ _ _ _ => nofun, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem plainOp_ext (n : ExtName) (a : At) : PlainOp (.ext n a) :=
  ⟨fun _ => nofun, fun _ => nofun, fun _ _ => nofun, fun _ _ _ _ => nofun, fun _ _ _ _ _ _ _ _ => rfl⟩

theorem plainOp_load (acq : Bool) (a : At) : PlainOp (.load acq a) :=
  ⟨fun _ => nofun, fun _ => nofun, fun _ _ => nofun, fun _ _ _ _ => nofun, fun _ _ _ _ _ _ _ _ => rfl⟩

section
open CoreTyping TermClose TermTv TermCert TermMem TermFul TermStep TermGlob TermTyped in
/-- (Dev) A havoc move of a thread with `ThInvRE` is a `.dev` load (the `cas`/`fetch` arms are untyped until R4);
the arm analysis of `TermTyped.havoc_typedR`, keeping the new term and environment.
TODO(rebase): merge with `TermTyped.havoc_typedR`/`havoc_shape`. -/
theorem havoc_loadR {c c' : Cfg} {i : Nat} {th : TTh} {E : TEnv} {Tot : Res} (hth : c.ths[i]? = some th)
    (hR : ThInvRE p E th Tot) (h : HavocStep k arch c i c') :
    (∃ x acq a e u ws, th.term = .let_ x (.load acq a) e ∧
      c' = { c with ths := c.ths.set! i { th with term := e, env := (x, u, ws) :: th.env } }) ∨
      AllocMove c i c' := by
  obtain ⟨ρ, η, cx, Rf, Rs, hCE, hE, hT, htv, hi, hsum, hpw, hDy⟩ := hR
  have key' : ∀ {a : At} {tw t : Ty} {pw : Word}, cx.peek a = .ok tw → evalAt th.env a = some (t, [pw]) →
      etok (skel t) = etok (skel (close th.σs tw)) := fun hp hea => by
    obtain ⟨rt, ws, hq, -, hL⟩ := peek_VR hi.1.2.1 hp
    rw [hea] at hq; cases hq; exact hL.2.1
  cases h with
  | @load th0 x acq a e0 t u pw b ws hth' hterm =>
      rw [hth] at hth'; cases hth'
      exact .inl ⟨x, acq, a, e0, u, ws, hterm, rfl⟩
  | casEq hth' hterm hea _ _ _ hcell =>
      rw [hth] at hth'; cases hth'; rw [hterm] at hT; exact (cas_dev_untyped hT.1 key' hea hcell).elim
  | casNe hth' hterm hea _ _ _ hcell =>
      rw [hth] at hth'; cases hth'; rw [hterm] at hT; exact (cas_dev_untyped hT.1 key' hea hcell).elim
  | fetch hth' hterm hea _ _ hcell =>
      rw [hth] at hth'; cases hth'; rw [hterm] at hT; exact (fetch_dev_untyped hT.1 key' hea hcell).elim
  | alloc hth' hterm hp hev hnum hok hacc hlen hv =>
      exact .inr ⟨_, _, _, _, _, _, _, _, _, hth', hterm,
        (by rcases hv with ⟨_, rfl, -⟩ | ⟨rfl, -⟩ <;> rfl), hp, rfl,
        ⟨_, _, _, _, hev, hnum, hok, hacc, hlen, hv⟩⟩
end

/-- `LoopQA` across a `let` of a plain op, for any bound value. -/
theorem loopQA_bind {n : Nat} {fn x : String} {op : Op} {e : Expr} {env : Env} (ho : PlainOp op)
    (h : LoopQA p n fn (.let_ x op e) env) : ∀ t ws, LoopQA p n fn e ((x, t, ws) :: env) := by
  intro t ws
  obtain ⟨hl, hn, hpr, hc, hsb⟩ := ho
  obtain ⟨⟨⟨_, _, _, _, hc1⟩, hd⟩, ⟨_, _, _, _, ⟨hb, hN, hL, hP⟩, hs⟩⟩ := h
  refine ⟨⟨⟨_, _, _, _, callD_let_gen hc1 hl hn t ws⟩, fun h1 => ?_⟩,
    ⟨_, _, _, _, ⟨by rw [← argBad_let_gen hl hpr hc]; exact hb, envN_cons hN, liveL_let hL,
      livePN_cons (envN_cons hN) hP⟩, hs⟩⟩
  obtain ⟨hq, _, _, _, hcd⟩ := hd h1
  exact ⟨loopQE_let (fun {d vs dec nam tup guard} => hsb x e d vs dec nam tup guard) hq t ws, _, _, _,
    callD_let_gen hcd hl hn t ws⟩

/-! ### The ghost on one thread -/

/-- A thread past a `let` of a plain op: same stack, `x` bound, continuing at the body. -/
theorem gq_bind {th th' : TTh} {x : String} {op : Op} {e : Expr} {t : Ty} {ws : List Word} (hG : GQ (LoopQA p) th)
    (ht : th.term = .let_ x op e) (ho : PlainOp op) (h1 : th'.term = e) (h2 : th'.env = (x, t, ws) :: th.env)
    (h3 : th'.stack = th.stack) : GQ (LoopQA p) th' := by
  obtain ⟨gs, hg, hs, fn, hq⟩ := hG
  refine ⟨gs, hg.trans h3.symm, hs, fn, ?_⟩
  rw [h1, h2, h3]
  rw [ht] at hq
  exact loopQA_bind ho hq t ws

/-- A thread at a `tail f` with an empty stack (a spawned child): take `f` as the running function. -/
theorem gq_tail {th : TTh} {f : String} {is : List String} {a : At} {ts : List Ty} (ht : th.term = .tail f is a ts)
    (hs : th.stack = []) : GQ (LoopQA p) th := by
  refine ⟨[], by simp [hs], fun pre f' rest he => by simp at he, f, ?_⟩
  rw [hs, ht]
  refine ⟨⟨⟨f, checkerIdxNames ++ th.env.map (·.1), [], [],
      ⟨by simp [loopCallBad], fun z => by simp [Expr.binders, Expr.idxBinders, List.count_append],
        fun c v hv => by simp at hv, fun c v hv => by simp at hv⟩⟩, fun h => absurd h (by simp)⟩,
    f, th.env.map (·.1) ++ checkerIdxNames, [], [],
    ⟨by simp [loopArgBad], fun z => by simp [Expr.binders, Expr.idxBinders, List.count_append],
      fun c v hv => by simp at hv, fun x a b hf => by simp at hf⟩, fun _ => rfl⟩

/-- An element of a list of naturals is at most its sum. -/
theorem le_sum_of_mem {l : List Nat} {a : Nat} (h : a ∈ l) : a ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons b l ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := ih h; omega

/-- No declaration is named `startSelf p` (it is longer than every name). -/
theorem find_startSelf (p : Prog) : p.find? (·.name == startSelf p) = none := by
  simp only [List.find?_eq_none, beq_iff_eq]
  intro d hd he
  have h1 : d.name.length ≤ (String.join (p.map (·.name))).length := by
    rw [String.length_join]
    exact le_sum_of_mem (List.mem_map.2 ⟨_, List.mem_map.2 ⟨d, hd, rfl⟩, rfl⟩)
  have h2 := congrArg String.length he
  simp only [startSelf, String.length_append] at h2
  have h3 : "#".length = 1 := by decide
  omega

/-! ### The ghost on every thread of a configuration -/

/-- Every thread of `ths` carries the ghost. -/
abbrev GQAll (Q : Nat → String → Expr → Env → Prop) (ths : Array TTh) : Prop :=
  ∀ (j : Nat) (t : TTh), ths[j]? = some t → GQ Q t

theorem gqAll_set {Q : Nat → String → Expr → Env → Prop} {ths : Array TTh} {i : Nat} {th : TTh} (hG : GQAll Q ths)
    (h : GQ Q th) : GQAll Q (ths.set! i th) := fun j t ht => by
  rcases set_get_cases ht with ⟨-, rfl⟩ | ⟨-, ht⟩
  · exact h
  · exact hG j t ht

theorem gqAll_spawn {Q : Nat → String → Expr → Env → Prop} {ths : Array TTh} {i : Nat} {par kid : TTh}
    (hG : GQAll Q ths) (hp : GQ Q par) (hk : GQ Q kid) : GQAll Q ((ths.set! i par).push kid) := fun j t ht => by
  rw [Array.getElem?_push] at ht
  split at ht
  · exact Option.some.inj ht ▸ hk
  · exact gqAll_set hG hp j t ht

theorem gqAll_setPermit {Q : Nat → String → Expr → Env → Prop} {c : Cfg} {j : Nat} {v : WeakMem.Ts}
    (hG : GQAll Q c.ths) : GQAll Q (setPermit c j v).ths := by
  unfold setPermit
  split
  · rename_i th hth; exact gqAll_set hG (hG j th hth)
  · exact hG

theorem gqAll_wake {Q : Nat → String → Expr → Env → Prop} {c : Cfg} {i : Nat} {v : WeakMem.Ts} {n : ExtName}
    {ws : List Word} (hG : GQAll Q c.ths) : GQAll Q (wake c i v n ws).ths := by
  unfold wake
  split
  · split
    · exact gqAll_setPermit hG
    · exact hG
  · exact hG

/-- The start: `StartCallsOK` gives the ghost with every frame and the running code named `startSelf p`. -/
theorem gq_start (h : StartCallsOK p c0) : GQAll (LoopQA p) c0.ths := by
  intro j th hth
  have hm := Array.mem_of_getElem? hth
  have hA := startCallsOK_argQ h th hm
  have hO := h
  simp only [StartCallsOK, Array.all_eq_true_iff_forall_mem] at hO
  have ht := hO th hm
  simp only [startThOK, Bool.and_eq_true, List.all_eq_true] at ht
  have hE : ∀ e env, LoopQE p (startSelf p) e env := fun e env d hd => by rw [find_startSelf] at hd; cases hd
  refine ⟨th.stack.map (startSelf p, ·), by simp [List.map_map, Function.comp_def], fun pre f rest he t ws => ?_,
    startSelf p, ⟨⟨_, _, _, _, callD_start ht.1 _⟩, fun _ => ⟨hE _ _, _, _, _, callD_start ht.1 _⟩⟩, hA.2⟩
  have hmf : f ∈ th.stack.map (startSelf p, ·) := by simp [he]
  obtain ⟨fr, hfr, rfl⟩ := List.mem_map.1 hmf
  exact ⟨⟨⟨_, _, _, _, callD_start (ht.2 fr hfr) _⟩, fun _ => ⟨hE _ _, _, _, _, callD_start (ht.2 fr hfr) _⟩⟩,
    hA.1 pre _ rest he t ws⟩

/-- **One step keeps the ghost on every thread**, given `ThInvRE` on every thread before the step. -/
theorem gq_step (hQ : QStep p (LoopQA p)) {c c' : Cfg}
    (hre : ∀ (i : Nat) (th : TTh), c.ths[i]? = some th → ∃ E Tot, ThInvRE p E th Tot) (hG : GQAll (LoopQA p) c.ths)
    (h : Step p k arch c c' ∨ SpH p k arch c0 c c') : GQAll (LoopQA p) c'.ths := by
  rcases h with (⟨i, hc, -⟩ | ⟨i, a, v, w, -, -, -⟩ | ⟨i, -, hh, -⟩) |
    (⟨i, x, t, f, is, a, T, ts, e, th, hth, hterm, hst⟩ | ⟨i, x, n, a, e, th, rt, ws, rs, hth, hterm, -, -, -, -⟩)
  · rw [threadSteps] at hc
    split at hc
    · simp at hc
    · rename_i th hth
      obtain ⟨⟨mem, pairs, th'⟩, hr, rfl⟩ := List.mem_map.1 hc
      obtain ⟨E, Tot, hE⟩ := hre i th hth
      obtain ⟨gs, hg, hs, fn, hq⟩ := hG i th hth
      exact gqAll_set hG (tstep_frQ hQ rfl hE hg hs hq _ hr)
  · unfold promise
    split
    · exact hG
    · rename_i th hth; exact gqAll_set hG (hG i th hth)
  · obtain ⟨th, -, hth, -⟩ := hh.stF
    obtain ⟨E, Tot, hE⟩ := hre i th hth
    rcases havoc_loadR hth hE hh with ⟨x, acq, a, e, u, ws, hterm, rfl⟩ |
        ⟨th1, x, n, a, e, τ, m, us, vals, hth1, hterm, -, -, rfl, -⟩
    · exact gqAll_set hG (gq_bind (hG i th hth) hterm (plainOp_load ..) rfl rfl rfl)
    · rw [hth] at hth1; cases hth1
      exact gqAll_set hG (gq_bind (hG i th hth) hterm (plainOp_ext ..) rfl rfl rfl)
  · have hpar := gq_bind (th' := spawnPar c i th x e) (hG i th hth) hterm (plainOp_tcall ..) rfl rfl rfl
    cases t
    · obtain ⟨rt, ws, -, -, -, -, rfl⟩ := hst
      exact gqAll_spawn hG hpar (gq_tail rfl rfl)
    · obtain ⟨d, rt, ws, -, -, -, -, rfl⟩ := hst
      exact gqAll_spawn hG hpar (gq_tail rfl rfl)
  · have hb : ∀ t ws (th' : TTh), th'.term = e → th'.env = (x, t, ws) :: th.env → th'.stack = th.stack →
        GQAll (LoopQA p) (c.ths.set! i th') := fun t ws th' h1 h2 h3 =>
      gqAll_set hG (gq_bind (hG i th hth) hterm (plainOp_ext ..) h1 h2 h3)
    refine gqAll_wake ?_
    unfold extCfg
    split
    · unfold curCfg
      split
      · exact hb _ _ _ rfl rfl rfl
      · exact hb _ _ _ rfl rfl rfl
    · exact hb _ _ _ rfl rfl rfl

/-- **The ghost along runs.** -/
theorem gq_runH (O : ObligationsFX p k arch (SpH p k arch c0) Init (fun _ => True) c0)
    (hk : k.storeDepRts = true) (h0 : InitOK p k arch Init (fun _ => True) c0) (hR : RestrictedCoreProg p)
    (hS : StartCallsOK p c0) {c : Cfg} (hr : StepsG p k arch (SpH p k arch c0) c0 c) :
    GQAll (LoopQA p) c.ths := by
  have hQ := loopQA_stepC O.typed hR
  have key : ∀ {c c'}, StepsG p k arch (SpH p k arch c0) c c' → StepsG p k arch (SpH p k arch c0) c0 c →
      GQAll (LoopQA p) c.ths → GQAll (LoopQA p) c'.ths := by
    intro c c' h
    induction h with
    | refl => exact fun _ hG => hG
    | step h1 _ ih =>
      intro hc hG
      obtain ⟨Eg, Tot, H⟩ := thInvRE_runH O hk h0 hc
      refine ih (stepsG_snoc hc h1) (gq_step hQ (fun i th hth => ?_) hG h1)
      obtain ⟨S, hE⟩ := H i th hth
      exact ⟨_, _, hE⟩
  exact key hr (.refl _) (gq_start hS)

/-- **`ThInvSX (LoopQA p)` on every thread of every EM0-reachable configuration.** -/
theorem thInvSX_runH (O : ObligationsFX p k arch (SpH p k arch c0) Init (fun _ => True) c0)
    (hk : k.storeDepRts = true) (h0 : InitOK p k arch Init (fun _ => True) c0) (hR : RestrictedCoreProg p)
    (hS : StartCallsOK p c0) {c : Cfg} (hr : StepsG p k arch (SpH p k arch c0) c0 c) :
    ∃ (Eg : GEnv) (Tot : Nat → Res), ∀ i th, c.ths[i]? = some th →
      ∃ S, ThInvSX (LoopQA p) p (Cut Eg i S) th (Tot i) := by
  obtain ⟨Eg, Tot, H⟩ := thInvRE_runH O hk h0 hr
  refine ⟨Eg, Tot, fun i th hth => ?_⟩
  obtain ⟨S, hE⟩ := H i th hth
  exact ⟨S, hE, gq_runH O hk h0 hR hS hr i th hth⟩

/-- **On machine runs**: every prefix of a `machineH` run from `c0`. -/
theorem thInvSX_machine (O : ObligationsFX p k arch (SpH p k arch c0) Init (fun _ => True) c0)
    (hk : k.storeDepRts = true) (h0 : InitOK p k arch Init (fun _ => True) c0) (hR : RestrictedCoreProg p)
    (hS : StartCallsOK p c0) {r : LRun (TermLiveCert.machineH p k arch).L} (hr : (TermLiveCert.machineH p k arch).Run r)
    (hs : r.cfg 0 = c0) (n : Nat) :
    ∃ (Eg : GEnv) (Tot : Nat → Res), ∀ i th, (r.cfg n).ths[i]? = some th →
      ∃ S, ThInvSX (LoopQA p) p (Cut Eg i S) th (Tot i) := by
  have h := TermLiveCert.machineH_run_stepsE hr n
  rw [hs] at h
  exact thInvSX_runH O hk h0 hR hS h

end S4Run

#print axioms S4Run.gq_runH
#print axioms S4Run.thInvSX_runH
#print axioms S4Run.thInvSX_machine
