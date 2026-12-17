import WeakCore.S4Handler
/-! Entries without an invoking call: no allocation inside a restricted function however it is entered by a tail call
(also a `loop` function tail-called from unrestricted code), and from the first state of a thread that starts at a
tail call of a restricted function (a spawned child, or a start thread). The invariant `InvN` is the restricted
segment without the fuel measure, the loop part and the argument pass: the rule (`restrictedCoreOK`) and the checker-context
state (`St`) of the running restricted declaration, for the running code and every pending frame. -/
namespace S4Entry
open CoreLang CoreTerm CoreTyping TermRun TermSound TermClose TermTv RCoarse RSkel S4Fuel TermNallocF
open TermSpawnStep TermExtStep TermLiveMach TermLiveL3 TermLiveCert TermMain S4Run HandlerS4
open S4Fuel (kindOfP kindOfP_restricted)
open S4NoAlloc (let_tbl inl_bind inr_bind evalOp_sum_nalloc case_arms injM_nalloc)
open WeakMem (Arch)

variable {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {c0 : Cfg}

/-! ### The invariant -/

/-- Code `e` over `env` at type arguments `σs`, inside the restricted declaration `d`. -/
def SegN (p : Prog) (d : Decl) (σs : List Ty) (e : Expr) (env : Env) : Prop :=
  p.find? (·.name == d.name) = some d ∧ (∃ fu st ro l, d.kind = .restricted fu st ro l) ∧
    restrictedCoreOK d.name (kindOfP p) (declTbl p d) e = true ∧ St p (declTbl p d) σs e env

/-- The top `ds.length` frames are pending restricted segments, for every returned value. -/
def FramesN (p : Prog) : List Decl → List Frame → Prop
  | [], _ => True
  | d :: ds, fr :: frs => (∀ ws, SegN p d fr.σs fr.body ((fr.x, fr.ty, ws) :: fr.env)) ∧ FramesN p ds frs
  | _ :: _, [] => False

def InvN (p : Prog) (th : TTh) (d : Decl) (ds : List Decl) : Prop :=
  SegN p d th.σs th.term th.env ∧ FramesN p ds th.stack

theorem segN_body (hR : RestrictedCoreProg p) {d : Decl} (hd : p.find? (·.name == d.name) = some d)
    {fu st : Nat} {ro : Bool} {l : Option Nat} (hk : d.kind = .restricted fu st ro l) {σs : List Ty} {ws : List Word}
    (hK : EntryK d σs) : SegN p d σs d.body [(d.arg, close σs d.argTy, ws)] := by
  obtain ⟨-, -, hok, hcore, -⟩ := declOK hR hd hk
  exact ⟨hd, ⟨fu, st, ro, l, hk⟩, hcore, st_entry hok hK⟩

/-- Past a `let` whose result type the op fixes (a call's frame, an extern). -/
theorem segN_bind {d : Decl} {σs : List Ty} {x : String} {op : Op} {e : Expr} {env : Env} {rty : Ty}
    (hres : ∀ cx cx', OpT p cx x op cx' → SkC cx σs env → KindsOK cx.ke σs → OpRes cx cx' σs x rty)
    (hS : SegN p d σs (.let_ x op e) env) (ws : List Word) : SegN p d σs e ((x, rty, ws) :: env) :=
  ⟨hS.1, hS.2.1, (core_let hS.2.2.1).1, st_bindRes hS.2.2.2 hres⟩

theorem segN_ext {d : Decl} {σs : List Ty} {x : String} {n : ExtName} {a : At} {e : Expr} {env : Env}
    (hS : SegN p d σs (.let_ x (.ext n a) e) env) (ws : List Word) : SegN p d σs e ((x, n.sig.2, ws) :: env) := by
  refine segN_bind (fun cx cx' hT _ _ => ?_) hS ws
  cases hT with
  | ext hu hok _ hb => exact opRes_bind (sim_use hu) hb (by rw [sig2_closed _ _ hok])
  | extPeek _ _ hok _ hb => exact opRes_bind (sim_refl _) hb (by rw [sig2_closed _ _ hok])

theorem segN_let_step (hT : ProgT p) {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh}
    {d : Decl} {x : String} {op : Op} {e : Expr} (hg : g.p = p) (hterm : th.term = .let_ x op e)
    (hc : ∀ f is a ts, op ≠ .call f is a ts) (hcc : ∀ f a, op ≠ .callc f a) (hS : SegN p d th.σs th.term th.env) :
    ∀ r ∈ tstep g mem pairs th, SegN p d r.2.2.σs r.2.2.term r.2.2.env := by
  intro r hr
  obtain ⟨hd, hkd, hcore, hSt⟩ := hS
  obtain ⟨hte, -⟩ := tstep_let_env hterm hc hcc r hr
  rw [hterm] at hcore
  obtain ⟨hcore', hna⟩ := core_let hcore
  exact ⟨hd, hkd, hte ▸ hcore', st_let hT hg hterm hc hcc hna hSt r hr⟩

theorem segN_child {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {d : Decl}
    (hnl : ∀ x op e, th.term ≠ .let_ x op e) (hnr : ∀ a, th.term ≠ .ret a)
    (hnt : ∀ f is a ts, th.term ≠ .tail f is a ts) (hS : SegN p d th.σs th.term th.env) :
    ∀ r ∈ tstep g mem pairs th, SegN p d r.2.2.σs r.2.2.term r.2.2.env := by
  intro r hr
  obtain ⟨hd, hkd, hcore, hSt⟩ := hS
  obtain ⟨new, -, hds⟩ := tstep_sub hnl hnr hnt r hr
  exact ⟨hd, hkd, (dsub_core (cf := declFuel p) hds hcore).1, st_child hnl hnr hnt hSt r hr⟩

theorem invN_same {th th' : TTh} {d : Decl} {ds : List Decl} (hst : th'.stack = th.stack)
    (hfr : FramesN p ds th.stack) (h : SegN p d th'.σs th'.term th'.env) :
    ∃ d' ds', InvN p th' d' ds' ∧ ds'.length + th.stack.length = ds.length + th'.stack.length :=
  ⟨d, ds, ⟨h, hst ▸ hfr⟩, by rw [hst]⟩

/-! ### One step -/

/-- **A step keeps `InvN`** (the shape of `S4Fuel.step_dec` without the measure): every `tstep` successor of a
thread in `InvN` returns at the entry level or is in `InvN` again. Calls, `callc`s and tail calls (self tails
included) enter restricted bodies, which the checker accepted. -/
theorem stepN (hT : ProgT p) (hR : RestrictedCoreProg p) {g : G} {mem : WeakMem.Memory}
    {pairs : List WeakMem.Ts} {th : TTh} {E : TEnv} {Tot : Res} {d : Decl} {ds : List Decl}
    (hg : g.p = p) (hre : ThInvRE p E th Tot) (hI : InvN p th d ds) : ∀ r ∈ tstep g mem pairs th,
      (ds = [] ∧ r.2.2.stack.length + 1 = th.stack.length) ∨
      ∃ d' ds', InvN p r.2.2 d' ds' ∧ ds'.length + th.stack.length = ds.length + r.2.2.stack.length := by
  intro r hr
  obtain ⟨hS, hfr⟩ := hI
  generalize ht : th.term = t at hS
  cases t with
  | let_ x op e =>
    cases op
    case call f is a ts =>
      have hSt := hS.2.2.2
      simp only [tstep, ht, ol, Option.mem_toList, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
      obtain ⟨th', ⟨fr, hfrm, hen⟩, rfl⟩ := hr
      simp only [callFrame, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hfrm
      obtain ⟨d0', hd0', rfl⟩ := hfrm
      have hσ := S4Fuel.enter_σs hen
      obtain ⟨d0, t0, ws, hd0, hn0, hev, hterm, henv⟩ := enter_body hen
      rw [hg] at hd0 hd0'
      subst hn0
      have e0 : d0 = d0' := Option.some.inj (hd0.symm.trans hd0'); subst e0
      have hcore := hS.2.2.1
      simp only [restrictedCoreOK, Bool.and_eq_true] at hcore
      obtain ⟨d1, fu, st, ro, l, hd1, hk⟩ := kindOfP_restricted hcore.1.2
      rw [hd0] at hd1; cases hd1
      obtain ⟨cx, cx', hTo, -, -, hk1, hlen1⟩ := st_letOp hSt
      have hKE : EntryK d0 th'.σs := by
        cases hTo with
        | call hf hi _ _ _ _ =>
          rw [find_ok hf] at hd0; cases hd0
          rw [hσ]; exact entryK_call hk1 hlen1 hi
      refine Or.inr ⟨d0, d :: ds, ⟨by rw [hterm, henv]; exact segN_body hR hd0 hk hKE, ?_⟩, ?_⟩
      · rw [enter_stack hen]
        exact ⟨segN_bind (opRes_call hT hd0) hS, hfr⟩
      · simp only [enter_stack hen, List.length_cons]; omega
    case callc fa a =>
      have hSt := hS.2.2.2
      have hcore := hS.2.2.1
      simp only [restrictedCoreOK, Bool.and_eq_true] at hcore
      obtain ⟨⟨-, hok⟩, -⟩ := hcore
      obtain ⟨y, rfl⟩ : ∃ y, fa = .var y := by cases fa <;> simp_all [codeCallOK]
      obtain ⟨ra, rb, k, w1, i1, d1, hl1, hw1, hp1, hf1, htp, f0, s0, ro0, l0, hk0, -⟩ :=
        callc_crux hre (ht ▸ hSt) ht hok
      simp only [tstep, ht, evalAt, hl1, hw1, hg, hp1] at hr
      simp only [ol, Option.mem_toList, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
      obtain ⟨th', ⟨fr, hfrm, hen⟩, rfl⟩ := hr
      simp only [callFrame, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hfrm
      obtain ⟨_, -, rfl⟩ := hfrm
      have hσ := S4Fuel.enter_σs hen
      obtain ⟨d2, t0, ws, hd2, hn2, hev, hterm, henv⟩ := enter_body hen
      rw [hg, hf1] at hd2; cases hd2
      have hKE : EntryK d1 th'.σs := by rw [hσ]; simpa using entryK_nil htp
      refine Or.inr ⟨d1, d :: ds, ⟨by rw [hterm, henv]; exact segN_body hR hf1 hk0 hKE, ?_⟩, ?_⟩
      · rw [enter_stack hen]
        exact ⟨segN_bind (opRes_callc hl1 (close (([] : List Ty).map (close th.σs)).reverse d1.retTy)) hS, hfr⟩
      · simp only [enter_stack hen, List.length_cons]; omega
    all_goals
      exact Or.inr (invN_same (tstep_stack (fun _ _ _ _ _ _ he => by cases ht.symm.trans he)
        (fun _ _ _ _ he => by cases ht.symm.trans he) (fun _ he => by cases ht.symm.trans he) r hr) hfr
        (segN_let_step hT hg ht (fun _ _ _ _ he => by cases he) (fun _ _ he => by cases he) (ht ▸ hS) r hr))
  | ret a =>
    simp only [tstep, ht] at hr
    cases hst : th.stack with
    | nil => simp [hst] at hr
    | cons fr rest =>
      cases hv : evalAt th.env a with
      | none => simp [hst, hv] at hr
      | some v =>
        simp only [hst, hv, List.mem_singleton] at hr; subst hr
        cases ds with
        | nil => exact Or.inl ⟨rfl, rfl⟩
        | cons d1 ds1 =>
          rw [hst] at hfr
          obtain ⟨h1, hfr1⟩ := hfr
          exact Or.inr ⟨d1, ds1, ⟨h1 _, hfr1⟩, by simp only [List.length_cons]; omega⟩
  | tail f is a ts =>
    simp only [tstep, ht, ol, Option.mem_toList, Option.map_eq_some_iff] at hr
    obtain ⟨th', hen, rfl⟩ := hr
    have hσ := S4Fuel.enter_σs hen
    obtain ⟨d0, t0, ws, hd0, hn0, hev, hterm, henv⟩ := enter_body hen
    rw [hg] at hd0
    subst hn0
    obtain ⟨hdd, ⟨fu0, st0, ro0, l0, hkd⟩, hcore, hSt⟩ := hS
    have hst := enter_stack hen
    obtain ⟨cx, d', at_, rt, hf', hi, hk1, hlen1⟩ := st_tailInst hSt
    have e0 : d' = d0 := Option.some.inj ((find_ok hf').symm.trans hd0); subst e0
    have hKE : EntryK d' th'.σs := by rw [hσ]; exact entryK_call hk1 hlen1 hi
    have hk' : ∃ fu st ro l, d'.kind = .restricted fu st ro l := by
      cases hself : (d'.name == d.name) with
      | true =>
        have h2 := find_ok hf'
        rw [beq_iff_eq.1 hself, hdd] at h2
        exact ⟨fu0, st0, ro0, l0, Option.some.inj h2 ▸ hkd⟩
      | false =>
        simp only [restrictedCoreOK, hself, Bool.false_eq_true, ite_false] at hcore
        obtain ⟨d1, fu, st, ro, l, hd1, hk⟩ := kindOfP_restricted hcore
        rw [hd0] at hd1; cases hd1
        exact ⟨fu, st, ro, l, hk⟩
    obtain ⟨fu, st, ro, l, hk⟩ := hk'
    exact Or.inr ⟨d', ds, ⟨by rw [hterm, henv]; exact segN_body hR hd0 hk hKE, hst ▸ hfr⟩, by rw [hst]⟩
  | _ =>
    exact Or.inr (invN_same (tstep_stack (fun _ _ _ _ _ _ h => by cases ht.symm.trans h)
      (fun _ _ _ _ h => by cases ht.symm.trans h) (fun _ h => by cases ht.symm.trans h) r hr) hfr
      (segN_child (fun _ _ _ h => by cases ht.symm.trans h) (fun _ h => by cases ht.symm.trans h)
        (fun _ _ _ _ h => by cases ht.symm.trans h) (ht ▸ hS) r hr))

/-! ### No allocation from `restrictedCoreOK` and `St` alone (the body of `S4NoAlloc.seg_tstep_nalloc`, which reads only
these two conjuncts of `Seg`) -/

theorem tstep_nallocN {d : Decl} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} (hP : ProgT p)
    (hg : g.p = p) (hS : SegN p d th.σs th.term th.env) : ∀ r ∈ tstep g mem pairs th, r.2.2.nalloc = th.nalloc := by
  intro r h
  have hcore := hS.2.2.1
  have hSt := hS.2.2.2
  generalize ht : th.term = t at hcore hSt
  cases t with
  | let_ x op e =>
      cases op with
      | new a T => simp [restrictedCoreOK, opAllocates] at hcore
      | newBuf n τ => simp [restrictedCoreOK, opAllocates] at hcore
      | devNew hd l τ => simp [restrictedCoreOK, opAllocates] at hcore
      | inl τ a =>
          have hx : entriesOK (declTbl p d) x = true := by simp [restrictedCoreOK] at hcore; exact hcore.1.2
          simp only [tstep, ht, List.mem_map] at h
          obtain ⟨⟨s', t, ws⟩, hy, rfl⟩ := h
          obtain ⟨T, hT, hcs⟩ := let_tbl hP hg hSt rfl inl_bind hy
          exact evalOp_sum_nalloc hy (.inl ⟨_, _, rfl⟩) (notBoxed_of_cs (entriesOK_mem hx hT) hcs)
      | inr τ a =>
          have hx : entriesOK (declTbl p d) x = true := by simp [restrictedCoreOK] at hcore; exact hcore.1.2
          simp only [tstep, ht, List.mem_map] at h
          obtain ⟨⟨s', t, ws⟩, hy, rfl⟩ := h
          obtain ⟨T, hT, hcs⟩ := let_tbl hP hg hSt rfl inr_bind hy
          exact evalOp_sum_nalloc hy (.inr ⟨_, _, rfl⟩) (notBoxed_of_cs (entriesOK_mem hx hT) hcs)
      | _ => exact tstep_nallocEq h (by rw [ht]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp)
  | case a x e₁ y e₂ =>
      have hxy : entriesOK (declTbl p d) x = true ∧ entriesOK (declTbl p d) y = true := by
        simp [restrictedCoreOK] at hcore; exact hcore.1.1
      simp only [tstep, ht] at h
      split at h
      · rename_i u w ws hea
        obtain ⟨hbu, hbw⟩ := case_arms hSt hea hxy.1 hxy.2
        obtain ⟨⟨s1, j, pw⟩, h1, h2⟩ := List.mem_flatMap.1 h
        rcases Nat.lt_or_ge j (armsOf u).length with hj | hj
        · simp only [hj, ↓reduceIte, List.mem_map] at h2
          obtain ⟨⟨s2, q⟩, h3, rfl⟩ := h2
          exact (injM_nalloc h3 hbu).trans (projM_nallocF h1)
        · simp only [Nat.not_lt.2 hj, ↓reduceIte, List.mem_map] at h2
          obtain ⟨⟨s2, q⟩, h3, rfl⟩ := h2
          exact (injM_nalloc h3 hbw).trans (projM_nallocF h1)
      · simp at h
  | _ => exact tstep_nallocEq h (by rw [ht]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp)

theorem segN_not_park {d : Decl} {σs : List Ty} {e : Expr} {env : Env} (hS : SegN p d σs e env) :
    ∀ x a e', e ≠ .let_ x (.ext .park a) e' := by
  rintro x a e' rfl
  have h := hS.2.2.1
  simp [restrictedCoreOK] at h

/-- (Lend) A restricted (`SegN`) thread is never at an allocating extern (`segN_not_park`'s twin). -/
theorem segN_not_alloc {d : Decl} {σs : List Ty} {e : Expr} {env : Env} (hS : SegN p d σs e env) : ¬ AllocT e := by
  rintro ⟨x, n, a, e', rfl, hn⟩
  have h := hS.2.2.1
  simp [restrictedCoreOK, CoreTerm.ExtName.isMapping_of_isAlloc hn] at h

/-! ### One own move -/

/-- An own move of `i` in `InvN`: a return at the entry level, or `InvN` again; and it keeps `nalloc`. -/
theorem own_moveN (hT : ProgT p) (hR : RestrictedCoreProg p) {c c' : Cfg} {i : Nat} {th : TTh} {E : TEnv}
    {Tot : Res} {d : Decl} {ds : List Decl} (hth : c.ths[i]? = some th) (hre : ThInvRE p E th Tot)
    (hI : InvN p th d ds) (hm : mstepE p k arch c (i, .thr) c') :
    ∃ th', c'.ths[i]? = some th' ∧ th'.nalloc = th.nalloc ∧
      ((ds = [] ∧ th'.stack.length + 1 = th.stack.length) ∨
        ∃ d' ds', InvN p th' d' ds' ∧ ds'.length + th.stack.length = ds.length + th'.stack.length) := by
  have hcore := hI.1.2.2.1
  rcases hm with ⟨h1, -⟩ | (⟨x, f, a, T, ts, e, th0, rt, ws, h1, h2, -⟩ | ⟨x, f, is, a, T, ts, e, th0, d0, rt, ws, h1, h2, -⟩) |
      ⟨x, nn, a, e, th0, rt, ws, rs, h1, h2, -, -, -, -, -, rfl⟩
  · obtain ⟨rr, hrr, -, hget⟩ := TermLiveRel.threadSteps_rec hth h1
    exact ⟨rr.2.2, hget, tstep_nallocN hT rfl hI.1 rr hrr, stepN hT hR rfl hre hI rr hrr⟩
  all_goals rw [hth] at h1; cases h1; rw [h2] at hcore
  · simp [restrictedCoreOK, opAllocates] at hcore
  · simp [restrictedCoreOK, opAllocates] at hcore
  have hcur : nn ≠ .current := by rintro rfl; simp [restrictedCoreOK] at hcore
  have key : ∀ (th' : TTh) (w : List Word), th'.term = e → th'.env = (x, nn.sig.2, w) :: th.env →
      th'.stack = th.stack → th'.σs = th.σs → InvN p th' d ds := fun th' w e1 e2 e3 e4 =>
    ⟨by rw [e1, e2, e4]; exact segN_ext (h2 ▸ hI.1) w, e3 ▸ hI.2⟩
  rcases wake_get (extCfg c i th x nn e ws rs) i (relView th.vs) nn ws i with hw | ⟨th1, u, hw1, hw2⟩
  · rw [extCfg_ths_self hth x nn e ws rs hcur] at hw
    exact ⟨_, hw, rfl, .inr ⟨d, ds, key _ _ (by rfl) (by rfl) (by rfl) (by rfl), rfl⟩⟩
  · rw [extCfg_ths_self hth x nn e ws rs hcur] at hw1
    cases hw1
    exact ⟨_, hw2, rfl, .inr ⟨d, ds, key _ _ (by rfl) (by rfl) (by rfl) (by rfl), rfl⟩⟩

/-- `own_moveN` for `machineH` moves: an own havoc move keeps `InvN` (same frames) and `nalloc`. -/
theorem own_moveNH (hT : ProgT p) (hR : RestrictedCoreProg p) {c c' : Cfg} {i : Nat} {th : TTh} {E : TEnv}
    {Tot : Res} {d : Decl} {ds : List Decl} (hth : c.ths[i]? = some th) (hre : ThInvRE p E th Tot)
    (hI : InvN p th d ds) (hm : mstepH p k arch c (i, .thr) c') :
    ∃ th', c'.ths[i]? = some th' ∧ th'.nalloc = th.nalloc ∧
      ((ds = [] ∧ th'.stack.length + 1 = th.stack.length) ∨
        ∃ d' ds', InvN p th' d' ds' ∧ ds'.length + th.stack.length = ds.length + th'.stack.length) := by
  rcases mstepH_cases hm with hm | ⟨-, hh, -⟩
  · exact own_moveN hT hR hth hre hI hm
  · have hh' : HavocStep k arch c i c' := hh
    rcases TermTyped.havoc_shape hth (TermSound.ThInvRE.thInvE hre) hh' with
      ⟨x, acq, a, e, t, u, pw, ws, ht, hea, hcell, hok, -, rfl⟩ | hA
    rotate_left
    · obtain ⟨th0, hth0, hT0⟩ := hA.allocT
      rw [hth] at hth0; cases hth0
      exact absurd hT0 (segN_not_alloc hI.1)
    have hS := hI.1
    rw [ht] at hS
    exact ⟨{ th with term := e, env := (x, u, ws) :: th.env }, TermCert.arr_set hth, rfl,
      .inr ⟨d, ds, ⟨segN_bind (S4Fuel.havoc_res hea hcell hok) hS ws, hI.2⟩, rfl⟩⟩

/-! ### Entering by a tail call -/

theorem enter_nalloc {g : G} {th th' : TTh} {f : String} {ts : List Ty} {a : At} (h : enter g th f ts a = some th') :
    th'.nalloc = th.nalloc := by
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, ⟨_, _⟩, -, rfl⟩ := h; rfl

/-- Thread state `th` is about to tail-call a restricted function. -/
def AtTail (p : Prog) (th : TTh) : Prop :=
  ∃ h f is a ts, th.term = .tail f is a ts ∧ p.find? (·.name == f) = some h ∧
    ∃ fu st ro l, h.kind = .restricted fu st ro l

theorem atTail_notHavoc {th : TTh} (hA : AtTail p th) : ¬ HavocT th.term := by
  obtain ⟨_, _, _, _, _, ht, -⟩ := hA
  rw [ht]; intro hx; exact hx

/-- (Lend) A tail call is not an allocating extern. -/
theorem atTail_notAlloc {th : TTh} (hA : AtTail p th) : ¬ AllocT th.term := by
  obtain ⟨_, _, _, _, _, ht, -⟩ := hA
  rw [ht]; rintro ⟨_, _, _, _, h, -⟩; cases h

/-- The own move from a tail call of a restricted function enters its body in `InvN` (no frame), keeping the stack
and `nalloc`. No call-site condition is used: the callee's whole body was checked. -/
theorem tail_moveN (hR : RestrictedCoreProg p) {c c' : Cfg} {i : Nat} {th : TTh} {E : TEnv} {Tot : Res}
    (hth : c.ths[i]? = some th) (hre : ThInvRE p E th Tot) (hA : AtTail p th) (hm : mstepE p k arch c (i, .thr) c') :
    ∃ th' d, c'.ths[i]? = some th' ∧ th'.nalloc = th.nalloc ∧ th'.stack = th.stack ∧ InvN p th' d [] := by
  obtain ⟨h, f, is, a, ts, ht, hd, fu, st, ro, l, hk⟩ := hA
  have hn : ∀ x op e, th.term = .let_ x op e → (∃ g is a ts, op = .call g is a ts) ∨ ∃ g a, op = .callc g a :=
    fun x op e h1 => by rw [ht] at h1; cases h1
  obtain ⟨rr, hrr, -, hget⟩ := TermLiveRel.threadSteps_rec hth (S4Hand.thr_steps hm hth hn)
  simp only [tstep, ht, ol, Option.mem_toList, Option.map_eq_some_iff] at hrr
  obtain ⟨th', hen, rfl⟩ := hrr
  obtain ⟨d0, t0, ws, hd0, hn0, -, hterm, henv⟩ := enter_body hen
  have hgp : (gOf p k arch c i).p = p := rfl
  rw [hgp] at hd0
  subst hn0
  rw [hd] at hd0; cases hd0
  have hKE : EntryK h th'.σs := by
    rw [S4Fuel.enter_σs hen]; exact S4Hand.entryK_caller_tail hre ht hd
  exact ⟨th', h, hget, enter_nalloc hen, enter_stack hen, ⟨by rw [hterm, henv]; exact segN_body hR hd hk hKE, trivial⟩⟩

/-! ### The run -/

/-- Thread `i` at `c`: inside restricted code with `base` frames below the entry level, or about to tail-call a
restricted function at depth `base`. -/
def PN (p : Prog) (th : TTh) (base : Nat) : Prop :=
  (∃ d ds, InvN p th d ds ∧ ds.length + base = th.stack.length) ∨ (th.stack.length = base ∧ AtTail p th)

/-- The window from `t0` to `m`: thread `i` stays at least at its depth at `t0`. -/
def StaysFrom {L : Type} (r : LRun L) (i t0 m : Nat) : Prop :=
  ∀ u, t0 ≤ u → u < m → depthAt (r.cfg t0) i ≤ depthAt (r.cfg u) i

theorem pn_not_park {th : TTh} {base : Nat} (h : PN p th base) : ∀ x a e, th.term ≠ .let_ x (.ext .park a) e := by
  rcases h with ⟨d, ds, hI, -⟩ | ⟨-, _, f, is, a, ts, ht, -⟩
  · exact segN_not_park hI.1
  · intro x a' e he; rw [ht] at he; cases he

/-- **The run.** From a state where `i` satisfies `PN` at its own depth, through a window in which `i` does not
drop below that depth, `i` exists and keeps its `nalloc` (the window's last state included). -/
theorem nalloc_runN (O : ObligationsFX p k arch (SpH p k arch c0) Init (fun _ => True) c0) (hk : k.storeDepRts = true)
    (h0 : InitOK p k arch Init (fun _ => True) c0) (hR : RestrictedCoreProg p)
    {r : LRun (machineH p k arch).L} (hr : (machineH p k arch).Run r) (hs : r.cfg 0 = c0) {i t0 m : Nat}
    {th0 : TTh} (hth0 : (r.cfg t0).ths[i]? = some th0) (hP : PN p th0 th0.stack.length) (hin : StaysFrom r i t0 m) :
    ∀ t, t0 ≤ t → t ≤ m → ∃ th, (r.cfg t).ths[i]? = some th ∧ th.nalloc = th0.nalloc := by
  have key : ∀ dd, t0 + dd ≤ m → ∃ th, (r.cfg (t0 + dd)).ths[i]? = some th ∧ th.nalloc = th0.nalloc ∧
      (t0 + dd < m → PN p th th0.stack.length) := by
    intro dd
    induction dd with
    | zero => exact fun _ => ⟨th0, hth0, rfl, fun _ => hP⟩
    | succ dd ih =>
      intro hle
      obtain ⟨th, hth, hna, hPt⟩ := ih (by omega)
      have hPn := hPt (by omega)
      obtain ⟨Eg, Tot, H⟩ := thInvRE_machine O hk h0 hr hs (t0 + dd)
      obtain ⟨S, hre⟩ := H i th hth
      have hmv := hr (t0 + dd)
      show ∃ th', (r.cfg (t0 + dd + 1)).ths[i]? = some th' ∧ th'.nalloc = th0.nalloc ∧
        (t0 + dd + 1 < m → PN p th' th0.stack.length)
      have hdep : t0 + dd + 1 < m → ∀ th' : TTh, (r.cfg (t0 + dd + 1)).ths[i]? = some th' →
          th0.stack.length ≤ th'.stack.length := fun hlt th' h' => by
        have := hin (t0 + dd + 1) (by omega) hlt
        rwa [S4Hand.depthAt_of hth0, S4Hand.depthAt_of h'] at this
      cases hl : r.lbl (t0 + dd) with
      | none =>
        rw [hl] at hmv
        have hc : r.cfg (t0 + dd + 1) = r.cfg (t0 + dd) := hmv
        exact ⟨th, by rw [hc]; exact hth, hna, fun _ => hPn⟩
      | some l =>
        rw [hl] at hmv
        have hm : mstepH p k arch (r.cfg (t0 + dd)) l (r.cfg (t0 + dd + 1)) := hmv
        rcases S4Hand.lbl_dec l i with rfl | hne
        · rcases hPn with ⟨d, ds, hI, hlen⟩ | ⟨hlen, hA⟩
          · obtain ⟨th', hget, hna', hcase⟩ := own_moveNH O.typed hR hth hre hI hm
            refine ⟨th', hget, hna'.trans hna, fun hlt => ?_⟩
            rcases hcase with ⟨rfl, hl'⟩ | ⟨d', ds', hI', hlen'⟩
            · have := hdep hlt th' hget
              simp only [List.length_nil, Nat.zero_add] at hlen
              omega
            · exact .inl ⟨d', ds', hI', by omega⟩
          · obtain ⟨th', d, hget, hna', hst, hI'⟩ := tail_moveN hR hth hre hA (S4Hand.mstepE_of_H hm hth (atTail_notHavoc hA) (atTail_notAlloc hA))
            exact ⟨th', hget, hna'.trans hna, fun _ => .inl ⟨d, [], hI', by rw [hst]; simpa using hlen.symm⟩⟩
        · obtain ⟨th', hget, ht', he', hs', hσ', hna'⟩ := S4Hand.other_moveH hm hth hne (pn_not_park hPn)
          refine ⟨th', hget, hna'.trans hna, fun _ => ?_⟩
          rcases hPn with ⟨d, ds, hI, hlen⟩ | ⟨hlen, h, f, is, a, ts, ht, hrest⟩
          · exact .inl ⟨d, ds, ⟨by rw [ht', he', hσ']; exact hI.1, by rw [hs']; exact hI.2⟩, by rw [hs']; exact hlen⟩
          · exact .inr ⟨by rw [hs']; exact hlen, h, f, is, a, ts, by rw [ht']; exact ht, hrest⟩
  intro t h1 h2
  obtain ⟨dd, rfl⟩ : ∃ dd, t = t0 + dd := ⟨t - t0, by omega⟩
  obtain ⟨th, hth, hna, -⟩ := key dd h2
  exact ⟨th, hth, hna⟩

/-! ### A new thread starts at a tail call with an empty stack -/

open TermLiveProps TermLiveHeld in
/-- A thread that a move creates (absent before, present after) is a spawned child: its term is a tail call and its
stack is empty (`spawnKid`, `spawnKidI`). -/
theorem new_thread_tail {c c' : Cfg} {l : Nat × Lbl} (h : mstepE p k arch c l c') {j : Nat} {th : TTh}
    (hj : c.ths[j]? = none) (hth : c'.ths[j]? = some th) :
    ∃ f is a ts, th.term = .tail f is a ts ∧ th.stack = [] := by
  have hsz : c.ths.size ≤ j := by
    rcases Nat.lt_or_ge j c.ths.size with h1 | h1
    · simp [h1] at hj
    · exact h1
  have hne : ∀ {i : Nat} {th1 : TTh}, c.ths[i]? = some th1 → j ≠ i := fun h1 hji => by
    subst hji; rw [hj] at h1; cases h1
  obtain ⟨i, lb⟩ := l
  cases lb with
  | thr =>
    rcases h with ⟨h1, -⟩ | (⟨x, f, a, T, ts, e, th0, rt, ws, h1, -, -, -, -, rfl⟩ |
        ⟨x, f, is, a, T, ts, e, th0, d, rt, ws, h1, -, -, -, -, -, rfl⟩) |
        ⟨x, n, a, e, th0, rt, ws, rs, h1, -, -, -, -, -, -, rfl⟩
    · have hji : j ≠ i := by
        rintro rfl
        unfold threadSteps at h1
        split at h1
        · simp at h1
        · rename_i th1 hth1; rw [hj] at hth1; cases hth1
      rw [threadSteps_get_ne h1 hji, hj] at hth; cases hth
    · rw [TermLiveX.spawnCfg_get (lt_of_get h1)] at hth
      split at hth
      · cases hth; exact ⟨_, _, _, _, rfl, rfl⟩
      · split at hth
        · exact absurd (Eq.symm (by assumption)) (hne h1)
        · rw [hj] at hth; cases hth
    · rw [TermLiveX.spawnTI_get (lt_of_get h1)] at hth
      split at hth
      · cases hth; exact ⟨_, _, _, _, rfl, rfl⟩
      · split at hth
        · exact absurd (Eq.symm (by assumption)) (hne h1)
        · rw [hj] at hth; cases hth
    · rcases wake_get (extCfg c i th0 x n e ws rs) i (relView th0.vs) n ws j with h2 | ⟨th1, u, h2, h3⟩
      · rw [h2, extCfg_ths_ne c th0 x n e ws rs (hne h1), hj] at hth; cases hth
      · rw [extCfg_ths_ne c th0 x n e ws rs (hne h1), hj] at h2; cases h2
  | prom =>
    obtain ⟨a, v, w, -, -, -, rfl⟩ := h
    match Nat.decEq j i with
    | isFalse hji => rw [promise_get_ne hji, hj] at hth; cases hth
    | isTrue hji => subst hji; simp [promise, hj] at hth
  | env =>
    obtain ⟨x, a, e, th0, rt, ws, h1, -, -, -, rfl⟩ := spuriousWake_elim h
    rw [extCfg_ths_ne c th0 x .park e ws [] (hne h1), hj] at hth; cases hth

/-- `new_thread_tail` for `machineH` moves (a havoc move creates no thread). -/
theorem new_thread_tailH {c c' : Cfg} {l : Nat × Lbl} (h : mstepH p k arch c l c') {j : Nat} {th : TTh}
    (hj : c.ths[j]? = none) (hth : c'.ths[j]? = some th) :
    ∃ f is a ts, th.term = .tail f is a ts ∧ th.stack = [] := by
  rcases mstepH_cases h with h | ⟨-, hh, -⟩
  · exact new_thread_tail h hj hth
  · obtain ⟨th0, _, h0, -, -, -, ho, -⟩ := hh.stF
    match Nat.decEq j l.1 with
    | isTrue hji => subst hji; rw [hj] at h0; cases h0
    | isFalse hji => rw [ho j hji, hj] at hth; cases hth

end S4Entry

namespace HandlerS4
open CoreLang CoreTerm TermRun TermSpawnStep TermExtStep TermLiveMach TermLiveL3 TermLiveCert HandlerS4 S4Entry
open WeakMem (Arch)

/-- A tail call of `h` by thread `i` at move `n` (any kind of `h`; any calling code, restricted or not; self tails
included). -/
def TailInvokes (p : Prog) {k : Promises.Knobs} {arch : Arch} (r : LRun (machineH p k arch).L) (i : Nat) (h : Decl)
    (n : Nat) : Prop :=
  r.lbl n = some (i, .thr) ∧ TailsDecl (r.cfg n) i h

/-- **(E1) No allocation after a tail entry.** For every tail call of a restricted `h` (in particular a `loop`
function tail-called from unrestricted code, which `Invokes` does not cover) and every window of it, finished or
not: from the state after the invoking move up to and including the window's last state, the invoking thread's
`nalloc` stays the value it had right after the invoking move. A subset of `handler_fuel`'s hypotheses
(`StartCallsOK` is not needed). -/
theorem handler_noalloc_tail {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : TermSound.Res} {c0 : Cfg}
    (O : TermMain.ObligationsFX p k arch (fun c c' => TermSpawnStep.TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0) (hk : k.storeDepRts = true) (h0 : TermMain.InitOK p k arch Init (fun _ => True) c0)
    (hR : RestrictedCoreProg p)
    {h : Decl} (hh : h ∈ p) {f s : Nat} {ro : Bool} {lp : Option Nat} (hkd : h.kind = .restricted f s ro lp)
    (r : LRun (machineH p k arch).L) (hr : (machineH p k arch).Run r) (hs : r.cfg 0 = c0)
    {i n : Nat} (he : TailInvokes p r i h n) (m : Nat) (hin : InsideUntil r i n m) :
    ∃ th0, (r.cfg (n + 1)).ths[i]? = some th0 ∧
      ∀ t, n + 1 ≤ t → t ≤ m → ∃ th, (r.cfg t).ths[i]? = some th ∧ th.nalloc = th0.nalloc := by
  obtain ⟨hl, th, hth, is, a, ts, ht⟩ := he
  obtain ⟨Eg, Tot, H⟩ := S4Run.thInvRE_machine O hk h0 hr hs n
  obtain ⟨S, hre⟩ := H i th hth
  have hmv : mstepE p k arch (r.cfg n) (i, .thr) (r.cfg (n + 1)) :=
    S4Hand.mstepE_of_H (by have := hr n; rw [hl] at this; exact this) hth (by rw [ht]; intro hx; exact hx)
      (by rw [ht]; rintro ⟨_, _, _, _, h, -⟩; cases h)
  have hd : p.find? (·.name == h.name) = some h := by
    obtain ⟨d, hd⟩ : ∃ d, p.find? (·.name == h.name) = some d :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨h, hh, by simp⟩)
    rw [hd, TermSound.find_name_eq hR.1 hh hd]
  obtain ⟨th', d, hget, -, -, hI⟩ := tail_moveN hR hth hre ⟨h, h.name, is, a, ts, ht, hd, f, s, ro, lp, hkd⟩ hmv
  refine ⟨th', hget, nalloc_runN O hk h0 hR hr hs hget (.inl ⟨d, [], hI, by simp⟩) (fun u h1 h2 => ?_)⟩
  rcases Nat.lt_or_ge u (n + 1) with h3 | h3
  · omega
  · have := hin u (by omega) h2
    simp only [OverAt, not_or] at this
    exact Nat.le_of_not_lt this.1

/-- **(E2) No allocation from the start of a thread that starts at a tail call of a restricted `h`** (a spawned
child — `spawn`/`spawnI` start it at `tail f …` with an empty stack — or a start thread whose term is such a tail
call): from that state on, through every window in which the thread does not drop below its starting depth (at depth
0: every window), the thread's `nalloc` stays its starting value. -/
theorem handler_noalloc_start {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : TermSound.Res} {c0 : Cfg}
    (O : TermMain.ObligationsFX p k arch (fun c c' => TermSpawnStep.TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0) (hk : k.storeDepRts = true) (h0 : TermMain.InitOK p k arch Init (fun _ => True) c0)
    (hR : RestrictedCoreProg p)
    {h : Decl} (hh : h ∈ p) {f s : Nat} {ro : Bool} {lp : Option Nat} (hkd : h.kind = .restricted f s ro lp)
    (r : LRun (machineH p k arch).L) (hr : (machineH p k arch).Run r) (hs : r.cfg 0 = c0)
    {j t0 : Nat} {th0 : TTh} (hth0 : (r.cfg t0).ths[j]? = some th0) {is : List String} {a : At} {ts : List Ty}
    (ht0 : th0.term = .tail h.name is a ts) (m : Nat) (hin : StaysFrom r j t0 m) :
    ∀ t, t0 ≤ t → t ≤ m → ∃ th, (r.cfg t).ths[j]? = some th ∧ th.nalloc = th0.nalloc := by
  have hd : p.find? (·.name == h.name) = some h := by
    obtain ⟨d, hd⟩ : ∃ d, p.find? (·.name == h.name) = some d :=
      Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨h, hh, by simp⟩)
    rw [hd, TermSound.find_name_eq hR.1 hh hd]
  exact nalloc_runN O hk h0 hR hr hs hth0 (.inr ⟨rfl, h, h.name, is, a, ts, ht0, hd, f, s, ro, lp, hkd⟩) hin

/-- **(E2) for spawned threads.** A thread created by move `n` (absent at `n`, present at `n + 1`) whose spawn
target is a restricted `h` (its first term is `tail h …`; every new thread starts at a tail call with an empty stack,
`S4Entry.new_thread_tail`): at every later state the thread exists and its `nalloc` is its starting value. No window
condition: the thread starts at depth 0. -/
theorem handler_noalloc_spawn {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : TermSound.Res} {c0 : Cfg}
    (O : TermMain.ObligationsFX p k arch (fun c c' => TermSpawnStep.TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0) (hk : k.storeDepRts = true) (h0 : TermMain.InitOK p k arch Init (fun _ => True) c0)
    (hR : RestrictedCoreProg p)
    {h : Decl} (hh : h ∈ p) {f s : Nat} {ro : Bool} {lp : Option Nat} (hkd : h.kind = .restricted f s ro lp)
    (r : LRun (machineH p k arch).L) (hr : (machineH p k arch).Run r) (hs : r.cfg 0 = c0)
    {j n : Nat} {th1 : TTh} (hn : (r.cfg n).ths[j]? = none) (hth1 : (r.cfg (n + 1)).ths[j]? = some th1)
    {is : List String} {a : At} {ts : List Ty} (ht1 : th1.term = .tail h.name is a ts) :
    ∀ t, n + 1 ≤ t → ∃ th, (r.cfg t).ths[j]? = some th ∧ th.nalloc = th1.nalloc := by
  have hst : th1.stack = [] := by
    cases hl : r.lbl n with
    | none =>
      have hc : r.cfg (n + 1) = r.cfg n := by have := hr n; rw [hl] at this; exact this
      rw [hc, hn] at hth1; cases hth1
    | some l =>
      have hm : mstepH p k arch (r.cfg n) l (r.cfg (n + 1)) := by have := hr n; rw [hl] at this; exact this
      obtain ⟨-, -, -, -, -, h2⟩ := new_thread_tailH hm hn hth1
      exact h2
  intro t ht
  refine handler_noalloc_start O hk h0 hR hh hkd r hr hs hth1 ht1 t (fun u _ _ => ?_) t ht (Nat.le_refl t)
  rw [S4Hand.depthAt_of hth1, hst]
  exact Nat.zero_le _

end HandlerS4

#print axioms S4Entry.stepN
#print axioms S4Entry.nalloc_runN
#print axioms HandlerS4.handler_noalloc_tail
#print axioms HandlerS4.handler_noalloc_start
#print axioms S4Entry.new_thread_tail
#print axioms HandlerS4.handler_noalloc_spawn
