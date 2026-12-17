import WeakCore.TermProgressDefs
import WeakCore.ExtArmZ
import WeakCore.TermCertScope
import WeakCore.TermLiveProps
/-!
# TermProgress — per-thread progress on EM0 runs, and its sharpness

On a run from an EM0 start (the premises of the frozen `ExtArmZ.reachable_typed_em0`), every thread that is not
finished-and-promise-free either has a move of its own (`MovesBy`: a certified thread step, a certified promise, a
spawn, an extern step, or a certified device-havoc step) or is stuck for a listed reason (`StuckWhy`): (u) promises out and not
certifiable, or (p) parked with no permit (`progress_main`).  There is no thread maximum, so a promise-free thread at a
spawn site always moves.  A listed reason really blocks the
thread (`stuck_sharp`, machine-only).  Configuration level: `progress_main_cfg`.

The vocabulary (`StuckWhy`, `SpawnBy`, `ExtBy`, `MovesBy`, `movesBy_step`) lives in `TermProgressDefs` (shared with
the liveness system).  The definition and statement texts are the original ones, with the
rename `progress_em0` → `progress_main`, `progress_em0_cfg` →
`progress_main_cfg`; its unused premise `c.final = false` is dropped.  The helper lemmas (`cert_movesBy`, `thr_typed`, `pf_progress`, `site_eval`,
`publish_progress`; also `region_progress`, `intoRgn_progress`) were moved here.

Proof route (STUDY §A):
* promises out: `Certified c i` gives the first move of the certifying solo run (`cert_movesBy`), else (u);
* promise-free, unfinished: at a spawn site `Spawn` (`site_eval`); at an extern site
  the empty certificate (`extCfg_noPromises`); otherwise a thread step (`pf_progress`, with `publish_progress`
  for `publish`), certified by the empty run (`threadStep_promFree`, `tstep_ext`'s promise half).
* sharpness: (u) each move prefixes to a solo run certifying `c`; (p) the park site's term shape and permit.
-/

namespace TermProgress
open CoreLang CoreTerm TermRun TermSpawnStep TermExtStep
open WeakMem (Arch)

/-! ## Machine-level helpers -/

/-- A thread `c.ths[i]? = some th` has `i < c.ths.size`. -/
theorem lt_of_get {c : Cfg} {i : Nat} {th : TTh} (hth : c.ths[i]? = some th) : i < c.ths.size := by
  rcases Nat.lt_or_ge i c.ths.size with h | h
  · exact h
  · simp [Array.getElem?_eq_none h] at hth

/-- (now with thread `i`'s own move) **A certified thread with promises has a
move of its own**: the first move of the certifying solo run. -/
theorem cert_movesBy {p : Prog} {k : Promises.Knobs} {arch : Arch} {c : Cfg} {i : Nat} {th : TTh}
    (hth : c.ths[i]? = some th) (hp : th.promises ≠ []) (hc : Certified p k arch c i)
    (hpk : ¬ ∃ x a e, th.term = .let_ x (.ext .park a) e ∧ th.permit = none) :
    MovesBy p k arch c i := by
  obtain ⟨c1, hso, hnp⟩ := hc
  cases hso with
  | refl => simp [noPromises, hth] at hnp; exact absurd hnp hp
  | thread h1 h2 => exact .inl ⟨_, h1, _, h2, hnp⟩
  | havoc h1 h2 => exact .inr (.inr (.inr (.inr ⟨_, h1, _, h2, hnp⟩)))
  | prom a v w hw h2 => exact .inr (.inl ⟨a, v, w, lt_of_get hth, hw, _, h2, hnp⟩)
  | ext h1 h2 =>
      obtain ⟨th', x, n, a, e, rt, ws, rs, h3, hterm, hN, hev, hrs, rfl⟩ := extSteps_elim h1
      have e1 : th = th' := Option.some.inj (hth.symm.trans h3)
      subst e1
      have hen : ExtEnabled n th := by
        by_cases hn : n = .park
        · subst hn
          cases hpm : th.permit
          · exact absurd ⟨x, a, e, hterm, hpm⟩ hpk
          · exact Or.inr (by rw [hpm]; rfl)
        · exact Or.inl hn
      exact .inr (.inr (.inr (.inl ⟨_, x, n, a, e, th, rt, ws, rs, hth, hterm, fun h => absurd h hN, hen, hev,
        (mem_resultsL _ _ _ _ _).1 hrs, ⟨_, h2, hnp⟩, rfl⟩)))

/-- A thread step of a promise-free thread leaves it promise-free (`tstep_ext`'s promise half). -/
theorem threadStep_promFree {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {i : Nat} {th : TTh}
    (hth : c.ths[i]? = some th) (hnp : th.promises = []) (h : c' ∈ threadSteps p k arch c i) :
    noPromises c' i = true := by
  have hi := lt_of_get hth
  unfold threadSteps at h
  rw [hth] at h
  simp only [List.mem_map] at h
  obtain ⟨⟨mem, pairs, th'⟩, hin, rfl⟩ := h
  have hp' : th'.promises = [] := by
    have hx := (TermLiveProps.tstep_ext _ _ _ _ _ hin).prom
    rcases hq : th'.promises with _ | ⟨t, ts⟩
    · rfl
    · have ht := hx t (by simp [stOf, hq])
      simp [stOf, hnp] at ht
  simp [noPromises, Array.set!, hi, hp']

/-- A `SpawnT` term is a spawn site or an extern site. -/
theorem spawnT_cases {p : Prog} {cx : Cx} {t : Expr} (hT : CoreTyping.Typed p cx t) (h : TermStep.SpawnT t) :
    (∃ x f a T ts e, t = .let_ x (.tcall .spawn f [] a T ts) e) ∨
      (∃ x f is a T ts e, t = .let_ x (.tcall .spawnI f is a T ts) e) ∨ (∃ x n a e, t = .let_ x (.ext n a) e) := by
  unfold TermStep.SpawnT at h
  split at h
  next x t0 f is a T ts e =>
    cases t0 with
    | spawn =>
      cases hT with
      | let_ hop _ =>
        cases hop; rename_i hc
        cases hc
        exact .inl ⟨_, _, _, _, _, _, rfl⟩
    | spawnI => exact .inr (.inl ⟨_, _, _, _, _, _, _, rfl⟩)
  · exact .inr (.inr ⟨_, _, _, _, rfl⟩)
  · exact h.elim

/-! ## Typing helpers -/
section
open CoreTyping TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain

/-- A thread of a `SysInvN` configuration is typed, with its frame invariant. -/
theorem thr_typed {p : Prog} {k : Promises.Knobs} {arch : WeakMem.Arch} {Init : Res} {MintOK : Res → Prop}
    {c : Cfg} {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db : Nat → WeakMem.Ts → Res}
    {i : Nat} {th : TTh} (h : SysInvN p k arch Init MintOK c Eg Tot HP HS cr db) (hth : c.ths[i]? = some th) :
    ∃ ρ η cx, Typed p cx th.term ∧ FInv ρ η th.σs (Resume p th.stack) cx th.env := by
  obtain ⟨S, hS⟩ := h.thr i th hth
  obtain ⟨ρ, η, cx, Rf, Rs, -, -, -, hT, htv, hFI, -⟩ := ThSysAt.env h.clo hS
  have hNI : ∀ c : Cx, TvOK c → noIallV c.ret = true := fun _ h => h.2.2.2.2.2.2.2
  exact ⟨ρ, η, cx, hT.1,
    FInvR_FInv (hNI cx htv) (fun E rd ws R h => ResumeR_Resume hNI th.stack Rs E rd ws R h) hFI⟩

/-- Typing gives the argument words at spawn/ext sites. -/
theorem site_eval {p : Prog} {cx : Cx} {ρ : Nat → Nat} {η : TEnv} {th : TTh} {x : String} {op : Op} {e : Expr}
    (hterm : th.term = .let_ x op e)
    (hT : Typed p cx th.term) (hi : FInv ρ η th.σs (Resume p th.stack) cx th.env) :
    ∀ a, (∃ f T ts, op = .tcall .spawn f [] a T ts) ∨ (∃ f is T ts, op = .tcall .spawnI f is a T ts) ∨ (∃ n, op = .ext n a) →
      ∃ rt ws, evalAt th.env a = some (rt, ws) := by
  intro a ha
  rw [hterm] at hT
  cases hT with
  | let_ hop' _ =>
    rcases ha with ⟨f, T, ts, rfl⟩ | ⟨f, is, T, ts, rfl⟩ | ⟨n, rfl⟩
    · cases hop'; rename_i hop'
      cases hop' with
      | spawn hu =>
        obtain ⟨-, rt, ws, hea, -⟩ := use_FInv hu hi
        exact ⟨rt, ws, hea⟩
    · cases hop'; rename_i hop'
      cases hop' with
      | spawnI _ _ hu =>
        obtain ⟨-, rt, ws, hea, -⟩ := use_FInv hu hi
        exact ⟨rt, ws, hea⟩
    · cases hop' with
      | extPeek hpa =>   -- (devMapO) a peek: the argument evaluates (peek_VR)
        obtain ⟨rt, ws, hea, -⟩ := peek_VR hi.2.1 hpa
        exact ⟨rt, ws, hea⟩
      | ext hu =>
        obtain ⟨-, rt, ws, hea, -⟩ := use_FInv hu hi
        exact ⟨rt, ws, hea⟩

/-- A `publish` has a thread step (no `NoHold` needed for progress). -/
theorem publish_progress {p : Prog} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh}
    {cx : Cx} {ρ : Nat → Nat} {η : TEnv} {x : String} {a : At} {e : Expr}
    (hterm : th.term = .let_ x (.publish a) e)
    (hT : Typed p cx th.term) (hi : FInv ρ η th.σs (Resume p th.stack) cx th.env) :
    tstep g mem pairs th ≠ [] := by
  rw [hterm] at hT
  cases hT with
  | let_ hop _ =>
    cases hop with
    | publish hu =>
      obtain ⟨-, lab, c, pw, μr, ru, hea, hpw, -⟩ := ownPtr_inv hu hi
      simp [tstep, hterm, evalOp, hea, ol]
    | publishBuf hu =>
      obtain ⟨-, μr, nr, ur, ψ, wsb, hea, -⟩ := ownBuf_inv hu hi
      simp [tstep, hterm, evalOp, hea, ol]

/-- A `region` has a thread step (its release fence; no `NoHold` needed for progress). -/
theorem region_progress {p : Prog} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh}
    {cx : Cx} {ρ : Nat → Nat} {η : TEnv} {a : At} {rn pn tn : String} {e : Expr}
    (hterm : th.term = .region a rn pn tn e)
    (hT : Typed p cx th.term) (hi : FInv ρ η th.σs (Resume p th.stack) cx th.env) :
    tstep g mem pairs th ≠ [] := by
  rw [hterm] at hT
  cases hT with
  | region hu _ _ _ _ =>
    obtain ⟨-, lab, c, pw, μr, ru, hea, hpw, -⟩ := ownPtr_inv hu hi
    simp [tstep, hterm, hea]
  | regionBuf hu _ _ _ _ =>
    obtain ⟨-, μr, nr, ur, ψ, wsb, hea, -⟩ := ownBuf_inv hu hi
    simp [tstep, hterm, hea]

/-- An `intoRgn` has a thread step (its release fence; no `NoHold` needed for progress). -/
theorem intoRgn_progress {p : Prog} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh}
    {cx : Cx} {ρ : Nat → Nat} {η : TEnv} {x rn : String} {a : At} {e : Expr}
    (hterm : th.term = .let_ x (.intoRgn rn a) e)
    (hT : Typed p cx th.term) (hi : FInv ρ η th.σs (Resume p th.stack) cx th.env) :
    tstep g mem pairs th ≠ [] := by
  rw [hterm] at hT
  cases hT with
  | let_ hop _ =>
    cases hop with
    | intoRgn _ hu _ _ =>
      obtain ⟨-, lab, c, pw, μr, ru, hea, hpw, -⟩ := ownPtr_inv hu hi
      simp [tstep, hterm, evalOp, hea, ol]
    | intoRgnBuf _ hu _ _ =>
      obtain ⟨-, μr, nr, ur, ψ, wsb, hea, -⟩ := ownBuf_inv hu hi
      simp [tstep, hterm, evalOp, hea, ol]

/-- (now also covering `publish` via `publish_progress`) A promise-free, unfinished
thread of a `SysInvN` configuration in run scope that is not at a spawn/ext site has a thread step. -/
theorem pf_progress {p : Prog} {k : Promises.Knobs} {arch : WeakMem.Arch} {Init : Res} {MintOK : Res → Prop}
    {c : Cfg} {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db : Nat → WeakMem.Ts → Res}
    {i : Nat} {th : TTh} [ProgRetIall p] [TermA4.ProgCkWC p] (hP : ProgT p)
    (h : SysInvN p k arch Init MintOK c Eg Tot HP HS cr db) (hrs : TermScope.RunScopeI c)
    (hth : c.ths[i]? = some th) (hnd : isDone th = false) (hnp : th.promises = [])
    (hns : ¬ SpawnT th.term) :
    threadSteps p k arch c i ≠ [] := by
  obtain ⟨S, hS⟩ := h.thr i th hth
  obtain ⟨ρ, η, cx, Rf, Rs, hCE, htid, hE, hT, htv, hFI, hsum, -, hm, -, -, hRP, hDy⟩ := ThSysAt.env h.clo hS
  have hT' : Typed p cx th.term := hT.1
  have hNI : ∀ c : Cx, TvOK c → noIallV c.ret = true := fun _ h => h.2.2.2.2.2.2.2
  have hi : FInv ρ η th.σs (Resume p th.stack) cx th.env :=
    FInvR_FInv (hNI cx htv) (fun E rd ws R h => ResumeR_Resume hNI th.stack Rs E rd ws R h) hFI
  have hstep : tstep (gOf p k arch c i) c.mem c.pairs th ≠ [] → threadSteps p k arch c i ≠ [] :=
    fun hk => by unfold threadSteps; rw [hth]; simpa using hk
  -- the three fencing shapes step by themselves (`publish_progress`, `region_progress`, `intoRgn_progress`);
  -- the split is on the Bool shape tests (`TermStep.termIsPub`/`termIsRgn`/`termIsInto`)
  cases hpb : TermStep.termIsPub th.term
  case true =>
    obtain ⟨x, a, e, hpub⟩ := (TermStep.termIsPub_iff _).1 hpb
    exact hstep (publish_progress hpub hT' hi)
  cases hrg : TermStep.termIsRgn th.term
  case true =>
    obtain ⟨a, rn, pn, tn, e, ht⟩ := (TermStep.termIsRgn_iff _).1 hrg
    exact hstep (region_progress ht hT' hi)
  cases hin : TermStep.termIsInto th.term
  case true =>
    obtain ⟨x, rn, a, e, ht⟩ := (TermStep.termIsInto_iff _).1 hin
    exact hstep (intoRgn_progress ht hT' hi)
  have hnpub : ¬ ∃ x a e, th.term = .let_ x (.publish a) e := fun h' => by
    rw [(TermStep.termIsPub_iff _).2 h'] at hpb; cases hpb
  have hnrg : ¬ ∃ a rn pn tn e, th.term = .region a rn pn tn e := fun h' => by
    rw [(TermStep.termIsRgn_iff _).2 h'] at hrg; cases hrg
  have hnin : ¬ ∃ x r a e, th.term = .let_ x (.intoRgn r a) e := fun h' => by
    rw [(TermStep.termIsInto_iff _).2 h'] at hin; cases hin
  have hsc := TermCertScope.scopeAt_of (p := p) (i := i) hrs th hth hns ρ η cx hE hT htv hi
  have hn : 0 < (gOf p k arch c i).n := by
    show 0 < c.n
    exact Nat.one_pos
  have hwin : PubWinT (CE η) (stOf c.mem c.pairs th) th :=
    ⟨fun x a e _ _ _ hterm => absurd ⟨x, a, e, hterm⟩ hnpub,
      fun a r pn tn e _ _ _ hterm => absurd ⟨a, r, pn, tn, e, hterm⟩ hnrg,
      fun x r a e _ _ _ hterm => absurd ⟨x, r, a, e, hterm⟩ hnin⟩
  have key := (tstep_footprint (hDy := hDy) (g := gOf p k arch c i) (mem := c.mem) (pairs := c.pairs) hP rfl hn hnd hsc hT hi hE htv
    hm h.bf (Or.inl hnp) hwin hRP pwSkel_ok pwSubS_ok pwSig_ok (by rw [hCE]; exact (h.tyRec hth S).1)).1
  exact hstep key

/-! ### An allocating extern site moves by `HavocStep.alloc` -/

/-- A lendable cell type has accesses and a zero fill of the same width. -/
theorem lendCell_accsZero : ∀ (τ : Ty), τ.lendCellOK = true →
    ∃ us zs, accs τ = some us ∧ zeroWords τ = some zs ∧ zs.length = nWords us := by
  intro τ
  induction τ with
  | fix sg w =>
      intro _
      exact ⟨[.one], [.num 0], by first | rfl | simp [accs], by first | rfl | simp [zeroWords], by first | rfl | simp [nWords, Acc.size]⟩
  | lanes sg w =>
      intro _
      exact ⟨[.one], [.num 0], by first | rfl | simp [accs], by first | rfl | simp [zeroWords], by first | rfl | simp [nWords, Acc.size]⟩
  | prod a b iha ihb =>
      intro hd
      simp only [Ty.lendCellOK, Bool.and_eq_true] at hd
      obtain ⟨ua, za, hua, hza, hla⟩ := iha hd.1
      obtain ⟨ub, zb, hub, hzb, hlb⟩ := ihb hd.2
      exact ⟨ua ++ ub, za ++ zb, by simp [accs, hua, hub], by simp [zeroWords, hza, hzb],
        by rw [List.length_append, nWords_append, hla, hlb]⟩
  | _ => intro hd; simp [Ty.lendCellOK] at hd

/-- The length of `m` copies of a block. -/
theorem prg_flatten_len {α : Type} (zs : List α) : ∀ m : Nat, ((List.replicate m zs).flatten).length = m * zs.length
  | 0 => by simp
  | m + 1 => by
      have ih := prg_flatten_len zs m
      first
        | (rw [List.replicate_succ, List.flatten_cons, List.length_append, ih, Nat.add_mul, Nat.one_mul, Nat.add_comm])
        | (simp only [List.replicate_succ, List.flatten_cons, List.length_append, ih]; rw [Nat.add_mul]; omega)

/-- **An allocating extern site (`lnNew`/`takeBack`) with no promise out has a certified alloc move**: the
zero fill (`lnNew`'s cells; take-back words for `takeBack`, `zero_takeW`), certified by the empty run (the thread
keeps no promise). -/
theorem alloc_movesBy {p : Prog} {k : Promises.Knobs} {arch : Arch} {cx : Cx} {ρ : Nat → Nat} {η : TEnv}
    {c : Cfg} {i : Nat} {th : TTh} {x : String} {n : ExtName} {a : At} {e : Expr}
    (hth : c.ths[i]? = some th) (hterm : th.term = .let_ x (.ext n a) e) (hp : th.promises = [])
    (hal : n.isAlloc = true)
    (hT : Typed p cx th.term) (hi : FInv ρ η th.σs (Resume p th.stack) cx th.env) :
    ∃ c', HavocStep k arch c i c' ∧ Certified p k arch c' i := by
  have hi0 : i < c.ths.size := lt_of_get hth
  have hnm : ∃ d τ kI, n = .lnNew d τ kI ∨ n = .takeBack d τ kI := by
    cases n <;> first | exact ⟨_, _, _, Or.inl rfl⟩ | exact ⟨_, _, _, Or.inr rfl⟩ | simp [ExtName.isAlloc] at hal
  obtain ⟨d, τ, kI, hnm⟩ := hnm
  have hT1 := hT
  rw [hterm] at hT1
  cases hT1 with
  | let_ hop _ =>
    cases hop with
    | extPeek _ hpk _ _ _ =>
      have key : ∀ n : ExtName, n.isPeek = true → n.isAlloc = true → False := by
        intro n; cases n <;> simp [ExtName.isPeek, ExtName.isAlloc]
      exact (key n hpk hal).elim
    | ext hu hok hsub _ =>
      obtain ⟨hi1, rt, ws, hev, hvr1, hl1⟩ := use_FInv hu hi
      have hvr := VR_sub hi1.1 hsub _ _ hvr1
      have hwc : (shp rt).wc ≠ none := by rw [shp_wc]; exact hl1.2.2.1
      have hm : numOf (ws.drop 1) = some (ev ρ kI) := by
        rcases hnm with rfl | rfl <;> exact TermAllocStep.extArg_opqInt hvr hwc
      have hd : τ.lendCellOK = true := by
        rcases hnm with rfl | rfl <;> simpa [ExtName.ok] using hok
      obtain ⟨us, zs, hus, hzs, hlz⟩ := lendCell_accsZero τ hd
      have hlen : ((List.replicate (ev ρ kI) zs).flatten).length = ev ρ kI * nWords us := by
        rw [prg_flatten_len, hlz]
      have hv : (∃ zs', n = .lnNew d τ kI ∧ zeroWords τ = some zs' ∧
            (List.replicate (ev ρ kI) zs).flatten = (List.replicate (ev ρ kI) zs').flatten) ∨
          (n = .takeBack d τ kI ∧ ∀ j, j < ev ρ kI →
            TakeW τ (((((List.replicate (ev ρ kI) zs).flatten).map cst).drop (j * nWords us)).take (nWords us))) := by
        rcases hnm with h | h
        · exact .inl ⟨zs, h, hzs, rfl⟩
        · refine .inr ⟨h, fun j hj => ?_⟩
          have hT0 := TermAllocStep.zero_takeW τ zs hd hzs
          have hs := TermAllocStep.slice_replicate (zs.map cst) (ev ρ kI) j hj
          rw [List.length_map, hlz] at hs
          rw [List.map_flatten, List.map_replicate, hs]
          exact hT0
      refine ⟨_, .alloc hth hterm hp hev hm hd hus hlen hv, _, .refl _, ?_⟩
      have hpr := (TermAllocStep.allocBufL_grows (freshLabel c.lbase c.n i th.nalloc) (ev ρ kI * nWords us)
        ((List.replicate (ev ρ kI) zs).flatten) (stOf c.mem c.pairs th)).2.1
      have hsp : (stOf c.mem c.pairs th).promises = [] := hp
      first
        | simp [noPromises, Array.set!, hi0, withS, hpr, hsp]
        | simp [noPromises, Array.set!, hi0, withS, allocBufL, stOf, hp]

end

/-! ## Progress -/

/-- (M1) Every extern call admits some result list (`resultsL` is never empty; `devChoice w`: the value 0).
Except an allocating one (`lnNew`/`takeBack`: `resultsL` is `[]`, no extern step; its move is `HavocStep.alloc`,
`alloc_movesBy`), hence `hna`. -/
theorem exists_admits (n : ExtName) (hna : n.isAlloc = false) (i : Nat) (ws : List Word) (tr : List Event) :
    ∃ rs, n.Admits i ws tr rs := by
  have hne : n.resultsL i ws tr ≠ [] := by
    cases n <;> (try simp [CoreTerm.ExtName.isAlloc] at hna) <;>
      rcases ws with _ | ⟨w1, _ | ⟨w2, _ | ⟨w3, _ | ⟨w4, ws⟩⟩⟩⟩ <;>
      simp [CoreTerm.ExtName.resultsL, List.range_eq_nil]
  obtain ⟨rs, hrs⟩ := List.exists_mem_of_ne_nil _ hne
  exact ⟨rs, (mem_resultsL _ _ _ _ _).1 hrs⟩

/-- **Progress (progress half).** On an EM0 run, every thread that is not finished-and-promise-free can move,
or is stuck for a listed reason. -/
theorem progress_main {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : TermSound.Res} {c0 : Cfg}
    (O : TermMain.ObligationsFX p k arch (fun c c' => TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0) (hk : k.storeDepRts = true) (h0 : TermMain.InitOK p k arch Init (fun _ => True) c0)
    {c : Cfg} (hr : StepsE p k arch c0 c) :
    ∀ i th, c.ths[i]? = some th → ¬ (isDone th = true ∧ th.promises = []) →
      MovesBy p k arch c i ∨ StuckWhy p k arch c i th := by
  intro i th hth hnf
  by_cases hpk : ∃ x a e, th.term = .let_ x (.ext .park a) e ∧ th.permit = none
  · -- (D4) parked without a permit: a certified promise is a move; otherwise the thread is parked
    obtain ⟨x, a, e, hterm, hpm⟩ := hpk
    by_cases hpr : ∃ a v w, w < c.mem.size ∧ Certified p k arch (promise c i a v w) i
    · obtain ⟨a', v, w, hw, hc⟩ := hpr
      exact .inl (.inr (.inl ⟨a', v, w, lt_of_get hth, hw, hc⟩))
    · exact .inr (.parked ⟨x, a, e, hterm⟩ hpm (fun a' v w hw hc => hpr ⟨a', v, w, hw, hc⟩))
  by_cases hp : th.promises = []
  · obtain ⟨Eg, Tot, HP, HS, cr, db, hN, -⟩ := ExtArmZ.machine_tokens_main_em0 O hk h0 hr
    have hnd : isDone th = false := by
      cases hd : isDone th
      · rfl
      · exact absurd ⟨hd, hp⟩ hnf
    by_cases hs : TermStep.SpawnT th.term
    · obtain ⟨ρ, η, cx, hT, hi⟩ := thr_typed hN hth
      rcases spawnT_cases hT hs with ⟨x, f, a, T, ts, e, hterm⟩ | ⟨x, f, is, a, T, ts, e, hterm⟩ | ⟨x, n, a, e, hterm⟩
      · obtain ⟨rt, ws, hev⟩ := site_eval hterm hT hi a (.inl ⟨f, T, ts, rfl⟩)
        exact .inl (.inr (.inr (.inl ⟨_, .inl ⟨x, f, a, T, ts, e, th, rt, ws, hth, hterm, hp, hev, rfl⟩⟩)))
      · obtain ⟨rt, ws, hev⟩ := site_eval hterm hT hi a (.inr (.inl ⟨f, is, T, ts, rfl⟩))
        have hfd : ∃ d, p.find? (·.name == f) = some d := by
          have hT1 := hT
          rw [hterm] at hT1
          cases hT1 with
          | let_ hop1 _ =>
            cases hop1; rename_i hop1
            cases hop1 with
            | spawnI hd => exact ⟨_, TermSound.find_ok hd⟩
        obtain ⟨d, hd⟩ := hfd
        exact .inl (.inr (.inr (.inl ⟨_, .inr ⟨x, f, is, a, T, ts, e, th, d, rt, ws, hth, hterm, hp, hd, hev, rfl⟩⟩)))
      · obtain ⟨rt, ws, hev⟩ := site_eval hterm hT hi a (.inr (.inr ⟨n, rfl⟩))
        have hen : ExtEnabled n th := by
          by_cases hn : n = .park
          · subst hn
            cases hpm : th.permit
            · exact absurd ⟨x, a, e, hterm, hpm⟩ hpk
            · exact Or.inr (by rw [hpm]; rfl)
          · exact Or.inl hn
        -- an allocating extern moves by `HavocStep.alloc` (MovesBy's 5th disjunct)
        by_cases hal : n.isAlloc = true
        · exact .inl (.inr (.inr (.inr (.inr (alloc_movesBy hth hterm hp hal hT hi)))))
        obtain ⟨rs, hadm⟩ := exists_admits n (by simpa using hal) i ws c.trace
        exact .inl (.inr (.inr (.inr (.inl ⟨_, x, n, a, e, th, rt, ws, rs, hth, hterm, fun _ => hp, hen, hev, hadm,
          ⟨_, .refl _, by rw [extCfg_noPromises hth, hp]; rfl⟩, rfl⟩))))
    · have hPSc : TermScope.ProgScopeOK p = true := TermScope.ProgScopeOKW.scope O.progScope
      haveI : TermTv.ProgRetIall p :=
        ⟨fun _ hd => TermScope.noIallV_of_drf1L _ (TermScope.drf1L_of_drf1 _ (TermScope.ProgScopeOK.decl hPSc hd).2.1), O.dyClean⟩
      have hrs : TermScope.RunScopeI c :=
        TermScope.runDRFR_of hPSc (ExtArmZ.spLeafArms_em0 hPSc).runDRF O.runDRF0 hr
      haveI : TermA4.ProgCkWC p := ⟨TermA4.progCkW_of_scopeW O.progScope, O.dyClean⟩
      have hne := pf_progress O.typed hN hrs hth hnd hp hs
      obtain ⟨c', hc'⟩ := List.exists_mem_of_ne_nil _ hne
      exact .inl (.inl ⟨c', hc', c', .refl _, threadStep_promFree hth hp hc'⟩)
  · by_cases hc : Certified p k arch c i
    · exact .inl (cert_movesBy hth hp hc hpk)
    · exact .inr (.uncert hp hc)

/-- **Progress (sharpness).** A listed reason really blocks the thread. Machine-only (no typing). -/
theorem stuck_sharp {p : Prog} {k : Promises.Knobs} {arch : Arch} {c : Cfg} {i : Nat} {th : TTh}
    (hth : c.ths[i]? = some th) (h : StuckWhy p k arch c i th) : ¬ MovesBy p k arch c i := by
  intro hm
  cases h with
  | uncert hp hnc =>
    apply hnc
    rcases hm with ⟨c', h1, c'', h2, h3⟩ | ⟨a, v, w, -, hw, c'', h2, h3⟩ |
      ⟨c', ⟨x, f, a, T, ts, e, th', rt, ws, h1, -, h3, -⟩ | ⟨x, f, is, a, T, ts, e, th', d, rt, ws, h1, -, h3, -⟩⟩ |
      ⟨c', x, n, a, e, th', rt, ws, rs, h1, h2, h3, -, h4, hadm, ⟨c'', h5, h6⟩, -⟩ | ⟨c', hh, c'', h2, h3⟩
    · exact ⟨c'', .thread h1 h2, h3⟩
    · exact ⟨c'', .prom a v w hw h2, h3⟩
    · rw [hth] at h1; cases h1; exact absurd h3 hp
    · rw [hth] at h1; cases h1; exact absurd h3 hp
    · rw [hth] at h1; cases h1
      have hN : ¬ ExtNeedsNoProm n th := fun hn => hp (h3 hn)
      have hmem : extCfg c i th x n e ws rs ∈ extSteps c i := extSteps_intro hth h2 hN h4 ((mem_resultsL _ _ _ _ _).2 hadm)
      exact ⟨c'', .ext hmem h5, h6⟩
    · exact ⟨c'', .havoc hh h2, h3⟩
  | parked hs hpm hnc =>
    obtain ⟨x, a, e, hterm⟩ := hs
    rcases hm with ⟨c', h1, -⟩ | ⟨a', v, w, -, hw, hc⟩ |
      ⟨c', ⟨x', f', a'', T', ts', e', th', rt, ws, h1, h2, -⟩ | ⟨x', f', is0, a'', T', ts', e', th', d0, rt, ws, h1, h2, -⟩⟩ |
      ⟨c', x', n, a'', e', th', rt, ws, rs, h1, h2, -, hen, -⟩ | ⟨c', hh, -⟩
    · unfold threadSteps at h1
      rw [hth] at h1
      simp only [List.mem_map] at h1
      obtain ⟨r, hr, -⟩ := h1
      exact TermStep.not_spawnT_of_mem hr (by rw [hterm]; trivial)
    · exact hnc a' v w hw hc
    · rw [hth] at h1; cases h1; rw [hterm] at h2; cases h2
    · rw [hth] at h1; cases h1; rw [hterm] at h2; cases h2
    · rw [hth] at h1; cases h1; rw [hterm] at h2; cases h2
      rcases hen with hen | hen
      · exact hen rfl
      · rw [hpm] at hen; cases hen
    · cases hh with
      | load h1 h2 => rw [hth] at h1; cases h1; rw [hterm] at h2; cases h2
      | casEq h1 h2 => rw [hth] at h1; cases h1; rw [hterm] at h2; cases h2
      | casNe h1 h2 => rw [hth] at h1; cases h1; rw [hterm] at h2; cases h2
      | fetch h1 h2 => rw [hth] at h1; cases h1; rw [hterm] at h2; cases h2
      | alloc h1 h2 _ _ _ _ _ _ h9 =>   -- (Lend) `.ext` matches `.park`; the alloc kind refutes it
        rw [hth] at h1; cases h1; rw [hterm] at h2; cases h2
        rcases h9 with ⟨_, h, -⟩ | ⟨h, -⟩ <;> cases h

/-- **Progress (configuration level).** A reachable configuration (final or not) has a machine move, or every
unfinished thread is stuck for a listed reason. -/
theorem progress_main_cfg {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : TermSound.Res} {c0 : Cfg}
    (O : TermMain.ObligationsFX p k arch (fun c c' => TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0) (hk : k.storeDepRts = true) (h0 : TermMain.InitOK p k arch Init (fun _ => True) c0)
    {c : Cfg} (hr : StepsE p k arch c0 c) :
    (∃ c', Step p k arch c c' ∨ TrustedStep p k arch c c' ∨ Ext p k arch c c') ∨
    ∀ i th, c.ths[i]? = some th → ¬ (isDone th = true ∧ th.promises = []) → StuckWhy p k arch c i th := by
  rcases Classical.em (∃ i, MovesBy p k arch c i) with ⟨i, hi⟩ | hno
  · exact .inl (movesBy_step hi)
  · refine .inr fun i th hth hnd => ?_
    rcases progress_main O hk h0 hr i th hth hnd with hm | hs
    · exact absurd ⟨i, hm⟩ hno
    · exact hs

end TermProgress
#print axioms TermProgress.lt_of_get
#print axioms TermProgress.cert_movesBy
#print axioms TermProgress.threadStep_promFree
#print axioms TermProgress.spawnT_cases
#print axioms TermProgress.thr_typed
#print axioms TermProgress.site_eval
#print axioms TermProgress.publish_progress
#print axioms TermProgress.pf_progress
#print axioms TermProgress.progress_main
#print axioms TermProgress.stuck_sharp
#print axioms TermProgress.progress_main_cfg
