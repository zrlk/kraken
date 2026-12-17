import WeakCore.TermPtrRtsGLT
import WeakCore.TermBoxPlantSep
import WeakCore.TermAllocStep

/-!
# TermAllocPtrRts (Lend): the staging package across an alloc move

`ptrRtsGL_alloc` / `granuleW_alloc` / `boxPlantSep_alloc`: the alloc-move twins of `ptrRtsGL_thread` (TermPtrRtsGLT),
`granuleW_thread` (TermDBWire) and `boxPlantSep_thread` (TermBoxPlantSep), with the same conclusions, for
`TermMain.sysInv_allocRPW` (its alloc block).  No K-2a (`PtrRtsThreadGL`) and no `ScopeOK`: an alloc thread has no
promise, so no `tmin` exists before or after; its only new binding is an own array reference (no pub-position word); memory
grows only at the move's fresh label, by pointer-free words (`allocRes_noPtr`).  The gate lemmas are `TermPtrRtsGLT`'s and
`TermBoxPlantSep`'s, copied over the bundle `GLA` with names suffixed `A` (generated).
-/

namespace TermPtrRtsK

open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys
  TermMain TermInterf TermPlantF TermPromClos TermCert TermGlob TermTyped TermPtrRts TermGranW TermBal
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)

/-- (Lend) The new messages of an alloc result hold no pointer: each is a number (`allocVals_num`) or `.undef`. -/
theorem allocRes_noPtr {lb n0 i0 : Nat} {mem0 : Memory} {prs : List Ts} {t0 : TTh} {r0 : Memory × List Ts × TTh}
    (h : AllocRes lb n0 i0 mem0 prs t0 r0) :
    ∀ t (msg : Msg), mem0.size ≤ t → r0.1[t]? = some msg → ∀ (a' : Address) (g' : Nat), msg.val ≠ .loc a' g' := by
  obtain ⟨x, nm, a, e, τ, k, us, vals, -, -, -, rfl, hV⟩ := h
  intro t msg ht hm a' g' hv
  simp only [allocBufL, stOf] at hm
  rw [TermMem.fold_get] at hm
  simp only [Nat.not_lt.2 ht, if_false] at hm
  split at hm
  · cases hm
    dsimp only at hv
    have hnum := TermAllocStep.allocVals_num hV
    rcases h' : vals[t - mem0.size]? with _ | w
    · simp [List.getD_eq_getElem?_getD, h'] at hv
    · obtain ⟨q, hq⟩ := hnum w (List.mem_of_getElem? h')
      simp [List.getD_eq_getElem?_getD, h', hq] at hv
  · cases hm

/-- (Lend) An alloc result's thread: one new binding, of an own array reference (no pub-position word), in
front of the old environment; the stack is unchanged. -/
theorem allocRes_env {lb n0 i0 : Nat} {mem0 : Memory} {prs : List Ts} {t0 : TTh} {r0 : Memory × List Ts × TTh}
    (h : AllocRes lb n0 i0 mem0 prs t0 r0) :
    (∃ x T ws, r0.2.2.env = (x, T, ws) :: t0.env ∧ pubWords T ws = []) ∧ r0.2.2.stack = t0.stack := by
  obtain ⟨x, nm, a, e, τ, k, us, vals, -, -, -, rfl, -⟩ := h
  exact ⟨⟨x, _, _, rfl, by first | rfl | simp [pubWords, sNo, mPub] | decide⟩, rfl⟩

/-- The hypotheses of the alloc twins, bundled (internal): `GLT` minus `hK`/`hsc`, plus `hAR`. -/
structure GLA (p : Prog) (k : Promises.Knobs) (arch : Arch) (Sp : Cfg → Cfg → Prop) (Init : Res) (MintOK : Res → Prop) (c0 c c' : Cfg)
    (Eg : GEnv) (Tot HP : Nat → Res) (HS : Res) (cr db : Nat → Ts → Res) (i : Nat) (th : TTh)
    (r : Memory × List Ts × TTh) (S : AllocLabel → Prop) (ρ : Nat → Nat) (η : TEnv) (cx : Cx) (Rf Rs : Res)
    (E' : TEnv) (Tot' HP' HS' C F : Res) (cr' db' δ crS : Ts → Res) : Prop where
  hk : k.storeDepRts = true
  hb1 : AllocGT p k arch Sp Init MintOK c0
  hA : PromAllocF p k arch Sp Init MintOK c0
  X : TCtxX p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r
  Y : EnvAt p Eg i th (Tot i) S ρ η cx Rf Rs
  Z : TOut p (gOf p k arch c i) η (stOf c.mem c.pairs th) th r E' Tot' HP' HS' C F cr' db' Rf Rs (HP i + HS)
    crS (db i) δ
  hS : ThSysAt p (gOf p k arch c i) c.mem c.pairs th Eg (Tot i) (HP i) HS (cr i) (db i) S
  hKS : ∀ t l, crS t (.own l) = cr i t (.own l)
  hm : MemInv (gOf p k arch c i) (CE η) (stOf c.mem c.pairs th)
  hPC : TermPtrKey.PubConsumeC th C
  hPfrP : PfrG { gOf p k arch c i with pf := fun l => TermOwnG0Defs.PubAt th l } (CE η) E'
  hNCE : FootNCE (CE η) E' r
  hG : PtrRtsGL Eg Tot HP c
  hGW : GranuleW Eg.sto c.mem c.pairs
  hLay : ∀ l cl, Eg.sto l = some cl → LayT cl.ty
  hdrf : TermScope.ThScopeI th
  hps : TermScope.ProgScopeOK p = true
  hPT : ProgT p
  hFBP : TermFootBP0.FootBP { gOf p k arch c i with pf := fun l => TermOwnG0Defs.PubAt th l } E' th r
  hRP : RetPw th.σs th.stack cx.ret
  dy : DyFr p annNew (progTgts p) η th.σs th.term
  hBP : BoxPlantSep Eg Tot HP c
  /-- (Lend) The move is an alloc. -/
  hAR : AllocRes c.lbase c.n i c.mem c.pairs th r
  /-- (Dev) A cell the step allocates and publishes (`devNew`) is the stepper's own and carries no
  own key after the step (`SeenOK` of the stepper's witness: the fresh cell is newly seen). -/
  hKz : ∀ l cl, FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc l → E'.sto l = some cl → E'.pfr l ≠ none →
    cl.owner = some i ∧ Tot' (.own l) = 0 ∧ HP' (.own l) = 0

section
variable {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop} {c0 : Cfg}
  {c c' : Cfg} {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db : Nat → Ts → Res} {i : Nat}
  {th : TTh} {r : Memory × List Ts × TTh} {S : AllocLabel → Prop} {ρ : Nat → Nat} {η : TEnv} {cx : Cx}
  {Rf Rs : Res} {E' : TEnv} {Tot' HP' HS' C F : Res} {cr' db' δ crS : Ts → Res}
variable {Sp : TermRun.Cfg → TermRun.Cfg → Prop}


/-! ## Step facts -/

theorem gfreshL_ofA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS)
    {l : AllocLabel} (hf : FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc l) : GFreshL Eg c th l := by
  obtain ⟨q, hq, -, hl⟩ := hf
  rw [hl]
  exact H.X.inv.fresh i th H.X.hth q hq

theorem ceFreshA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS)
    {l : AllocLabel} (hf : FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc l) :
    (CE η).sto l = none ∧ (CE η).box l = none ∧ (CE η).ini l = 0 ∧ (CE η).pfr l = none := by
  obtain ⟨h1, h2, h3, h4, -⟩ := gfreshL_ofA H hf
  rw [H.Y.1]
  refine ⟨?_, h2, h3, h4⟩
  rw [Cut_sto]
  cases e : cutSto Eg i l with
  | none => rfl
  | some cl => rw [cutSto_sub e] at h1; cases h1

theorem footTA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS) :
    Foot (gOf p k arch c i) (CE η) E' (stOf c.mem c.pairs th) (stOf r.1 r.2.1 r.2.2) :=
  ⟨H.Z.1.toP, fun _ hf => ⟨(ceFreshA H hf).1, (ceFreshA H hf).2.1, (ceFreshA H hf).2.2.1, (ceFreshA H hf).2.2.2,
    by obtain ⟨q, -, -, hl⟩ := hf; rw [hl]; exact FreshLP.notDev H.hm.2.2.2.1 q⟩⟩

/-- The key hypothesis of `notFreshA` from a held key at owner `j`. -/
theorem keyOf_updA {Tot HP : Nat → Res} {Tot' HP' : Res} {i j : Nat} {a : AllocLabel} {cl : Cell}
    (ho : cl.owner = some j) (hk : 0 < (upd Tot i Tot' j + upd HP i HP' j) (.own a)) :
    cl.owner = some i → 0 < Tot' (.own a) + HP' (.own a) := fun h => by
  have e : j = i := Option.some.inj (ho.symm.trans h)
  subst e
  rw [upd_self, upd_self] at hk
  simpa only [Res.add_apply] using hk

/-- A cell of `EgT` with a frontier whose own key is held (if the stepper's) is not at one of the step's
fresh labels (a `devNew` cell is the stepper's, with no key, `hKz`). -/
theorem notFreshA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS)
    {a : AllocLabel} {cl : Cell} {f : Ts}
    (hs : (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto a = some cl)
    (hp : (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').pfr a = some f)
    (hk : cl.owner = some i → 0 < Tot' (.own a) + HP' (.own a)) :
    ¬ FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc a := by
  intro hf
  rw [egT_sto_fresh hf] at hs
  have hp' : E'.pfr a = some f := hp
  obtain ⟨ho, h1, h2⟩ := H.hKz a cl hf hs (by rw [hp']; exact Option.some_ne_none _)
  have := hk ho
  omega

theorem stoOldA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS)
    {a : AllocLabel} {cl : Cell} {f : Ts}
    (hs : (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto a = some cl)
    (hp : (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').pfr a = some f)
    (hk : cl.owner = some i → 0 < Tot' (.own a) + HP' (.own a)) : Eg.sto a = some cl :=
  (TermPtrStab.EgT_sto_old (notFreshA H hs hp hk)).symm.trans hs

theorem pfrKeepTA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS) :
    ∀ l f, Eg.pfr l = some f → (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').pfr l = some f :=
  fun _ _ h => gfoot_pfr (gfoot_of H.X H.Y (H.Z.toC _ _ _ _ _)) h

theorem boxKeepTA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS) :
    ∀ l B, Eg.box l = some B → (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').box l = some B := by
  intro l B h
  by_cases hf : FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc l
  · rw [(gfreshL_ofA H hf).2.1] at h; cases h
  · exact (post_box_old hf).trans h

/-- A message below the old size keeps its cell's type in `EgT` (at a fresh label it is an
outstanding promise of `i`, kept across an allocating step: `alloc_noFulfil`, then the promise-keeping step). -/
theorem msgStoKeepA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS)
    {u : Ts} {m : Msg} (hu : u < c.mem.size) (hm : c'.mem[u]? = some m) :
    (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto m.loc.label = Eg.sto m.loc.label := by
  by_cases hF : FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc m.loc.label
  · have hm0 : c.mem[u]? = some m := (tctx_pre H.X u hu).symm.trans hm
    have hin := (gfreshL_ofA H hF).2.2.2.2 u m hm0 rfl
    obtain ⟨-, -, -, hp0, -, -⟩ := allocRes_shape H.hAR
    rw [hp0] at hin; cases hin
  · exact TermPtrStab.EgT_sto_old hF

theorem pfrOldFgnA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS)
    {a : AllocLabel} {cl : Cell} {f : Ts} {j : Nat}
    (hnf : ¬ FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc a) (hs0 : Eg.sto a = some cl)
    (ho : cl.owner = some j) (hji : j ≠ i)
    (hp : (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').pfr a = some f) : Eg.pfr a = some f := by
  rcases (gfoot_of H.X H.Y (H.Z.toC _ _ _ _ _)).2.2.2.2.1 a with e | ⟨-, f', -, -, ⟨cc, hcc, hoc⟩⟩ | ⟨hf, -, -⟩ | ⟨hf, -⟩
  · rw [← e]; exact hp
  · rw [hs0] at hcc; cases hcc
    exact absurd (Option.some.inj (ho.symm.trans hoc)) hji
  · exact absurd hf hnf
  · exact absurd hf hnf

theorem pfrOldOwnA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS)
    {a : AllocLabel} {cl : Cell} {f : Ts}
    (hnf : ¬ FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc a) (hs0 : Eg.sto a = some cl)
    (hp : (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').pfr a = some f)
    (hheld : 0 < (Tot' + HP') (.own a)) : ∃ f0, Eg.pfr a = some f0 := by
  cases e : Eg.pfr a with
  | some f0 => exact ⟨f0, rfl⟩
  | none =>
    exfalso
    have hpub := pfrNew_pub (gfoot_of H.X H.Y (H.Z.toC _ _ _ _ _)) (fun _ => rfl)
      (fun l h1 h2 => H.hPfrP l (by rw [H.Y.1]; exact h1) (by rw [H.Y.1]; exact h2)) hs0 e
      (fun h => by
        have h2 : E'.pfr a = none := h
        have h3 : E'.pfr a = some f := hp
        rw [h2] at h3; cases h3)
    exact TermPtrKey.keyHeld_not_pub_C_contra H.hb1 H.X H.Y H.Z H.hKS H.hPC hnf hheld hpub

/-! ## The alloc step (Lend): no promise, memory grows only at the fresh label -/

/-- `GranuleW` across an alloc move: old messages and pairs are kept (an old message is never at the fresh label: it
would be a promise, and an allocating thread has none); a new message holds no pointer. -/
theorem granuleW_TA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS) :
    GranuleW (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto c'.mem c'.pairs := by
  obtain ⟨hpr, -, -, hp0, hold, -⟩ := allocRes_shape H.hAR
  have hnf : ∀ (q : Nat) (m0 : Msg), c.mem[q]? = some m0 →
      ¬ FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc m0.loc.label := by
    intro q m0 hq hf
    have h1 := (gfreshL_ofA H hf).2.2.2.2 q m0 hq rfl
    rw [hp0] at h1; cases h1
  have hlt : ∀ q (m0 : Msg), c.mem[q]? = some m0 → q < c.mem.size := by
    intro q m0 hq
    rcases Nat.lt_or_ge q c.mem.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hq; cases hq
  have hsto : ∀ (q : Nat) (m0 : Msg), c.mem[q]? = some m0 →
      (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto m0.loc.label = Eg.sto m0.loc.label :=
    fun q m0 hq => TermPtrStab.EgT_sto_old (hnf q m0 hq)
  have hG := H.hGW
  rw [H.X.e1, H.X.e2, hpr]
  refine ⟨fun q hq => ?_, fun q hq v m0 mv h0 hv hl hqv => ?_, fun q hq m0 cl h0 hc => ?_,
    fun v mv cl o hv hc ho hT => ?_⟩
  · obtain ⟨m0, m1, h0, h1, hl⟩ := hG.1 q hq
    exact ⟨m0, m1, (hold q (hlt q m0 h0)).trans h0, (hold (q + 1) (hlt (q + 1) m1 h1)).trans h1, hl⟩
  · obtain ⟨m0', -, h0', -, -⟩ := hG.1 q hq
    have hq0 : c.mem[q]? = some m0 := (hold q (hlt q m0' h0')).symm.trans h0
    rcases Nat.lt_or_ge v c.mem.size with hvl | hvg
    · exact hG.2.1 q hq v m0 mv hq0 ((hold v hvl).symm.trans hv) hl hqv
    · have hf := allocRes_fresh (g := gOf p k arch c i) H.hAR v mv hvg hv
      rw [hl] at hf
      exact absurd hf (hnf q m0 hq0)
  · obtain ⟨m0', -, h0', -, -⟩ := hG.1 q hq
    have hq0 : c.mem[q]? = some m0 := (hold q (hlt q m0' h0')).symm.trans h0
    rw [hsto q m0 hq0] at hc
    exact hG.2.2.1 q hq m0 cl hq0 hc
  · rcases Nat.lt_or_ge v c.mem.size with hvl | hvg
    · have hv0 : c.mem[v]? = some mv := (hold v hvl).symm.trans hv
      rw [hsto v mv hv0] at hc
      exact hG.2.2.2 v mv cl o hv0 hc ho hT
    · exact .inl (allocRes_noPtr H.hAR v mv hvg hv)

/-- `ThLbl` of the allocating thread after the move: the new binding has no pub-position word, the rest is old
(`LblSto` at `Eg`, `Eg`'s frontiers and boxes kept). -/
theorem thLbl_allocA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS) :
    ThLbl (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') r.2.2
      (fun l => TermPtrRts.DevR c l ∨ l < Eg.prog.length) := by
  obtain ⟨⟨x, T, ws, he, hpw⟩, hst⟩ := allocRes_env H.hAR
  obtain ⟨h1, h2⟩ := H.hG.2.1 i th H.X.hth
  refine ⟨?_, fun f hf => envLbl_mono (pfrKeepTA H) (boxKeepTA H) (h2 f (by rw [← hst]; exact hf))⟩
  intro y rt ws1 hm w hw l hn
  rw [he] at hm
  rcases List.mem_cons.1 hm with h' | h'
  · cases h'; rw [hpw] at hw; cases hw
  · exact envLbl_mono (pfrKeepTA H) (boxKeepTA H) h1 y rt ws1 h' w hw l hn

/-! ## K-2a at the stepper -/

/-- (Lend) `kAppA` at an alloc move: no promise, so no `tmin` before or after; `ThLbl` by `thLbl_allocA`;
`GranuleWP` from `granuleW_TA`. -/
theorem kAppA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS)
    (a : AllocLabel) (hP : PtrRtsE Eg.sto (stOf c.mem c.pairs th) th a) (hnp : ¬ TermOwnG0Defs.PubAt th a)
    (hC : ∀ t, tminOf Eg.sto (stOf c.mem c.pairs th) a = some t → MemRtsC Eg.sto t a c.mem c.pairs th.promises)
    (hfa : ∀ l, FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc l → l ≠ a) (hBN : Eg.box a = none)
    (hBD : ¬ (CE η).DevL a) (hBC : ¬ a < (CE η).prog.length)
    (hBS : ∀ t, tminOf Eg.sto (stOf c.mem c.pairs th) a = some t → BoxSep (CE η) t a c.mem) :
    (PtrRtsE (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto (stOf r.1 r.2.1 r.2.2) r.2.2 a ∧
      ∀ t, tminOf Eg.sto (stOf c.mem c.pairs th) a = some t →
        tminOf (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto (stOf r.1 r.2.1 r.2.2) a = some t) ∧
      ThLbl (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') r.2.2 (fun l => TermPtrRts.DevR c l ∨ l < Eg.prog.length) ∧
      (∀ t, tminOf (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto (stOf r.1 r.2.1 r.2.2) a = some t →
        MemRtsC (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto t a r.1 r.2.1 r.2.2.promises) ∧
      GranuleWP (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto r.1 r.2.1 r.2.2.promises := by
  obtain ⟨-, -, hrp, hp0, -, -⟩ := allocRes_shape H.hAR
  have hP' : (stOf r.1 r.2.1 r.2.2).promises = [] := hrp.trans hp0
  have hP0 : (stOf c.mem c.pairs th).promises = [] := hp0
  have hn1 : ∀ (sto : Sto) (s : St), s.promises = [] → tminOf sto s a = none := by
    intro sto s hs; unfold tminOf; rw [hs]; rfl
  have hW := granuleW_TA H
  rw [H.X.e1, H.X.e2] at hW
  refine ⟨⟨fun t ht => ?_, fun t ht => ?_⟩, thLbl_allocA H, fun t ht => ?_, ?_⟩
  · rw [hn1 _ _ hP'] at ht; cases ht
  · rw [hn1 _ _ hP0] at ht; cases ht
  · rw [hn1 _ _ hP'] at ht; cases ht
  · rw [show r.2.2.promises = [] from hP']; exact granuleWP_of _ hW

/-- K-2a at a gated cell of the stepper, and its old `tmin`. -/
theorem ownGateA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS)
    {a : AllocLabel} {cl : Cell} {f : Ts}
    (hs : (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto a = some cl) (ho : cl.owner = some i)
    (hp : (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').pfr a = some f)
    (hk' : 0 < (upd Tot i Tot' i + upd HP i HP' i) (.own a)) :
    ((PtrRtsE (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto (stOf r.1 r.2.1 r.2.2) r.2.2 a ∧
      ∀ t, tminOf Eg.sto (stOf c.mem c.pairs th) a = some t →
        tminOf (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto (stOf r.1 r.2.1 r.2.2) a = some t) ∧
      ThLbl (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') r.2.2 (fun l => TermPtrRts.DevR c l ∨ l < Eg.prog.length) ∧
      (∀ t, tminOf (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto (stOf r.1 r.2.1 r.2.2) a = some t →
        MemRtsC (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto t a r.1 r.2.1 r.2.2.promises) ∧
      GranuleWP (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto r.1 r.2.1 r.2.2.promises) ∧
      ∃ t0, tminOf Eg.sto (stOf c.mem c.pairs th) a = some t0 := by
  have hnf := notFreshA H hs hp (keyOf_updA ho hk')
  have hs0 := stoOldA H hs hp (keyOf_updA ho hk')
  rw [upd_self, upd_self] at hk'
  have hk0 := Nat.lt_of_lt_of_le hk' (TermPtrKey.ownKey_noIncrease_thread_noHS H.hb1 H.X H.Y H.Z H.hKS hnf)
  obtain ⟨f0, hf0⟩ := pfrOldOwnA H hnf hs0 hp hk'
  have hP := ptrRtsE_of_G H.hG.1 H.X.hth hs0 ho hf0 hk0
  have hC : ∀ t, tminOf Eg.sto (stOf c.mem c.pairs th) a = some t →
      MemRtsC Eg.sto t a c.mem c.pairs th.promises := fun t ht =>
    H.hG.2.2.2 i th a cl f0 H.X.hth hs0 ho hf0 hk0 t (by rw [tminG_eq H.X.hth]; exact ht)
  obtain ⟨t0, ht0⟩ := Option.ne_none_iff_exists'.1 (H.hG.2.2.1 i a cl f0 hs0 ho hf0 hk0)
  have hfa : ∀ l, FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc l → l ≠ a := fun l hl he => by
    rw [he] at hl; rw [(gfreshL_ofA H hl).1] at hs0; cases hs0
  have hBS : ∀ t, tminOf Eg.sto (stOf c.mem c.pairs th) a = some t → BoxSep (CE η) t a c.mem := by
    intro t ht l B hB o w hw hN f hf
    rw [H.Y.1, Cut_box] at hB
    rw [H.Y.1, Cut_pfr] at hf
    exact H.hBP l B hB o w hw i th a cl f t H.X.hth hs0 ho hf hk0 (by rw [tminG_eq H.X.hth]; exact ht) hN
  refine ⟨kAppA H a hP (TermPtrKey.keyHeld_not_pub_C_contra H.hb1 H.X H.Y H.Z H.hKS H.hPC hnf hk') hC hfa
    (TermPtrStab.box_none_of_sto H.X.inv.boxSto hs0)
    (fun hd => by have h0 := (H.X.inv.devFree a (by rw [H.Y.1] at hd; exact hd)).1; rw [hs0] at h0; cases h0)
    (fun hc => by have h0 := (H.X.inv.codeFree.2 a (by rw [← H.Y.2.2.1.1]; exact hc)).1; rw [hs0] at h0; cases h0)
    hBS, t0, ?_⟩
  rw [← tminG_eq H.X.hth]; exact ht0

/-! ## The four clauses -/

theorem ptrRtsG_TA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS) :
    PtrRtsG (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') (upd Tot i Tot') (upd HP i HP') c' := by
  intro j thj a cl f hj hs ho hp hk' t ht
  by_cases hji : j = i
  · rw [hji] at hj ho hk' ht
    rw [H.X.e3] at hj
    cases hj
    obtain ⟨⟨⟨hR, -⟩, -⟩, -⟩ := ownGateA H hs ho hp hk'
    rw [tminG_eq H.X.e3, H.X.e1, H.X.e2] at ht
    rw [H.X.e1]
    exact hR t ht
  · have hs0 := stoOldA H hs hp (fun h => absurd (Option.some.inj (ho.symm.trans h)) hji)
    have hq : c.ths[j]? = some thj := (H.X.ho j hji).symm.trans hj
    rw [upd_other _ _ hji, upd_other _ _ hji] at hk'
    have hf0 := pfrOldFgnA H (notFreshA H hs hp (fun h => absurd (Option.some.inj (ho.symm.trans h)) hji)) hs0 ho hji hp
    rw [TermPtrStab.tminG_thread_fgn H.X E' hji] at ht
    obtain ⟨hM, hR⟩ := H.hG.1 j thj a cl f hq hs0 ho hf0 hk' t ht
    refine ⟨fun u m hu hE hnp => ?_, hR⟩
    rw [tminG_eq hq] at ht
    have htl : t < c.mem.size := H.X.inv.plt j thj t hq (tminOf_spec ht).1
    rcases Nat.lt_or_ge u c.mem.size with hlt | hge
    · have hm0 : c.mem[u]? = some m := (tctx_pre H.X u hlt).symm.trans hu
      obtain ⟨⟨ca, hca, h1⟩, h3⟩ := hE
      rw [msgStoKeepA H hlt hu] at hca
      exact hM u m hm0 ⟨⟨ca, hca, h1⟩, h3⟩ hnp
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_le htl hge)

/-- A label no promise of `th` names, `th` does not publish, not fresh in the step, and no box. -/
theorem exists_freeTA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS) :
    ∃ a, ¬ TermOwnG0Defs.PubAt th a ∧
      (∀ u ∈ th.promises, ∀ m, c.mem[u]? = some m → ∀ (a' : Address) (g : Nat), m.val = .loc a' g → a'.label ≠ a) ∧
      (∀ l, FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc l → l ≠ a) ∧ Eg.box a = none ∧ ¬ (CE η).DevL a ∧
        ¬ a < (CE η).prog.length := by
  obtain ⟨N, hN⟩ : ∃ N, N = (th.promises.map fun u => labOf c.mem[u]?).sum := ⟨_, rfl⟩
  have hb : ∀ u ∈ th.promises, ∀ m, c.mem[u]? = some m → ∀ (a' : Address) (g : Nat), m.val = .loc a' g →
      a'.label ≤ N := by
    intro u hu m hm a' g hv
    have h1 : labOf c.mem[u]? = a'.label := by rw [hm]; simp only [labOf, hv]
    rw [hN, ← h1]
    exact le_sum_mem (List.mem_map.2 ⟨u, hu, rfl⟩)
  have hi : i < c.ths.size := lt_of_getq H.X.hth
  have hn : 0 < c.n := Nat.one_pos
  have hcand : ∀ q, N + th.nalloc + r.2.2.nalloc < q →
      (∀ u ∈ th.promises, ∀ m, c.mem[u]? = some m → ∀ (a' : Address) (g : Nat), m.val = .loc a' g →
        a'.label ≠ freshLabel c.lbase c.n i q) ∧
      (∀ l, FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc l → l ≠ freshLabel c.lbase c.n i q) ∧
      Eg.box (freshLabel c.lbase c.n i q) = none ∧ ¬ (CE η).DevL (freshLabel c.lbase c.n i q) ∧
        ¬ freshLabel c.lbase c.n i q < (CE η).prog.length := by
    intro q hq
    have hge : q ≤ freshLabel c.lbase c.n i q := by
      exact Nat.le_trans (Nat.le_add_left q c.lbase) (le_freshLabel c.lbase c.n i q)
    refine ⟨fun u hu m hm a' g hv e => ?_, fun l ⟨j, hj1, hj2, hl⟩ e => ?_,
      (H.X.inv.fresh i th H.X.hth q (by omega)).2.1, FreshLP.notDev H.hm.2.2.2.1 q,
      fun h => by
        have e : (CE η).prog = p := H.Y.2.2.1.1
        rw [e] at h
        have := Nat.le_trans H.X.inv.codeFree.1 (Nat.le_trans (Nat.le_add_right c.lbase q) (le_freshLabel c.lbase c.n i q))
        exact absurd (Nat.lt_of_lt_of_le h this) (Nat.lt_irrefl _)⟩
    · have h5 : freshLabel c.lbase c.n i q ≤ N := e ▸ hb u hu m hm a' g hv
      have h6 := Nat.le_trans hge h5
      omega
    · rw [hl] at e
      have := (TermRun.freshLabel_inj2 e).2
      omega
  obtain ⟨h1a, h1b, h1c, h1d, h1e⟩ := hcand (N + th.nalloc + r.2.2.nalloc + 1) (by omega)
  obtain ⟨h2a, h2b, h2c, h2d, h2e⟩ := hcand (N + th.nalloc + r.2.2.nalloc + 2) (by omega)
  by_cases hp : TermOwnG0Defs.PubAt th (freshLabel c.lbase c.n i (N + th.nalloc + r.2.2.nalloc + 1))
  · refine ⟨_, fun h2 => ?_, h2a, h2b, h2c, h2d, h2e⟩
    have e := (TermRun.freshLabel_inj2 (pubAt_uniq hp h2)).2
    omega
  · exact ⟨_, hp, h1a, h1b, h1c, h1d, h1e⟩

theorem lblSto_TA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS) :
    LblSto (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') c' := by
  obtain ⟨a, hna, hfree, hfa, hBN, hBD, hBC⟩ := exists_freeTA H
  have hnone : tminOf Eg.sto (stOf c.mem c.pairs th) a = none := by
    cases h : tminOf Eg.sto (stOf c.mem c.pairs th) a with
    | none => rfl
    | some t =>
      obtain ⟨ht, m, hm, -, a', g, hv, hl⟩ := tminOf_spec h
      exact absurd hl (hfree t ht m hm a' g hv)
  have hR := kAppA H a (fun t ht => by rw [hnone] at ht; cases ht) hna (fun t ht => by rw [hnone] at ht; cases ht)
    hfa hBN hBD hBC (fun t ht => by rw [hnone] at ht; cases ht)
  have hDR : TermPtrRts.DevR c' = TermPtrRts.DevR c := by
    funext l; simp only [TermPtrRts.DevR, (TermMain.stepA_dev H.X.hc').1, (TermMain.stepA_dev H.X.hc').2]
  unfold LblSto; rw [hDR]
  intro j thj hj
  by_cases hji : j = i
  · rw [hji, H.X.e3] at hj
    cases hj
    exact hR.2.1
  · rw [H.X.ho j hji] at hj
    obtain ⟨he, hst⟩ := H.hG.2.1 j thj hj
    exact ⟨envLbl_mono (pfrKeepTA H) (boxKeepTA H) he,
      fun f hf => envLbl_mono (pfrKeepTA H) (boxKeepTA H) (hst f hf)⟩

theorem gateTmin_TA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS) :
    GateTmin (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') (upd Tot i Tot') (upd HP i HP') c' := by
  intro j a cl f hs ho hp hk'
  by_cases hji : j = i
  · rw [hji] at ho hk' ⊢
    obtain ⟨⟨⟨-, htm⟩, -⟩, t0, ht0⟩ := ownGateA H hs ho hp hk'
    rw [tminG_eq H.X.e3, H.X.e1, H.X.e2, htm t0 ht0]
    exact fun h => by cases h
  · have hs0 := stoOldA H hs hp (fun h => absurd (Option.some.inj (ho.symm.trans h)) hji)
    rw [upd_other _ _ hji, upd_other _ _ hji] at hk'
    rw [TermPtrStab.tminG_thread_fgn H.X E' hji]
    exact H.hG.2.2.1 j a cl f hs0 ho (pfrOldFgnA H (notFreshA H hs hp (fun h => absurd (Option.some.inj (ho.symm.trans h)) hji)) hs0 ho hji hp) hk'

theorem memRtsCG_TA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS) :
    MemRtsCG (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') (upd Tot i Tot') (upd HP i HP') c' := by
  intro j thj a cl f hj hs ho hp hk' t ht
  by_cases hji : j = i
  · rw [hji] at hj ho hk' ht
    rw [H.X.e3] at hj
    cases hj
    obtain ⟨⟨-, -, hC', -⟩, -⟩ := ownGateA H hs ho hp hk'
    rw [tminG_eq H.X.e3, H.X.e1, H.X.e2] at ht
    rw [H.X.e1, H.X.e2]
    exact hC' t ht
  · have hs0 := stoOldA H hs hp (fun h => absurd (Option.some.inj (ho.symm.trans h)) hji)
    have hq : c.ths[j]? = some thj := (H.X.ho j hji).symm.trans hj
    rw [upd_other _ _ hji, upd_other _ _ hji] at hk'
    have hf0 := pfrOldFgnA H (notFreshA H hs hp (fun h => absurd (Option.some.inj (ho.symm.trans h)) hji)) hs0 ho hji hp
    rw [TermPtrStab.tminG_thread_fgn H.X E' hji] at ht
    have hM := H.hG.2.2.2 j thj a cl f hq hs0 ho hf0 hk' t ht
    rw [tminG_eq hq] at ht
    have htl : t < c.mem.size := H.X.inv.plt j thj t hq (tminOf_spec ht).1
    intro u m cl' hu hnp hcl hN hor
    rcases Nat.lt_or_ge u c.mem.size with hlt | hge
    · have hm0 : c.mem[u]? = some m := (tctx_pre H.X u hlt).symm.trans hu
      rw [msgStoKeepA H hlt hu] at hcl
      refine hM u m cl' hm0 hnp hcl hN ?_
      rcases hor with h | ⟨v, m0, hv, hvp, hvm, hl, hcp⟩
      · exact .inl h
      · right
        have hvlt : v < c.mem.size := by
          rw [← hv] at hlt
          exact Nat.lt_of_succ_lt hlt
        refine ⟨v, m0, hv, ?_, (tctx_pre H.X v hvlt).symm.trans hvm, hl, hcp⟩
        rcases tctx_pairs H.X v hvp with h | h
        · exact h
        · exact absurd (Nat.lt_of_le_of_lt h hvlt) (Nat.lt_irrefl _)
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_le htl hge)

/-- A gated cell after a thread step was gated before, with the same frontier and `tmin`. -/
theorem gateBackA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS)
    {j : Nat} {thj : TTh} {a : AllocLabel} {cl : Cell} {f t : Ts} (hj : c'.ths[j]? = some thj)
    (hs : (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto a = some cl) (ho : cl.owner = some j)
    (hp : (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').pfr a = some f)
    (hk' : 0 < (upd Tot i Tot' j + upd HP i HP' j) (.own a))
    (ht : tminG (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') c' j a = some t) :
    ∃ th0, c.ths[j]? = some th0 ∧ Eg.sto a = some cl ∧ Eg.pfr a = some f ∧ 0 < (Tot j + HP j) (.own a) ∧
      tminG Eg c j a = some t := by
  have hs0 := stoOldA H hs hp (keyOf_updA ho hk')
  by_cases hji : j = i
  · rw [hji] at hj ho hk' ht ⊢
    obtain ⟨⟨⟨-, htm⟩, -⟩, t0, ht0⟩ := ownGateA H hs ho hp hk'
    rw [tminG_eq H.X.e3, H.X.e1, H.X.e2, htm t0 ht0] at ht
    cases ht
    have hnf := notFreshA H hs hp (keyOf_updA ho hk')
    rw [upd_self, upd_self] at hk'
    have hk0 := Nat.lt_of_lt_of_le hk' (TermPtrKey.ownKey_noIncrease_thread_noHS H.hb1 H.X H.Y H.Z H.hKS hnf)
    obtain ⟨f0, hf0⟩ := pfrOldOwnA H hnf hs0 hp hk'
    have hff : f0 = f := Option.some.inj ((pfrKeepTA H a f0 hf0).symm.trans hp)
    rw [hff] at hf0
    refine ⟨th, H.X.hth, hs0, hf0, hk0, ?_⟩
    rw [tminG_eq H.X.hth]
    exact ht0
  · have hq : c.ths[j]? = some thj := (H.X.ho j hji).symm.trans hj
    rw [upd_other _ _ hji, upd_other _ _ hji] at hk'
    rw [TermPtrStab.tminG_thread_fgn H.X E' hji] at ht
    exact ⟨thj, hq, hs0, pfrOldFgnA H (notFreshA H hs hp (fun h => absurd (Option.some.inj (ho.symm.trans h)) hji)) hs0 ho hji hp, hk', ht⟩

theorem boxPlantSep_TA
    (H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS)
    (hBP : BoxPlantSep Eg Tot HP c) :
    BoxPlantSep (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') (upd Tot i Tot') (upd HP i HP') c' := by
  intro l B hB o w hw j thj a cl f t hj hs ho hp hk' ht hN
  obtain ⟨th0, hj0, hs0, hp0, hk0, ht0⟩ := gateBackA H hj hs ho hp hk' ht
  have htl : t < c.mem.size := by
    rw [tminG_eq hj0] at ht0
    exact H.X.inv.plt j th0 t hj0 (tminOf_spec ht0).1
  have hpost : (Eg.post (gOf p k arch c i) th.nalloc r.2.2.nalloc E').box l = some B := hB
  by_cases hf : FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc l
  · right
    intro u m hu hl hv
    rcases Nat.lt_or_ge u c.mem.size with hlt | hge
    · have hml : m.loc.label = l := by rw [hl]
      exact absurd (by rw [hml]; exact hf) (oldMsg_not_fresh H.hA H.X H.Y (H.Z.toC _ _ _ _ _) H.hS H.hPfrP hlt hu)
    · exact Nat.le_of_lt (Nat.lt_of_lt_of_le htl hge)
  · rw [post_box_old hf] at hpost
    rcases hBP l B hpost o w hw j th0 a cl f t hj0 hs0 ho hp0 hk0 ht0 hN with h | h
    · exact .inl h
    · right
      intro u m hu hl hv
      rcases Nat.lt_or_ge u c.mem.size with hlt | hge
      · exact h u m ((tctx_pre H.X u hlt).symm.trans hu) hl hv
      · exact Nat.le_of_lt (Nat.lt_of_lt_of_le htl hge)

/-- **`ptrRtsGL_alloc`** (Lend): `ptrRtsGL_thread` for an alloc move (`hAR`; no K-2a, no scope). -/
theorem ptrRtsGL_alloc (hk : k.storeDepRts = true)
    (hb1 : AllocGT p k arch Sp Init MintOK c0) (hA : PromAllocF p k arch Sp Init MintOK c0)
    (X : TCtxX p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r)
    (Y : EnvAt p Eg i th (Tot i) S ρ η cx Rf Rs)
    (Z : TOut p (gOf p k arch c i) η (stOf c.mem c.pairs th) th r E' Tot' HP' HS' C F cr' db' Rf Rs (HP i + HS)
      crS (db i) δ)
    (hS : ThSysAt p (gOf p k arch c i) c.mem c.pairs th Eg (Tot i) (HP i) HS (cr i) (db i) S) (hKS : ∀ t l, crS t (.own l) = cr i t (.own l))
    (hm : MemInv (gOf p k arch c i) (CE η) (stOf c.mem c.pairs th))
    (hPC : TermPtrKey.PubConsumeC th C)
    (hPfrP : PfrG { gOf p k arch c i with pf := fun l => TermOwnG0Defs.PubAt th l } (CE η) E')
    (hNCE : FootNCE (CE η) E' r) (hG : PtrRtsGL Eg Tot HP c) (hGW : GranuleW Eg.sto c.mem c.pairs)
    (hLay : ∀ l cl, Eg.sto l = some cl → LayT cl.ty)
    (hdrf : TermScope.ThScopeI th) (hps : TermScope.ProgScopeOK p = true) (hPT : ProgT p)
    (hFBP : TermFootBP0.FootBP { gOf p k arch c i with pf := fun l => TermOwnG0Defs.PubAt th l } E' th r)
    (hRP : RetPw th.σs th.stack cx.ret) (hDy : DyFr p annNew (progTgts p) η th.σs th.term) (hBP : BoxPlantSep Eg Tot HP c)
    (hAR : AllocRes c.lbase c.n i c.mem c.pairs th r)
    (hKz : ∀ l cl, FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc l → E'.sto l = some cl → E'.pfr l ≠ none →
      cl.owner = some i ∧ Tot' (.own l) = 0 ∧ HP' (.own l) = 0) :
    PtrRtsGL (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') (upd Tot i Tot') (upd HP i HP') c' :=
  have H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS :=
    ⟨hk, hb1, hA, X, Y, Z, hS, hKS, hm, hPC, hPfrP, hNCE, hG, hGW, hLay, hdrf, hps, hPT, hFBP, hRP, hDy, hBP, hAR, hKz⟩
  ⟨ptrRtsG_TA H, lblSto_TA H, gateTmin_TA H, memRtsCG_TA H⟩

/-- **`granuleW_alloc`** (Lend): `granuleW_thread` for an alloc move. -/
theorem granuleW_alloc (hk : k.storeDepRts = true)
    (hb1 : AllocGT p k arch Sp Init MintOK c0) (hA : PromAllocF p k arch Sp Init MintOK c0)
    (X : TCtxX p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r)
    (Y : EnvAt p Eg i th (Tot i) S ρ η cx Rf Rs)
    (Z : TOut p (gOf p k arch c i) η (stOf c.mem c.pairs th) th r E' Tot' HP' HS' C F cr' db' Rf Rs (HP i + HS)
      crS (db i) δ)
    (hS : ThSysAt p (gOf p k arch c i) c.mem c.pairs th Eg (Tot i) (HP i) HS (cr i) (db i) S) (hKS : ∀ t l, crS t (.own l) = cr i t (.own l))
    (hm : MemInv (gOf p k arch c i) (CE η) (stOf c.mem c.pairs th))
    (hPC : TermPtrKey.PubConsumeC th C)
    (hPfrP : PfrG { gOf p k arch c i with pf := fun l => TermOwnG0Defs.PubAt th l } (CE η) E')
    (hNCE : FootNCE (CE η) E' r) (hG : PtrRtsGL Eg Tot HP c) (hGW : GranuleW Eg.sto c.mem c.pairs)
    (hLay : ∀ l cl, Eg.sto l = some cl → LayT cl.ty)
    (hdrf : TermScope.ThScopeI th) (hps : TermScope.ProgScopeOK p = true) (hPT : ProgT p)
    (hFBP : TermFootBP0.FootBP { gOf p k arch c i with pf := fun l => TermOwnG0Defs.PubAt th l } E' th r)
    (hRP : RetPw th.σs th.stack cx.ret) (hDy : DyFr p annNew (progTgts p) η th.σs th.term) (hBP : BoxPlantSep Eg Tot HP c)
    (hAR : AllocRes c.lbase c.n i c.mem c.pairs th r)
    (hKz : ∀ l cl, FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc l → E'.sto l = some cl → E'.pfr l ≠ none →
      cl.owner = some i ∧ Tot' (.own l) = 0 ∧ HP' (.own l) = 0) :
    GranuleW (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c').sto c'.mem c'.pairs :=
  have H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS :=
    ⟨hk, hb1, hA, X, Y, Z, hS, hKS, hm, hPC, hPfrP, hNCE, hG, hGW, hLay, hdrf, hps, hPT, hFBP, hRP, hDy, hBP, hAR, hKz⟩
  granuleW_TA H

/-- **`boxPlantSep_alloc`** (Lend): `boxPlantSep_thread` for an alloc move. -/
theorem boxPlantSep_alloc (hk : k.storeDepRts = true)
    (hb1 : AllocGT p k arch Sp Init MintOK c0) (hA : PromAllocF p k arch Sp Init MintOK c0)
    (X : TCtxX p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r)
    (Y : EnvAt p Eg i th (Tot i) S ρ η cx Rf Rs)
    (Z : TOut p (gOf p k arch c i) η (stOf c.mem c.pairs th) th r E' Tot' HP' HS' C F cr' db' Rf Rs (HP i + HS)
      crS (db i) δ)
    (hS : ThSysAt p (gOf p k arch c i) c.mem c.pairs th Eg (Tot i) (HP i) HS (cr i) (db i) S) (hKS : ∀ t l, crS t (.own l) = cr i t (.own l))
    (hm : MemInv (gOf p k arch c i) (CE η) (stOf c.mem c.pairs th))
    (hPC : TermPtrKey.PubConsumeC th C)
    (hPfrP : PfrG { gOf p k arch c i with pf := fun l => TermOwnG0Defs.PubAt th l } (CE η) E')
    (hNCE : FootNCE (CE η) E' r) (hG : PtrRtsGL Eg Tot HP c) (hGW : GranuleW Eg.sto c.mem c.pairs)
    (hLay : ∀ l cl, Eg.sto l = some cl → LayT cl.ty)
    (hdrf : TermScope.ThScopeI th) (hps : TermScope.ProgScopeOK p = true) (hPT : ProgT p)
    (hFBP : TermFootBP0.FootBP { gOf p k arch c i with pf := fun l => TermOwnG0Defs.PubAt th l } E' th r)
    (hRP : RetPw th.σs th.stack cx.ret) (hDy : DyFr p annNew (progTgts p) η th.σs th.term) (hBP : BoxPlantSep Eg Tot HP c)
    (hAR : AllocRes c.lbase c.n i c.mem c.pairs th r)
    (hKz : ∀ l cl, FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc l → E'.sto l = some cl → E'.pfr l ≠ none →
      cl.owner = some i ∧ Tot' (.own l) = 0 ∧ HP' (.own l) = 0) :
    BoxPlantSep (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') (upd Tot i Tot') (upd HP i HP') c' :=
  have H : GLA p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ crS :=
    ⟨hk, hb1, hA, X, Y, Z, hS, hKS, hm, hPC, hPfrP, hNCE, hG, hGW, hLay, hdrf, hps, hPT, hFBP, hRP, hDy, hBP, hAR, hKz⟩
  boxPlantSep_TA H hBP

end

end TermPtrRtsK

#print axioms TermPtrRtsK.ptrRtsGL_alloc
#print axioms TermPtrRtsK.granuleW_alloc
#print axioms TermPtrRtsK.boxPlantSep_alloc
