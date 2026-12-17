import WeakCore.TermNoHold

/-!
# TermXFO: the tied typed run with the post-publish provenance only (runAgree)

The thread-step consumers of `RunAgreeT` (`TermPlantF.pubPromOK_of`, `W2Pub.pubWordW_of`) run the
certificate of the stepper's successor from its post-step environment `E'`. Their run carries
`PfrProvO` (the counts at the own cells of `E'` with a frontier, `TermK5O`) but not `PfrProvE`: the
step's fresh cells have no frontier in `E'`, and `PfrProvE`'s ghost would need their post-publish
`bufInit` exclusion. `solo_typedXFO` is `TermNoHold.solo_typedXFP` without the `PfrProvE` half,
from the shared step lemmas `xfz_thread`/`xfz_prom`; `certified_promNotUndefXO` composes
`TermTyped.certified_promNotUndefX` (the value), `TermTyped.certified_promTypedX` (the fulfilling
configuration) and `solo_typedXFO` (the environment there).
-/

namespace TermXFO
variable {Sp : TermRun.Cfg → TermRun.Cfg → Prop}

open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys
  TermStepper TermCert TermFul TermGlob TermTyped TermMain TermInterf TermNoHold
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)

/-- `InvAtXFZ` with the run's post-publish provenance `PfrProvO` from the run start `st`.
It also carries the typed-record invariant `TyOKE` and the freshness bound `RecFresh` at the same environment. -/
def InvAtXFO (Z : AllocLabel → Prop) (p : Prog) (k : Promises.Knobs) (arch : Arch) (i : Nat) (E0 : TEnv)
    (n0 v0 na0 : Nat) (st c : Cfg) (H : AllocLabel → Nat → Ts → Prop := fun _ _ _ => True) (Ea : TEnv := E0) (Eu : TEnv := Ea) : Prop :=
  ∃ th E, c.ths[i]? = some th ∧ Ext E0 E ∧ ThInvE p E th ∧ MemInv (gOf p k arch c i) E (stOf c.mem c.pairs th) ∧
    StoClo E ∧ (gOf p k arch c i).boxFence = true ∧ FrBound E0 n0 v0 E ∧ FrRunA E0 n0 v0 E (stOf c.mem c.pairs th) Ea Eu ∧
    na0 ≤ th.nalloc ∧ FreshRun (gOf p k arch c i) E0 na0 E ∧ TermTyped.IniLoc Z E0 E ∧
    TermTyped.IniHeld H E0 E th.vs.vWr ∧ TermK5O.PfrProvO p k arch i H E0 st c E
    ∧ TyOKE (gOf p k arch c i) E ∧ RecFresh (gOf p k arch c i) i th.nalloc

theorem InvAtXFO.toF {p : Prog} {k : Promises.Knobs} {arch : Arch} {i : Nat} {E0 : TEnv} {Eu Ea : TEnv} {n0 v0 na0 : Nat}
    {st c : Cfg} {Z : AllocLabel → Prop} {H : AllocLabel → Nat → Ts → Prop}
    (h : InvAtXFO Z p k arch i E0 n0 v0 na0 st c H (Ea := Ea) (Eu := Eu)) : InvAtXFZ Z p k arch i E0 n0 v0 na0 c H (Ea := Ea) (Eu := Eu) :=
  let ⟨th, E, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, _, a13, a14⟩ := h
  ⟨th, E, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14⟩

theorem InvAtXFO.toZ {p : Prog} {k : Promises.Knobs} {arch : Arch} {i : Nat} {E0 : TEnv} {Eu Ea : TEnv} {n0 v0 na0 : Nat}
    {st c : Cfg} {Z : AllocLabel → Prop} {H : AllocLabel → Nat → Ts → Prop}
    (h : InvAtXFO Z p k arch i E0 n0 v0 na0 st c H (Ea := Ea) (Eu := Eu)) : InvAtXZ Z p k arch i E0 n0 v0 c H (Ea := Ea) (Eu := Eu) :=
  let ⟨th, E, a1, a2, a3, a4, a5, a6, a7, a8, _, _, a11, a12, _, a13, a14⟩ := h
  ⟨th, E, a1, a2, a3, a4, a5, a6, a7, a8, a11, a12, a13, a14⟩

/-- The start: the invariant's own environment, nothing published (from `InvAtXFP_of`). -/
theorem InvAtXFO_of {p : Prog} {k : Promises.Knobs} {arch : Arch} {i : Nat} {E : TEnv} {c : Cfg} {th : TTh}
    (hth : c.ths[i]? = some th) (hT : ThInvE p E th)
    (hm : MemInv (gOf p k arch c i) E (stOf c.mem c.pairs th)) (hSC : StoClo E)
    (hbo : (gOf p k arch c i).boxFence = true) (hrc : TermTyped.RiniCoh E (stOf c.mem c.pairs th))
    (hfl : ∀ l cl f, E.sto l = some cl → E.pfr l = some f → f ≤ c.mem.size - 1)
    (hTy : TyOKE (gOf p k arch c i) E) (hRc : RecFresh (gOf p k arch c i) i th.nalloc)
    (Z : AllocLabel → Prop := fun _ => False)
    (H : AllocLabel → Nat → Ts → Prop := fun _ _ _ => True) :
    InvAtXFO Z p k arch i E c.mem.size th.vs.vWr th.nalloc c c H :=
  let ⟨th, E, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, _, a14, a15, a16⟩ := InvAtXFP_of hth hT hm hSC hbo hrc hfl hTy hRc Z H
  ⟨th, E, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a14, a15, a16⟩

/-- (certWin-D) `InvAtXFO_of` anchored at any `Ea` with `AnchR` there (the post-step start). -/
theorem InvAtXFO_ofA {p : Prog} {k : Promises.Knobs} {arch : Arch} {i : Nat} {E Eu Ea : TEnv} {c : Cfg} {th : TTh}
    (hth : c.ths[i]? = some th) (hT : ThInvE p E th)
    (hm : MemInv (gOf p k arch c i) E (stOf c.mem c.pairs th)) (hSC : StoClo E)
    (hbo : (gOf p k arch c i).boxFence = true) (hA : AnchR Eu Ea E (stOf c.mem c.pairs th)) (hx : Ea = E ∨ Ext Ea E)
    (hTy : TyOKE (gOf p k arch c i) E) (hRc : RecFresh (gOf p k arch c i) i th.nalloc)
    (Z : AllocLabel → Prop := fun _ => False) (H : AllocLabel → Nat → Ts → Prop := fun _ _ _ => True) :
    InvAtXFO Z p k arch i E c.mem.size th.vs.vWr th.nalloc c c H Ea Eu := by
  obtain ⟨ρ, η, cx, rfl, h⟩ := hT
  exact ⟨th, CE η, hth, Ext_refl (Coh_CE η) (CohR_CE η), ⟨ρ, η, cx, rfl, h⟩, hm, hSC, hbo,
    FrBound_refl _ _ _, frRunA_startA hA hx,
    Nat.le_refl _, (fun l c h0 h => by rw [h0] at h; cases h), TermTyped.IniLoc_refl _ _,
    TermTyped.IniHeld_refl _ _ _, TermK5O.pfrProvO_start _ _ _ _ _ _ _, hTy, hRc⟩

/-- (certWin-D) **The post-step start**: at a thread step `c → c'` (`TCtx`), the S6 witness `E'` (`TOutC`)
is anchored at the pre-step cut `Cut Eg i S` (`AnchR`, `Ext`), from `ThSysAt` at `S` (the cut's typing and
`MemInv`), the scope at `c`, and the stepper's frontier change only at a published label (`PfrG` at
`pf := PubAt th`; a `bufInit` publishes nothing).  Pre-step data only. -/
theorem anchPost [WrIniC] {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop}
    {c0 c c' : Cfg} (hV0 : TermViewInv.ViewInvR p k arch Sp c0) {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db : Nat → Ts → Res} {i : Nat}
    {th : TTh} {r : Memory × List Ts × TTh} {S : AllocLabel → Prop} {η : TEnv}
    {E' : TEnv} {Tot' HP' HS' C F : Res} {cr' db' δ : Ts → Res} {Rf Rs H : Res} {cr2 db2 : Ts → Res}
    (X : TCtxX p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r) (hCE : CE η = Cut Eg i S)
    (Z : TOutC p (gOf p k arch c i) η (stOf c.mem c.pairs th) th r E' Tot' HP' HS' C F cr' db' Rf Rs H cr2 db2 δ)
    (hS : ThSysAt p (gOf p k arch c i) c.mem c.pairs th Eg (Tot i) (HP i) HS (cr i) (db i) S)
    (hPfr : PfrG { gOf p k arch c i with pf := fun l => TermOwnG0Defs.PubAt th l } (CE η) E')
    (hsc : ScopeAt p i c) :
    AnchR (Cut Eg i S) (Cut Eg i S) E' (stOf r.1 r.2.1 r.2.2) ∧ Ext (Cut Eg i S) E' := by
  obtain ⟨hF, hRE, hm', -, -, -, -, -, -, -, -, -, -, -, hWL, -⟩ := Z
  obtain ⟨-, η'', -, -, -, rfl, -⟩ := hRE
  obtain ⟨-, ⟨ρ', η', cx', hCE', hE', hT', htv', hi', -⟩, hm, -⟩ := hS
  have e : CE η' = CE η := hCE'.trans hCE.symm
  have hm0 : MemInv (gOf p k arch c i) (CE η') (stOf c.mem c.pairs th) := by rw [hCE']; exact hm
  rw [← e] at hF hPfr hWL
  have hb : ∀ l, (CE η').sto l ≠ none → (CE η'').pfr l ≠ (CE η').pfr l →
      ∀ x bb ib v e0, th.term ≠ .let_ x (.bufInit bb ib v) e0 := by
    intro l hs hne x bb ib v e0 hterm
    obtain ⟨a, rt, ws, ad, hk, -⟩ := hPfr l hs hne
    rcases hk with ⟨y, e1, hpub⟩ | ⟨r0, pn, tn, e1, hpub⟩ | ⟨y, r0, e1, hpub⟩ <;> (rw [hpub] at hterm; cases hterm)
  -- (Lend) `anchR_post`'s body: its scope/typing premises are unused, so this also covers an alloc move
  have hA : AnchR (CE η') (CE η') (CE η'') (stOf r.1 r.2.1 r.2.2) :=
    anchR_stepA (Ez := noPfr (CE η'))
      (anchR_start hm0 (by rw [hCE']; exact X.inv.riniCoh i th S X.hth)
        (fun l cl f hs hp => by rw [hCE'] at hs hp; exact X.inv.frlt l cl f (cutSto_sub hs) hp))
      hF hm0.2.2.2.1 hm' (fun _ _ h => h) (TermMain.tstep_extA X.hr).mem.size (hWL (noPfr (CE η'))) (fun _ => rfl)
  have hx := ext_post hF hm0.2.2.2.1 fun l hl => by
    rw [hCE']; exact (X.inv.gfresh X.hth r.2.2.nalloc l hl).2.1
  have e2 : CE η' = Cut Eg i S := hCE'
  rw [← e2]; exact ⟨hA, hx⟩

/-- (Dev, R2) **A `bufInit` target cell holds an array**: the buffer handle's value relation
(`use_FInv`, as in `TermB5.bufInit_inv`) places the handle at an array offset of its cell. -/
theorem bufInitOn_atOff {p : Prog} {E0 E : TEnv} {th : TTh} {l : AllocLabel} {cc : Cell}
    (hTE : ThInvE p E th) (hx : Ext E0 E) (hs : E0.sto l = some cc) (hb : BufInitOn th l) :
    ∃ o N U, AtOff cc.ty o (.array (.lit N) U) := by
  obtain ⟨ρ, η, cx, rfl, hE, ⟨hT, -⟩, htv, hi, -, -⟩ := hTE
  obtain ⟨y, bb, ib, v, e, rt, w, ad, g0, hterm, hea, hw, hl⟩ := hb
  have hs' : (CE η).sto l = some cc := hx.2.2.2.2.1 l cc hs
  rw [hterm] at hT
  cases hT with
  | let_ hop _ =>
  cases hop with
  | bufInit hu' hbuf hint heq hlt hu2 hsub _ =>
      obtain ⟨t, u, n, k, jj, c₁, tv, c₂, hu', hbuf, hint, heq, hlt, hu2, hsub⟩ :
          ∃ t u n k jj c₁ tv c₂, cx.use bb = .ok (t, c₁) ∧ bufOf t = some (.own, n, u, k) ∧
            IntIdx c₁ ib jj ∧ EqI c₁ jj k ∧ LtI c₁ k n ∧ c₁.use v = .ok (tv, c₂) ∧ SubS c₂ tv u :=
        ⟨_, _, _, _, _, _, _, _, hu', hbuf, hint, heq, hlt, hu2, hsub⟩
      have ht : t = .refine (.loc .own (.array n u)) (.ini k) := by
        unfold bufOf at hbuf; split at hbuf
        · simp only [Option.some.injEq, Prod.mk.injEq] at hbuf
          obtain ⟨h1, rfl, rfl, rfl⟩ := hbuf; subst h1; rfl
        · simp at hbuf
      subst ht
      obtain ⟨hi1, rb, wsb, hea', hvb, -⟩ := use_FInv hu' hi
      have hKN : ev ρ k < ev ρ n := hlt ρ hi1.1
      rw [hea] at hea'
      simp only [Option.some.injEq, Prod.mk.injEq] at hea'
      obtain ⟨rfl, rfl⟩ := hea'
      simp only [VR] at hvb
      obtain ⟨hv, -⟩ := hvb
      rcases hv with ⟨-, e0, he0⟩ | ⟨ad', c, U, hws, hsto, hat0, hFU, -, -⟩
      · have he0 := Fd_nonmu he0 (fun b => by simp [cl])
        simp only [cl, clI_zero, Ty.array.injEq, Idx.lit.injEq] at he0
        omega
      obtain rfl := Fd_nonmu hFU (fun b => by simp [cl])
      have hwv : w.val = .loc ad' 0 := by simpa using hws
      rw [hw] at hwv
      cases hwv
      rw [hl] at hsto
      have e1 : c = cc := Option.some.inj (hsto.symm.trans hs')
      subst e1
      simp only [cl, clI_zero] at hat0
      exact ⟨_, _, _, hat0⟩

/-- **The tied typed run with the post-publish provenance**: `InvAtXFO` along `Solo` from `c`; the
ghost `zf` covers `Z` and the labels the run has published (`PubZO`), where no `bufInit` follows
(`hZo`). -/
theorem solo_typedXFO {p : Prog} {k : Promises.Knobs} {arch : Arch} {i : Nat} {c : Cfg} {E0 : TEnv} {Eu Ea : TEnv}
    {n0 v0 na0 : Nat} {Z : AllocLabel → Prop} {H : AllocLabel → Nat → Ts → Prop} [ProgRetIall p] [TermA4.ProgCkWC p] [WrIniC] (hP : ProgT p)
    (hsc : ∀ c0, Solo p k arch i c c0 → Certified p k arch c0 i → ScopeAt p i c0) (hvI : TermViewInv.ViewInv c)
    (hwin : ∀ c0, Solo p k arch i c c0 → Certified p k arch c0 i → NoHoldPubA p k arch Eu Ea i c0)
    {st : Cfg} (h0 : InvAtXFO Z p k arch i E0 n0 v0 na0 st c H (Ea := Ea) (Eu := Eu)) (hTA : TermTyped.TidAt i c E0) {c2 : Cfg} (h : Solo p k arch i c c2)
    (hc2 : Certified p k arch c2 i)
    (hrl : ∀ l, E0.rini l ≤ E0.ini l)
    (hZo : ∀ c1 th1 c1' c3 th3 l cl f, TermOwnG0Defs.SoloNP p k arch i l st c1 → c1.ths[i]? = some th1 →
      TermOwnG0Defs.PubAt th1 l → c1' ∈ threadSteps p k arch c1 i → Solo p k arch i c1' c3 →
      Certified p k arch c3 i → c3.ths[i]? = some th3 → E0.sto l = some cl → cl.owner = some E0.tid →
      E0.pfr l = some f → (∃ o N U, AtOff cl.ty o (.array (.lit N) U)) → ¬ BufInitOn th3 l)
    (hPS : PwSkel) (hSub : PwSubS) (hSig : PwSig) (hZr : ∀ c1, Solo p k arch i c c1 → Certified p k arch c1 i →
      ∀ th1, c1.ths[i]? = some th1 → ∀ l, BufInitOn th1 l → ¬ Z l := by exact fun _ _ _ _ _ _ _ h => h)
    (hHr : ∀ c1, Solo p k arch i c c1 → Certified p k arch c1 i → ∀ th1, c1.ths[i]? = some th1 →
      ∀ l o τ, (c1.mem.size ≤ τ ∨ (τ ∈ th1.promises ∧ ∃ m, c1.mem[τ]? = some m ∧ m.loc = ⟨l, o⟩)) → H l o τ := by
      exact fun _ _ _ _ _ _ _ _ _ => trivial) :
    InvAtXFO Z p k arch i E0 n0 v0 na0 st c2 H (Ea := Ea) (Eu := Eu) := by
  refine (run_inv (c1 := c2) (P := fun c0 => Solo p k arch i c c0 ∧ InvAtXFO Z p k arch i E0 n0 v0 na0 st c0 H (Ea := Ea) (Eu := Eu))
    ?_ ?_ ?_ ?_ h (.refl _) ⟨.refl _, h0⟩).2
  · rintro c0 c0' ⟨hc0, th, E, hth, hx, hTE, hm, hSC, hbo, hfb, hfr, hna, hfresh, hIL, hIH, hPO, hTyR, hRcR⟩ hs hrest
    have hc0' : Certified p k arch c0' i := certified_back hrest hc2
    have hcert0 : Certified p k arch c0 i := certified_back (.thread hs hrest) hc2
    obtain ⟨th', E', s, s', hth', hF, -, hvw, hx', hT', hm', hSC', hbo', hfb', hfr', hna', hfresh', hIL', hIH', hTyN, hRcN⟩ :=
      xfz_threadT (W := fun l => TermK5O.PubZO p k arch i E0 st c0 l) (hPS := hPS) (hSub := hSub) (hSig := hSig) hP
        (hsc c0 hc0 hcert0) (TermViewInv.viewInv_solo hvI hc0) (hwin c0 hc0 hcert0) hth hx hTE hm hSC hbo hfb hfr hna hfresh hIL hIH hs hc0'
        (fun l hbi hz => hz.elim (hZr c0 hc0 hcert0 th hth l hbi)
          (TermK5O.pubZO_noBufInit (fun c1 th1 c1' l cl f h1 h2 h3 h4 h5 h6 h7 h8 hb =>
            hZo c1 th1 c1' c0 th l cl f h1 h2 h3 h4 h5 hcert0 hth h6 h7 h8 (bufInitOn_atOff hTE hx h6 hb) hb) l hbi))
        (hHr c0 hc0 hcert0 th hth) hTyR hRcR
    exact ⟨solo_trans hc0 (.thread hs (.refl _)), th', E', hth', hx', hT', hm', hSC', hbo', hfb', hfr', hna',
      hfresh', hIL', hIH', TermK5O.pfrProvO_thread hPO hF hfb hx (fun _ h => .inr h) hs hth hvw (hIH' hrl).2.1, hTyN, hRcN⟩
  · rintro c0 a v w ⟨hc0, th, E, hth, hx, hTE, hm, hSC, hbo, hfb, hfr, hna, hfresh, hIL, hIH, hPO, hTyR, hRcR⟩ hw _
    have hpi := promise_inv (a := a) (v := v) (w := w) hth
    refine ⟨solo_trans hc0 (.prom a v w hw (.refl _)), _, E, hpi.2.1, hx, hTE, ?_, hSC,
      by rw [gOf_promise]; exact hbo, hfb, ?_, hna, by rw [gOf_promise]; exact hfresh, hIL, hIH,
      TermK5O.pfrProvO_prom hPO hw, by rw [gOf_promise]; exact hTyR, by rw [gOf_promise]; exact hRcR⟩
    · rw [gOf_promise, hpi.2.2]
      exact MemInv_promSt hm
    · exact frRunA_prom hth hfr
  · rintro c0 c0' ⟨hc0, th, E, hth, hx, hTE, hm, hSC, hbo, hfb, hfr, hna, hfresh, hIL, hIH, hPO, hTyR, hRcR⟩ hs _
    rcases TermTyped.extSteps_res hs hth with ⟨x1, n1, a1, e1, rt1, ws1, rs1, hterm, hn1, hev1, hrs1, rfl⟩ | ⟨x1, a1, e1, lb, hterm, htl, rfl⟩
    · exact ⟨solo_trans hc0 (.ext hs (.refl _)), _, E, set_self hth, hx, TermTyped.ThInvE_ext hn1 hterm hev1 hrs1 hTE,
        by rw [gOf_ext hs]; exact hm, hSC, by rw [gOf_ext hs]; exact hbo, hfb, hfr, hna, by rw [gOf_ext hs]; exact hfresh, hIL, hIH,
        TermK5O.pfrProvO_ext hPO hs, by rw [gOf_ext hs]; exact hTyR, by rw [gOf_ext hs]; exact hRcR⟩
    · obtain ⟨hbs, hbp⟩ := TermTyped.tidBox_ext hx (TermTyped.tidAt_solo hc0 hTA th hth lb htl)
      exact ⟨solo_trans hc0 (.ext hs (.refl _)), _, E, set_self (tr := c0.trace) hth, hx, TermTyped.ThInvE_cur hterm hbs hbp hTE,
        by rw [gOf_ext hs]; exact hm, hSC, by rw [gOf_ext hs]; exact hbo, hfb, hfr, hna, by rw [gOf_ext hs]; exact hfresh, hIL, hIH,
        TermK5O.pfrProvO_ext hPO hs, by rw [gOf_ext hs]; exact hTyR, by rw [gOf_ext hs]; exact hRcR⟩
  · rintro c0 c0' ⟨hc0, th, E, hth, hx, hTE, hm, hSC, hbo, hfb, hfr, hna, hfresh, hIL, hIH, hPO, hTyR, hRcR⟩ hs hrest
    rcases TermTyped.havoc_typed hth hTE hs with ⟨th', hth', -, -, -, hgH, hstH, hvsH, -, hnaH, -, -, -, -, hTE'⟩ | hAM
    · exact ⟨solo_trans hc0 (.havoc hs (.refl _)), th', E, hth', hx, hTE',
        by (try simp only [hgH, hstH, hvsH, hnaH]); exact hm,
        hSC,
        by (try simp only [hgH, hstH, hvsH, hnaH]); exact hbo,
        hfb,
        by (try simp only [hgH, hstH, hvsH, hnaH]); exact hfr,
        by (try simp only [hgH, hstH, hvsH, hnaH]); exact hna,
        by (try simp only [hgH, hstH, hvsH, hnaH]); exact hfresh,
        hIL,
        by (try simp only [hgH, hstH, hvsH, hnaH]); exact hIH,
        TermK5O.pfrProvO_havoc hPO hs,
        by (try simp only [hgH, hstH, hvsH, hnaH]); exact hTyR,
        by (try simp only [hgH, hstH, hvsH, hnaH]); exact hRcR⟩
    · obtain ⟨th', E', hth', hF, hAR, hwu, hxE, hx', hT', hm', hSC', hbo', hfb', hfr', hTy', hRc', hpf, hini, -⟩ :=
        TermTyped.allocX_core (Z := Z) hth hx hTE hm hSC hbo hfb hfr hTyR hRcR hAM
      refine ⟨solo_trans hc0 (.havoc hs (.refl _)), th', E', hth', hx', hT', hm', hSC', hbo', hfb', hfr',
        Nat.le_trans hna hwu.2.2.1,
        ?_,
        TermTyped.IniLoc_foot hF (fun _ h => h) hfb hIL,
        TermTyped.IniHeld_foot hF hwu.1 hfb (hHr c0 hc0 (certified_back (.havoc hs hrest) hc2) th hth) hIH,
        TermAllocX.pfrProvO_alloc hPO hs hfb hini, hTy', hRc'⟩
      · intro l cl h0l hl
        rw [TermAllocTOut.gOf_alloc hAM i]
        rcases hF.1.2.2.1 l with e | ⟨⟨j, hj1, -, hlj⟩, -⟩
        · rw [e] at hl
          exact hfresh l cl h0l hl
        · exact ⟨j, Nat.le_trans hna hj1, hlj⟩

/-- **A certified thread's promise, with the post-publish provenance at the fulfilling
configuration**: the value is defined (`certified_promNotUndefX`), the fulfilling configuration `c2`
(`certified_promTypedX`), and the environment there from `solo_typedXFO`, where the promise is no
longer outstanding, so `MemInv` types its word. -/
theorem certified_promNotUndefXO {p : Prog} {k : Promises.Knobs} {arch : Arch} {c : Cfg} {i : Nat}
    {E0 : TEnv} {Eu Ea : TEnv} {n0 v0 na0 : Nat} {Z : AllocLabel → Prop} {H : AllocLabel → Nat → Ts → Prop} [ProgRetIall p] [TermA4.ProgCkWC p] [WrIniC]
    (hP : ProgT p)
    (hsc : ∀ c0, Solo p k arch i c c0 → Certified p k arch c0 i → ScopeAt p i c0) (hvI : TermViewInv.ViewInv c)
    (hwin : ∀ c0, Solo p k arch i c c0 → Certified p k arch c0 i → NoHoldPubA p k arch Eu Ea i c0)
    {st : Cfg} (h0 : InvAtXFO Z p k arch i E0 n0 v0 na0 st c H (Ea := Ea) (Eu := Eu)) (hTA : TermTyped.TidAt i c E0) (hc : Certified p k arch c i)
    (hrl : ∀ l, E0.rini l ≤ E0.ini l)
    (hZo : ∀ c1 th1 c1' c3 th3 l cl f, TermOwnG0Defs.SoloNP p k arch i l st c1 → c1.ths[i]? = some th1 →
      TermOwnG0Defs.PubAt th1 l → c1' ∈ threadSteps p k arch c1 i → Solo p k arch i c1' c3 →
      Certified p k arch c3 i → c3.ths[i]? = some th3 → E0.sto l = some cl → cl.owner = some E0.tid →
      E0.pfr l = some f → (∃ o N U, AtOff cl.ty o (.array (.lit N) U)) → ¬ BufInitOn th3 l)
    {t : Ts} {m : Msg} (ht : t ∈ TermFul.promsOf c i) (hm : c.mem[t]? = some m)
    (hPS : PwSkel) (hSub : PwSubS) (hSig : PwSig) (hZr : ∀ c1, Solo p k arch i c c1 → Certified p k arch c1 i →
      ∀ th1, c1.ths[i]? = some th1 → ∀ l, BufInitOn th1 l → ¬ Z l := by exact fun _ _ _ _ _ _ _ h => h)
    (hHr : ∀ c1, Solo p k arch i c c1 → Certified p k arch c1 i → ∀ th1, c1.ths[i]? = some th1 →
      ∀ l o τ, (c1.mem.size ≤ τ ∨ (τ ∈ th1.promises ∧ ∃ m, c1.mem[τ]? = some m ∧ m.loc = ⟨l, o⟩)) → H l o τ := by
      exact fun _ _ _ _ _ _ _ _ _ => trivial) :
    m.val ≠ .undef ∧ ∃ c2 th2 E2, Solo p k arch i c c2 ∧ Certified p k arch c2 i ∧
      c2.ths[i]? = some th2 ∧ Ext E0 E2 ∧ ThInvE p E2 th2 ∧
      MemInv (gOf p k arch c2 i) E2 (stOf c2.mem c2.pairs th2) ∧
      (∀ cl, E0.sto m.loc.label = some cl → WordOK E2 cl.ty m.loc.offset (mw m)) ∧
      FrBound E0 n0 v0 E2 ∧ IniLoc Z E0 E2 ∧ IniHeld H E0 E2 th2.vs.vWr ∧
      TermK5O.PfrProvO p k arch i H E0 st c2 E2 := by
  have hnu := (certified_promNotUndefX hP hsc hvI hwin h0.toZ hTA hc ht hm hPS hSub hSig hZr hHr).1
  obtain ⟨c1, c2, th1, th2, -, -, -, -, h1, -, hc2, -, hth2, -, -, -, -, -, -, -, -, -, -, -, -, hm2, -, hn2, hfs, -⟩ :=
    certified_promTypedX hP hsc hvI hwin h0.toZ hTA hc ht hm hPS hSub hSig hZr hHr
  have h12 : Solo p k arch i c c2 := solo_trans h1 (TermFul.FulStep.solo hfs)
  obtain ⟨th2', E2, hth2', hx2, hT2, hm2i, -, -, hfb2, -, -, -, hIL2, hIH2, hPO2, -, -⟩ :=
    solo_typedXFO hP hsc hvI hwin h0 hTA h12 hc2 hrl hZo hPS hSub hSig hZr hHr
  rw [hth2] at hth2'
  cases hth2'
  refine ⟨hnu, c2, th2, E2, h12, hc2, hth2, hx2, hT2, hm2i, fun cl hcl => ?_, hfb2, hIL2, hIH2, hPO2⟩
  rcases hm2i.1.1 t m cl hn2 hm2 (hx2.2.2.2.2.1 _ _ hcl) with h | h
  · exact absurd h hnu
  · exact h

end TermXFO

#print axioms TermXFO.InvAtXFO.toF
#print axioms TermXFO.InvAtXFO.toZ
#print axioms TermXFO.InvAtXFO_of
#print axioms TermXFO.solo_typedXFO
#print axioms TermXFO.certified_promNotUndefXO
