import WeakCore.TermHtgG
import WeakCore.TermPoolFgnCov
/-! (namespace TermGuardA) the foreign cover `fgnCovG` at the guard `WinGA`, side
premise `OwnCohNoProm`.  Instance of `TermPoolFgnCov.fgnCovG_of`: `GBack WinGA` (`winG_or_lost2` + `winA_back`), the
upgraded pre-cover `HWbRUpG WinGA` (the `WinGA` pre cover's list; a lost unit is `FreeP` or meets `WinGA` before), drop
items at the union mask `kfOf || kfA` (`dn_items` + `dn_itemsA`), the deposit (`hcovD_unitO` at the `WinG`
disjunct, `hentA` at the `AffAt ∧ WinA` one), and the gap-2 support (`suppAt_anyGuard`). -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain
  TermInterf TermStepper TermPool TermOverCrW TermPoolStaging TermPoolFgnCov
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- `WinGA` transports back along a foreign step of an idle owner (`winG_or_lost2` at the window disjunct,
`winA_back` at the (A) one). -/
theorem gBack_GA : TermFreeQW.GBack WinGA := fun hpre hpr hvs hfpf hV hV' h => by
  unfold WinGA at h ⊢
  rcases h with hw | ⟨haf, hwa⟩
  · exact (TermFreeQW.winG_or_lost2 hpre hpr hvs hfpf hV hV' hw).imp_left Or.inl
  · exact .inl (.inr ⟨haf, winA_back hpre hpr hvs hwa⟩)

#print axioms gBack_GA

/-- A slot-count bound at an array cell is decided (constructively: cases on the store, the cell type and
its element layout, then `Nat.lt_or_ge`). -/
theorem iniBound_dec (E : TEnv) (a : Address) (n : Nat) :
    (∀ c N e us, E.sto a.label = some c → c.ty = .array (.lit N) e → accs e = some us →
      a.offset < n * nWords us) ∨
    ¬ (∀ c N e us, E.sto a.label = some c → c.ty = .array (.lit N) e → accs e = some us →
      a.offset < n * nWords us) := by
  cases hs : E.sto a.label with
  | none => exact .inl fun c N e us h => by cases h
  | some c =>
    cases ht : c.ty
    all_goals try (refine .inl fun c' N' e' us' h1 h2 _ => ?_; cases h1; rw [ht] at h2; cases h2; done)
    rename_i i0 e
    cases i0
    all_goals try (refine .inl fun c' N' e' us' h1 h2 _ => ?_; cases h1; rw [ht] at h2; cases h2; done)
    rename_i N
    cases hu : accs e with
    | none =>
      refine .inl fun c' N' e' us' h1 h2 h3 => ?_
      cases h1; rw [ht] at h2; cases h2; rw [hu] at h3; cases h3
    | some us =>
      rcases Nat.lt_or_ge a.offset (n * nWords us) with h | h
      · refine .inl fun c' N' e' us' h1 h2 h3 => ?_
        cases h1; rw [ht] at h2; cases h2; rw [hu] at h3; cases h3; exact h
      · exact .inr fun H => Nat.not_lt.2 h (H c N e us rfl ht hu)

/-- `PredU` is decided constructively (`hentA`'s `hqd`): cases on the frontier and `iniBound_dec` at `ini`
and at the real count `rc`. -/
theorem predU_dec (E : TEnv) (a : Address) : PredU E a ∨ ¬ PredU E a := by
  unfold PredU IniW IniWr
  cases hp : E.pfr a.label with
  | none => exact .inr fun h => h.1 rfl
  | some f =>
    rcases iniBound_dec E a (E.ini a.label) with h1 | h1
    · rcases iniBound_dec E a (E.rc a.label) with h2 | h2
      · exact .inr fun h => h.2.2 h2
      · exact .inl ⟨by simp, h1, h2⟩
    · exact .inr fun h => h1 h.2.1

#print axioms predU_dec

/-- A property of drop items blind to the mask holds at any mask. -/
theorem dnOf_mask {l : AllocLabel} {tg : TermPiece.GdE → Option Ts} {Gd : List TermPiece.GdE}
    {K1 K2 : TermPiece.GdE → Nat → Bool} {P : Ts × Nat × Ty × List Word × Res × (Nat → Bool) → Prop}
    (hP : ∀ a b S ws R k1 k2, P (a, b, S, ws, R, k1) → P (a, b, S, ws, R, k2))
    (h : ∀ y ∈ dnOf l tg K1 Gd, P y) : ∀ y ∈ dnOf l tg K2 Gd, P y := by
  intro y hy
  obtain ⟨g, hg, hgl, t, ht, rfl⟩ := mem_dnOf.1 hy
  exact hP _ _ _ _ _ (K1 g) _ (h _ (mem_dnOf.2 ⟨g, hg, hgl, t, ht, rfl⟩))

/-- A property of drop items closed under mask union holds at the union mask. -/
theorem dnOf_or {l : AllocLabel} {tg : TermPiece.GdE → Option Ts} {Gd : List TermPiece.GdE}
    {K1 K2 : TermPiece.GdE → Nat → Bool} {P : Ts × Nat × Ty × List Word × Res × (Nat → Bool) → Prop}
    (hP : ∀ a b S ws R k1 k2, P (a, b, S, ws, R, k1) → P (a, b, S, ws, R, k2) →
      P (a, b, S, ws, R, fun i => k1 i || k2 i))
    (h1 : ∀ y ∈ dnOf l tg K1 Gd, P y) (h2 : ∀ y ∈ dnOf l tg K2 Gd, P y) :
    ∀ y ∈ dnOf l tg (fun g i => K1 g i || K2 g i) Gd, P y := by
  intro y hy
  obtain ⟨g, hg, hgl, t, ht, rfl⟩ := mem_dnOf.1 hy
  exact hP _ _ _ _ _ _ _ (h1 _ (mem_dnOf.2 ⟨g, hg, hgl, t, ht, rfl⟩)) (h2 _ (mem_dnOf.2 ⟨g, hg, hgl, t, ht, rfl⟩))

/-- A covering drop item at a mask covers at any larger mask. -/
theorem dnOf_bit {l : AllocLabel} {tg : TermPiece.GdE → Option Ts} {Gd : List TermPiece.GdE}
    {K1 K2 : TermPiece.GdE → Nat → Bool} {o : Nat} (hK : ∀ g i, K1 g i = true → K2 g i = true)
    (h : ∃ y ∈ dnOf l tg K1 Gd, ∃ usS i, accs y.2.2.1 = some usS ∧ y.2.1 ≤ o ∧ InAcc usS i (o - y.2.1) ∧
      y.2.2.2.2.2 i = true) :
    ∃ y ∈ dnOf l tg K2 Gd, ∃ usS i, accs y.2.2.1 = some usS ∧ y.2.1 ≤ o ∧ InAcc usS i (o - y.2.1) ∧
      y.2.2.2.2.2 i = true := by
  obtain ⟨y, hy, usS, i, h1, h2, h3, h4⟩ := h
  obtain ⟨g, hg, hgl, t, ht, rfl⟩ := mem_dnOf.1 hy
  exact ⟨_, mem_dnOf.2 ⟨g, hg, hgl, t, ht, rfl⟩, usS, i, h1, h2, h3, hK g i h4⟩

/-- `CrItemQ` at two masks gives it at their union. -/
theorem crItemQ_or {E : TEnv} {s : St} {cr : Ts → Res} {l : AllocLabel} {cl : Cell} {a : Ts} {b : Nat} {S : Ty}
    {ws : List Word} {R : Res} {k1 k2 : Nat → Bool}
    (h1 : TermOverCr.CrItemQ E s cr l cl (a, b, S, ws, R, k1))
    (h2 : TermOverCr.CrItemQ E s cr l cl (a, b, S, ws, R, k2)) :
    TermOverCr.CrItemQ E s cr l cl (a, b, S, ws, R, fun i => k1 i || k2 i) := by
  obtain ⟨mh, usS, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h1
  obtain ⟨-, usS', -, -, -, -, -, -, b7, -, -, -, -, -, b13⟩ := h2
  have e : usS' = usS := Option.some.inj (b7.symm.trans a7)
  subst e
  refine ⟨mh, usS', a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, fun i o w tw' hk => ?_⟩
  rcases Bool.or_eq_true_iff.1 hk with h | h
  · exact a13 i o w tw' h
  · exact b13 i o w tw' h

/-- The window-safety of an item's bits at two masks gives it at their union. -/
theorem wa_or {s : St} {l : AllocLabel} {a : Ts} {b : Nat} {S : Ty} {ws : List Word} {R : Res}
    {k1 k2 : Nat → Bool}
    (h1 : ∀ usS i o, accs S = some usS → k1 i = true → InAcc usS i o → ∃ t0, TermPlant.LowOwn s ⟨l, b + o⟩ t0)
    (h2 : ∀ usS i o, accs S = some usS → k2 i = true → InAcc usS i o → ∃ t0, TermPlant.LowOwn s ⟨l, b + o⟩ t0) :
    ∀ usS i o, accs (a, b, S, ws, R, fun i => k1 i || k2 i).2.2.1 = some usS →
      (a, b, S, ws, R, fun i => k1 i || k2 i).2.2.2.2.2 i = true → InAcc usS i o →
      ∃ t0, TermPlant.LowOwn s ⟨l, (a, b, S, ws, R, fun i => k1 i || k2 i).2.1 + o⟩ t0 := by
  intro usS i o hus hk hio
  rcases Bool.or_eq_true_iff.1 hk with h | h
  · exact h1 usS i o hus h hio
  · exact h2 usS i o hus h hio

section
variable {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop} {c0 : Cfg}
variable {Sp : TermRun.Cfg → TermRun.Cfg → Prop}

/-- **`HWbRUpG WinGA` from the `WinGA` pre cover**: its list is the pre-cover; a lost unit at the window after the
step is `FreeP` or meets (A) before (`lost_dispatch`); one at (A) after meets (A) before (`winA_back`). -/
theorem hWbRUpGA_of {c c' : Cfg} {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db pl : Nat → Ts → Res}
    {i : Nat} {th : TTh} {r : Memory × List Ts × TTh} {S : AllocLabel → Prop} {ρ : Nat → Nat} {η : TEnv}
    {cx : Cx} {Rf Rs : Res} {E' : TEnv} {Tot' HP' HS' C F : Res} {cr' db' δ : Ts → Res}
    {Gd : List TermPiece.GdE} {tg : TermPiece.GdE → Option Ts} {j : Nat} {thj : TTh}
    {Sj : AllocLabel → Prop} {l : AllocLabel} {cl : Cell}
    (hA : Ante p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db pl i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F
      cr' db' δ Gd tg j thj Sj l cl)
    (hOCG : OverCrGG WinGA Eg c (crPl cr pl)) :
    TermFreeQW.HWbRUpG WinGA c c' Eg (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') (crPl cr pl) j thj Sj
      l cl := by
  obtain ⟨X, Y, Z, -, -, -, -, -, hji, hj, hc2, hown, hpf2⟩ := hA
  obtain ⟨hpre_c, hs, -, -, -, hpfr2⟩ := own_agree (gfoot_of X Y Z) (X.inv.gfresh X.hth r.2.2.nalloc) hji Sj hc2 hown
  have hpf : Eg.pfr l ≠ none := by rw [← hpfr2]; exact hpf2
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hpf
  have hstoE : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj).sto l =
      (Cut Eg j Sj).sto l := hc2.trans hpre_c.symm
  have hpf2' : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj).pfr l = some f :=
    hpfr2.trans hf
  obtain ⟨Gs, hL, hHL⟩ := hOCG j thj Sj hj l cl hpre_c hown hpf
  refine ⟨Gs, hL, hHL, fun o tw b U us hv _ hw hlost hP hus hb ho => ?_⟩
  rcases hw with hw | ⟨haf, hwa⟩
  · rcases lost_dispatch (s := stOf c.mem c.pairs thj) (s' := stOf c'.mem c'.pairs thj) (X.inv.clo l cl hs) hstoE
        (Vis_pfr hf) (Vis_pfr hpf2') (tctx_pre X) rfl rfl hv hw hlost hP hus hb ho with hF | ⟨haf, -, hwa, -⟩
    · exact .inl hF
    · exact .inr (.inl (.inr ⟨haf, hwa⟩))
  · exact .inr (.inl (.inr ⟨haf, winA_back (s := stOf c.mem c.pairs thj) (s' := stOf c'.mem c'.pairs thj) (tctx_pre X) rfl rfl hwa⟩))

#print axioms hWbRUpGA_of

/-- **The `WinGA` hooks** at the union mask `kfOf || kfA`: the drop items (`dn_items`, `dn_itemsA`) and the
deposit (`hcovD_unitO` at the window disjunct, `hentA` at the `AffAt ∧ WinA` one; `htg` at either guard from
`StepTgt`'s `htgW1` by `htgG_of1`). -/
theorem hooksGA_of {c c' : Cfg} {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db pl : Nat → Ts → Res}
    {i : Nat} {th : TTh} {r : Memory × List Ts × TTh} {S : AllocLabel → Prop} {ρ : Nat → Nat} {η : TEnv}
    {cx : Cx} {Rf Rs : Res} {E' : TEnv} {Tot' HP' HS' C F : Res} {cr' db' δ : Ts → Res}
    {Gd : List TermPiece.GdE} {tg : TermPiece.GdE → Option Ts} {j : Nat} {thj : TTh}
    {Sj : AllocLabel → Prop} {l : AllocLabel} {cl : Cell}
    (hA : Ante p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db pl i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F
      cr' db' δ Gd tg j thj Sj l cl)
    (hco : OwnCohNoProm Eg c) :
    ∃ Kf : TermPiece.GdE → Nat → Bool, HDn c Eg i th S (crPl cr pl) j thj Sj l cl Gd tg Kf ∧
      TermFreeQW.HDep (Cut Eg j Sj) (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj)
        (stOf c.mem c.pairs thj) (stOf c'.mem c'.pairs thj) l cl Gd tg Kf
        (WinGA (Cut Eg j Sj) (stOf c.mem c.pairs thj) l cl) := by
  obtain ⟨X, Y, Z, -, -, -, -, ⟨-, -, hW1, -⟩, hji, hj, hc2, hown, hpf2⟩ := hA
  obtain ⟨hpre_c, -, -, -, -, hpfr2⟩ := own_agree (gfoot_of X Y Z) (X.inv.gfresh X.hth r.2.2.nalloc) hji Sj hc2 hown
  have hpf : Eg.pfr l ≠ none := by rw [← hpfr2]; exact hpf2
  obtain ⟨f, hf⟩ := Option.ne_none_iff_exists'.1 hpf
  have hstoE : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj).sto l =
      (Cut Eg j Sj).sto l := hc2.trans hpre_c.symm
  have hpf2' : (Cut (EgT Eg (gOf p k arch c i) th.nalloc r.2.2.nalloc E' c') j Sj).pfr l = some f :=
    hpfr2.trans hf
  obtain ⟨S0, -, -, hmi, -⟩ := X.inv.thr j thj hj
  have hlay : LayT cl.ty := (hmi.2.2.2.2.2.2.2.2.1.2.2.1 l cl f hpre_c hf).1
  have hnu : ∀ t m, t ∈ thj.promises → c.mem[t]? = some m → m.val ≠ .undef :=
    fun t m ht hm => X.inv.promNU j thj t m hj ht hm
  have htg := fun Gw => htgG_of1 X Y Z hji hj hc2 hown hpf2 Gw (hW1 j thj Sj l cl hji hj hc2 hown hpf2)
  refine ⟨fun g i => kfOf (Cut Eg j Sj) (stOf c.mem c.pairs thj) l g i || kfA Eg c j thj Sj l g i,
    fun hc hsh hpf hGd hR => ?_, fun hVU core o tw _ hv hl hov hno hG => ?_⟩
  · have hR' : ∀ {K : TermPiece.GdE → Nat → Bool}, ∀ y ∈ dnOf l tg K Gd,
        y.2.2.2.2.1 ≤ TermPlant.plantD1 Gd TermPiece.GdE.R tg y.1 :=
      dnOf_mask (P := fun y => y.2.2.2.2.1 ≤ TermPlant.plantD1 Gd TermPiece.GdE.R tg y.1)
        (fun _ _ _ _ _ _ _ h => h) hR
    have h1 := dn_items (cr := crPl cr pl j) X.inv.proms hj X.hth hsh hpf hc hGd hR'
    have h2 := dn_itemsA (cr := crPl cr pl j) X.inv.proms hj X.hth hsh hc (X.inv.cfgCoh j thj hj) hGd hR'
    exact ⟨dnOf_or (fun _ _ _ _ _ _ _ => crItemQ_or) h1.1 h2.1, dnOf_or (fun _ _ _ _ _ _ _ => wa_or) h1.2 h2.2⟩
  · unfold WinGA at hG
    rcases hG with hw0 | ⟨haf, hwa⟩
    · exact dnOf_bit (fun g i h => by simp [h])
        (hcovD_unitO hVU hnu hv hl hw0 hno (core _ (htg _) o tw hv hl hov hno hw0))
    · exact dnOf_bit (fun g i h => by simp [h])
        (hentA hj hpre_c hown hpf ⟨f, hf⟩ hlay X.inv.promNoTwo hco hnu (core _ (htg _))
          (fun o hv hW => hv ⟨(WordUnit_congr (a := ⟨l, o⟩) hstoE).2 hW, Vis_pfr hpf2'⟩) hVU
          (fun o => predU_dec _ _) o tw hv hl hov hno haf hwa)

#print axioms hooksGA_of

end

/-- **The foreign cover at `WinGA`**: `fgnCovG` at the guard `WinGA` with side premise `OwnCohNoProm` (pre cover
`OverCrGG WinGA` = `OverCrGA`, post cover at `WinGA` = `TermGuardG.OverCrEG WinGA` by unfolding). -/
theorem fgnCovGA_of {p : Prog} {k : Promises.Knobs} {arch : Arch} {Sp : Cfg → Cfg → Prop} {Init : Res}
    {MintOK : Res → Prop} {c0 : Cfg} (hsc : StepScopeF p k arch Sp Init MintOK c0) :
    fgnCovG WinGA OwnCohNoProm p k arch Sp Init MintOK c0 :=
  fgnCovG_of hsc gBack_GA (fun _ _ _ _ _ _ h => .inl h)
    (fun hA hco hOCG _ => ⟨hWbRUpGA_of hA hOCG, hooksGA_of hA hco⟩) fun hA _ hL => suppAt_anyGuard hA hL

end TermGuardA

#print axioms TermGuardA.fgnCovGA_of
