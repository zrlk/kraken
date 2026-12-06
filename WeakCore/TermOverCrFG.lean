import WeakCore.TermOverCrY
/-! TermOverCrFG: the guard-generic foreign-store cover core and its `WinGA` list-level cover; the module sits
upstream of TermOverCrWb/TermFreeQW. -/
/-! (namespace TermGuardA) guard-generic copies of the foreign-store cover core.
`overCr_foreignOG` (TermOverCrF:162-) and `overCr_foreignMOG` (TermOverCrY:98-), verbatim except the
signatures: the pre guard `WinG E s l` becomes `G`, the post guard `WinG E' s' l` becomes `G2` (their
proofs never mention `WinG`).  The proofs keep `classical` and its decidable `by_cases`. -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain
  TermOverCrW
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

theorem overCr_foreignOGG {E E' : TEnv} {s s' : St} {cr δ : Ts → Res} {l : AllocLabel} {c : Cell}
    {G G2 : Nat → Ts → Prop}
    {Dn Gs : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool))}
    (hpre : ∀ t, t < s.mem.size → s'.mem[t]? = s.mem[t]?) (hpr : s'.promises = s.promises)
    (hP : ∀ t, t ∈ s.promises → t < s.mem.size)
    (hsto : E'.sto l = E.sto l) (hV : ∀ S ws R0, ValOfR E S ws R0 → ValOfR E' S ws R0)
    (hI : ∀ o, TermOverCr.CovU E' c l o → TermOverCr.CovU E c l o) (hVU : ∀ o, ¬ VisU E' ⟨l, o⟩ → ¬ VisU E ⟨l, o⟩)
    (hPU : ∀ o, PredU E ⟨l, o⟩ → PredU E' ⟨l, o⟩)
    (hG : ∀ o tw, TermOverCr.CovU E' c l o → ¬ VisU E' ⟨l, o⟩ → TermPlant.LowOwn s ⟨l, o⟩ tw →
      G2 o tw → TermPlant.OverT E' s' ⟨l, o⟩ tw → TermPlant.OverT E s ⟨l, o⟩ tw →
      G o tw ∨
      (∃ y ∈ Dn, ∃ usS i, accs y.2.2.1 = some usS ∧ y.2.1 ≤ o ∧ InAcc usS i (o - y.2.1) ∧
        y.2.2.2.2.2 i = true) ∨
      ∃ x ∈ Gs, ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS i (o - x.2.1) ∧
        x.2.2.2.2.2 i = true)
    (hcpl : Ty.coupledOKIn [] c.ty = true) (hni : noIallV c.ty = true)
    (hL : TermOverCr.OverCrL E s cr l c G Gs) (hHL : TermOverCr.HolderLow s l Gs)
    (hD : ∀ y ∈ Dn, TermOverCr.CrItemQ E s (fun t => cr t + δ t) l c y)
    (hDR : ∀ y ∈ Dn, y.2.2.2.2.1 ≤ δ y.1)
    (hDnd : (Dn.map (·.1)).Nodup)
    (hwaD : ∀ y ∈ Dn, ∀ usS i o, accs y.2.2.1 = some usS → y.2.2.2.2.2 i = true → InAcc usS i o →
      ∃ t0, TermPlant.LowOwn s ⟨l, y.2.1 + o⟩ t0)
    (hHLD : TermOverCr.HolderLow s l Dn)
    (hcovD : ∀ o tw, TermOverCr.CovU E' c l o → ¬ VisU E' ⟨l, o⟩ → TermPlant.LowOwn s ⟨l, o⟩ tw →
      G2 o tw → TermPlant.OverT E' s' ⟨l, o⟩ tw → TermPlant.OverT E s ⟨l, o⟩ tw ∨
      (∃ y ∈ Dn, ∃ usS i, accs y.2.2.1 = some usS ∧ y.2.1 ≤ o ∧ InAcc usS i (o - y.2.1) ∧
        y.2.2.2.2.2 i = true) ∨
      ∃ x ∈ Gs, ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS i (o - x.2.1) ∧
        x.2.2.2.2.2 i = true)
    (hδD : ∀ t m, t ∈ s.promises → s.mem[t]? = some m → m.loc.label = l → δ t ≠ .zero →
      t ∈ Dn.map (·.1)) :
    ∃ Gs2 : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool)),
      TermOverCr.OverCrL E' s' (fun t => cr t + δ t) l c G2 Gs2 ∧ TermOverCr.HolderLow s' l Gs2 := by
  classical
  have hL0 := hL
  obtain ⟨hnd0, hit, -, hwa, -⟩ := hL0
  -- the upgrade relation
  let R : (Ts × Nat × Ty × List Word × Res × (Nat → Bool)) → (Ts × Nat × Ty × List Word × Res × (Nat → Bool)) → Prop :=
    fun x x' => x'.1 = x.1 ∧ x'.2.1 = x.2.1 ∧ x'.2.2.1 = x.2.2.1 ∧
      TermOverCr.CrItemQ E s (fun t => cr t + δ t) l c x' ∧
      (∀ i, x.2.2.2.2.2 i = true → x'.2.2.2.2.2 i = true) ∧
      (∀ i, x'.2.2.2.2.2 i = true → x.2.2.2.2.2 i = true ∨ ∃ y ∈ Dn, y.1 = x.1 ∧ y.2.2.2.2.2 i = true) ∧
      ∀ y ∈ Dn, y.1 = x.1 → y.2.1 = x.2.1 ∧ y.2.2.1 = x.2.2.1 ∧ ∀ i, y.2.2.2.2.2 i = true → x'.2.2.2.2.2 i = true
  have hlift : ∀ x ∈ Gs, TermOverCr.CrItemQ E s (fun t => cr t + δ t) l c x := fun x hx =>
    crItemQ_mono (show cr x.1 ≤ cr x.1 + δ x.1 from Res.le_add_right _ _) (hit x hx)
  have htot : ∀ x ∈ Gs, ∃ x', R x x' := by
    intro x hx
    by_cases hy : ∃ y ∈ Dn, y.1 = x.1
    · obtain ⟨y, hyD, hyx⟩ := hy
      have hsum : x.2.2.2.2.1 + y.2.2.2.2.1 ≤ (fun t => cr t + δ t) x.1 := by
        show _ ≤ cr x.1 + δ x.1
        have h2 := hDR y hyD
        rw [hyx] at h2
        exact Res.add_le_add (crItemQ_R (hit x hx)) h2
      obtain ⟨eb, eS, x', e1, e2, e3, eK, hx'⟩ := crItem_merge hcpl hni (hlift x hx) (hD y hyD) hyx hsum
      refine ⟨x', e1, e2, e3, hx', fun i hi => by rw [eK]; simp [hi], fun i hi => ?_,
        fun y2 hy2 e => ?_⟩
      · rw [eK] at hi
        rcases Bool.or_eq_true_iff.1 hi with h1 | h1
        · exact .inl h1
        · exact .inr ⟨y, hyD, hyx, h1⟩
      · have e' : y2 = y := eq_of_nodup_map (·.1) hDnd hy2 hyD (by rw [e, hyx])
        subst e'
        exact ⟨eb, eS, fun i hi => by rw [eK]; simp [hi]⟩
    · refine ⟨x, rfl, rfl, rfl, hlift x hx, fun i hi => hi, fun i hi => .inl hi, fun y hyD e => ?_⟩
      exact absurd ⟨y, hyD, e⟩ hy
  obtain ⟨Gs', hmap, hback, hfwd⟩ := list_rel (·.1) R (fun x x' hr => hr.1) Gs htot
  let Gn := Dn.filter (fun y => decide (y.1 ∉ Gs.map (·.1)))
  have hGnD : ∀ y ∈ Gn, y ∈ Dn := fun y hy => (List.mem_filter.1 hy).1
  have hGnN : ∀ y ∈ Gn, y.1 ∉ Gs.map (·.1) := fun y hy => of_decide_eq_true (List.mem_filter.1 hy).2
  have hcovU : ∀ o, (∃ y ∈ Dn, ∃ usS i, accs y.2.2.1 = some usS ∧ y.2.1 ≤ o ∧ InAcc usS i (o - y.2.1) ∧
      y.2.2.2.2.2 i = true) → ∃ x ∈ Gs' ++ Gn, ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧
        InAcc usS i (o - x.2.1) ∧ x.2.2.2.2.2 i = true := by
    intro o ⟨y, hyD, usS, i, h1, h2, h3, h4⟩
    by_cases hin : y.1 ∈ Gs.map (·.1)
    · obtain ⟨x, hx, hxy⟩ := List.mem_map.1 hin
      obtain ⟨x', hx', e1, e2, e3, -, -, -, hY⟩ := hfwd x hx
      obtain ⟨eb, eS, hK⟩ := hY y hyD hxy.symm
      refine ⟨x', List.mem_append_left _ hx', usS, i, ?_, ?_, ?_, hK i h4⟩
      · rw [e3, ← eS]; exact h1
      · rw [e2, ← eb]; exact h2
      · rw [e2, ← eb]; exact h3
    · exact ⟨y, List.mem_append_right _ (List.mem_filter.2 ⟨hyD, decide_eq_true hin⟩), usS, i, h1, h2, h3, h4⟩
  have hupG : ∀ o, (∃ x ∈ Gs, ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS i (o - x.2.1) ∧
      x.2.2.2.2.2 i = true) → ∃ x ∈ Gs', ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧
        InAcc usS i (o - x.2.1) ∧ x.2.2.2.2.2 i = true := fun o ⟨x, hx, usS, i, h1, h2, h3, h4⟩ => by
    obtain ⟨x', hx', e1, e2, e3, -, hK, -, -⟩ := hfwd x hx
    exact ⟨x', hx', usS, i, by rw [e3]; exact h1, by rw [e2]; exact h2, by rw [e2]; exact h3, hK i h4⟩
  have hupL : ∀ o, (∃ x ∈ Gs, ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS i (o - x.2.1) ∧
      x.2.2.2.2.2 i = true) → ∃ x ∈ Gs' ++ Gn, ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧
        InAcc usS i (o - x.2.1) ∧ x.2.2.2.2.2 i = true := fun o h => by
    obtain ⟨x', hx', hr⟩ := hupG o h
    exact ⟨x', List.mem_append_left _ hx', hr⟩
  have hL' := overCr_interfMO (Gs' := Gs') (Gn := Gn) (δ := δ) hpre hpr hP hsto hV hI hVU hPU
    (fun o tw hi hv hl hg hov hold => (hG o tw hi hv hl hg hov hold).imp id (fun h2 => h2.elim (hcovU o) (hupL o))) hL hmap
    (fun x' hx' => (let ⟨_x, _, hr⟩ := hback x' hx'; hr.2.2.2.1))
    (fun x' hx' usS i o h1 h2 h3 => by
      obtain ⟨x, hx, e1, e2, e3, -, -, hK, hY⟩ := hback x' hx'
      rw [e3] at h1
      rw [e2]
      rcases hK i h2 with hk | ⟨y, hyD, hyx, hk⟩
      · exact hwa x hx usS i o h1 hk h3
      · obtain ⟨eb, eS, -⟩ := hY y hyD hyx
        rw [← eb]
        exact hwaD y hyD usS i o (by rw [eS]; exact h1) hk h3)
    hupG
    (fun y hy => hD y (hGnD y hy))
    (List.Nodup.sublist (List.filter_sublist.map _) hDnd)
    (fun x' hx' y hy e => hGnN y hy (by rw [← e, ← hmap]; exact List.mem_map_of_mem hx'))
    (fun y hy => hwaD y (hGnD y hy))
    (fun o tw hi hv hl hg hov => by
      rcases hcovD o tw hi hv hl hg hov with hold | hnew | hgs
      · exact .inl hold
      · exact .inr (hcovU o hnew)
      · exact .inr (hupL o hgs))
    (fun t m ht hm hl hd => by
      obtain ⟨y, hyD, rfl⟩ := List.mem_map.1 (hδD t m ht hm hl hd)
      rw [List.map_append]
      by_cases hin : y.1 ∈ Gs.map (·.1)
      · rw [← hmap] at hin
        exact List.mem_append_left _ hin
      · exact List.mem_append_right _ (List.mem_map_of_mem (List.mem_filter.2 ⟨hyD, decide_eq_true hin⟩)))
  refine ⟨Gs' ++ Gn, hL', ?_⟩
  have hHL0 : TermOverCr.HolderLow s l (Gs' ++ Gn) := by
    refine TermOverCr.holderLow_append (fun x' hx' usS hus t m ht hm hl h1 h2 => ?_)
      (fun y hy => hHLD y (hGnD y hy))
    obtain ⟨x, hx, e1, e2, e3, -⟩ := hback x' hx'
    rw [e3] at hus
    rw [e2] at h1 h2
    rw [e1]
    exact hHL x hx usS hus t m ht hm hl h1 h2
  exact TermOverCr.holderLow_tr (fun t m _ hin hm => by rw [← hpre t (hP t hin)]; exact hm)
    (fun t ht hin => absurd (by rw [← hpr]; exact ht) hin) hHL0


theorem overCr_foreignMOGG {E E' : TEnv} {s s' : St} {cr δ : Ts → Res} {l : AllocLabel} {c : Cell}
    {G G2 : Nat → Ts → Prop}
    {Dn Gs : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool))}
    (hpre : ∀ t, t < s.mem.size → s'.mem[t]? = s.mem[t]?) (hpr : s'.promises = s.promises)
    (hP : ∀ t, t ∈ s.promises → t < s.mem.size)
    (hsto : E'.sto l = E.sto l) (hV : ∀ S ws R0, ValOfR E S ws R0 → ValOfR E' S ws R0)
    (hI : ∀ o, TermOverCr.CovU E' c l o → TermOverCr.CovU E c l o) (hVU : ∀ o, ¬ VisU E' ⟨l, o⟩ → ¬ VisU E ⟨l, o⟩)
    (hPU : ∀ o, PredU E ⟨l, o⟩ → PredU E' ⟨l, o⟩)
    (hG : ∀ o tw, TermOverCr.CovU E' c l o → ¬ VisU E' ⟨l, o⟩ → TermPlant.LowOwn s ⟨l, o⟩ tw →
      G2 o tw → TermPlant.OverT E' s' ⟨l, o⟩ tw → TermPlant.OverT E s ⟨l, o⟩ tw →
      G o tw ∨
      (∃ y ∈ Dn, ∃ usS i, accs y.2.2.1 = some usS ∧ y.2.1 ≤ o ∧ InAcc usS i (o - y.2.1) ∧
        y.2.2.2.2.2 i = true) ∨
      ∃ x ∈ Gs, ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS i (o - x.2.1) ∧
        x.2.2.2.2.2 i = true)
    (hcpl : Ty.coupledOKIn [] c.ty = true) (hni : noIallV c.ty = true)
    (hL : TermOverCr.OverCrL E s cr l c G Gs) (hHL : TermOverCr.HolderLow s l Gs)
    (hD : ∀ y ∈ Dn, TermOverCr.CrItemQ E s (fun t => cr t + δ t) l c y)
    (hsum : ∀ t, sumH Dn t ≤ δ t)
    (hwaD : ∀ y ∈ Dn, ∀ usS i o, accs y.2.2.1 = some usS → y.2.2.2.2.2 i = true → InAcc usS i o →
      ∃ t0, TermPlant.LowOwn s ⟨l, y.2.1 + o⟩ t0)
    (hHLD : TermOverCr.HolderLow s l Dn)
    (hcovD : ∀ o tw, TermOverCr.CovU E' c l o → ¬ VisU E' ⟨l, o⟩ → TermPlant.LowOwn s ⟨l, o⟩ tw →
      G2 o tw → TermPlant.OverT E' s' ⟨l, o⟩ tw → TermPlant.OverT E s ⟨l, o⟩ tw ∨
      (∃ y ∈ Dn, ∃ usS i, accs y.2.2.1 = some usS ∧ y.2.1 ≤ o ∧ InAcc usS i (o - y.2.1) ∧
        y.2.2.2.2.2 i = true) ∨
      ∃ x ∈ Gs, ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS i (o - x.2.1) ∧
        x.2.2.2.2.2 i = true)
    (hδD : ∀ t m, t ∈ s.promises → s.mem[t]? = some m → m.loc.label = l → δ t ≠ .zero →
      t ∈ Dn.map (·.1)) :
    ∃ Gs2 : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool)),
      TermOverCr.OverCrL E' s' (fun t => cr t + δ t) l c G2 Gs2 ∧ TermOverCr.HolderLow s' l Gs2 := by
  have hsum' : ∀ t, sumH Dn t ≤ cr t + δ t := fun t => Res.le_trans (hsum t) (le_add_leftR _ _)
  obtain ⟨L', hnd, hit', hK', hsrc', htgt', hR'⟩ := crItems_dedup hcpl hni Dn hD hsum'
  have hmapL : ∀ o, (∃ x ∈ Dn, ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS i (o - x.2.1) ∧ x.2.2.2.2.2 i = true) →
      ∃ y ∈ L', ∃ usS i, accs y.2.2.1 = some usS ∧ y.2.1 ≤ o ∧ InAcc usS i (o - y.2.1) ∧
        y.2.2.2.2.2 i = true := by
    intro o ⟨x, hx, usS, i, h1, h2, h3, h4⟩
    obtain ⟨x', hx', -, f2, f3, f4⟩ := htgt' x hx
    exact ⟨x', hx', usS, i, by rw [f3]; exact h1, by rw [f2]; exact h2, by rw [f2]; exact h3, f4 i h4⟩
  refine overCr_foreignOGG (Dn := L') hpre hpr hP hsto hV hI hVU hPU
    (fun o tw hi hv hl hg hov hold => (hG o tw hi hv hl hg hov hold).imp id (fun h2 => h2.imp (hmapL o) id)) hcpl hni hL hHL hit'
    (fun x' hx' => Res.le_trans (hR' x' hx') (hsum x'.1)) hnd
    (fun x' hx' usS i o h1 h2 h3 => ?_) (fun x' hx' usS hus t m ht hm hl h1 h2 => ?_)
    (fun o tw hI' hv hl hw hov => ?_) (fun t m ht hm hl hnz => ?_)
  · obtain ⟨x, hx, -, f2, f3, f4⟩ := hK' x' hx' i h2
    rw [← f3] at h1
    rw [← f2]
    exact hwaD x hx usS i o h1 f4 h3
  · obtain ⟨x, hx, f1, f2, f3⟩ := hsrc' x' hx'
    rw [← f1]
    rw [← f3] at hus
    rw [← f2] at h1 h2
    exact hHLD x hx usS hus t m ht hm hl h1 h2
  · rcases hcovD o tw hI' hv hl hw hov with ho | ⟨x, hx, usS, i, h1, h2, h3, h4⟩ | hgs
    · exact .inl ho
    · obtain ⟨x', hx', -, f2, f3, f4⟩ := htgt' x hx
      exact .inr (.inl ⟨x', hx', usS, i, by rw [f3]; exact h1, by rw [f2]; exact h2, by rw [f2]; exact h3, f4 i h4⟩)
    · exact .inr (.inr hgs)
  · obtain ⟨x, hx, hx1⟩ := List.mem_map.1 (hδD t m ht hm hl hnz)
    obtain ⟨x', hx', f1, -⟩ := htgt' x hx
    exact List.mem_map.2 ⟨x', hx', by rw [f1, hx1]⟩


/-! (namespace TermGuardA) the WinGA cover after a foreign store, list level.
`foreign_overCrPZOGA` is `foreign_overCrPZOG` (TermOverCrY:202-288) with the guards generic (`G`
before, `G2` after), the drop mask generic (`Kf`), and `hent`'s first disjunct a drop item directly
(the caller builds it: the deposit producer).  Its OverT case split uses `overT_dec` (decidable). -/

/-- `OverT` is decidable (a bounded search over memory with decidable conditions). -/
theorem overT_dec {E : TEnv} {s : St} {a : Address} {tw : Ts} :
    TermPlant.OverT E s a tw ∨ ¬ TermPlant.OverT E s a tw := by
  let b : Nat → Bool := fun t => (s.mem[t]?).any fun m => decide (tw < t) && decide (m.loc = a) &&
    !decide (t ∈ PromAt E s a)
  have key : TermPlant.OverT E s a tw ↔ ∃ t, t < s.mem.size ∧ b t = true := by
    constructor
    · rintro ⟨t, m, h1, hm, hl, hn⟩
      refine ⟨t, TermLiveProps.lt_of_get hm, ?_⟩
      simp only [b, hm, Option.any_some, h1, hl, hn, decide_true, decide_false, Bool.true_and, Bool.not_false]
    · rintro ⟨t, -, hb⟩
      simp only [b] at hb
      cases hm : s.mem[t]? with
      | none => rw [hm] at hb; cases hb
      | some m =>
        rw [hm] at hb
        simp only [Option.any_some, Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
          decide_eq_false_iff_not] at hb
        exact ⟨t, m, hb.1.1, hm, hb.1.2, hb.2⟩
  rw [key]
  exact (inferInstance : Decidable (∃ t, t < s.mem.size ∧ b t = true)).em

theorem foreign_overCrPZOGA {E E' : TEnv} {s s' : St} {cr : Ts → Res} {l : AllocLabel} {c : Cell}
    {tg : TermPiece.GdE → Option Ts} {Gd : List TermPiece.GdE}
    {G G2 : Nat → Ts → Prop} {Kf : TermPiece.GdE → Nat → Bool}
    {Fz Gs : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool))}
    (hpre : ∀ t, t < s.mem.size → s'.mem[t]? = s.mem[t]?) (hpr : s'.promises = s.promises)
    (hP : ∀ t, t ∈ s.promises → t < s.mem.size)
    (hsto0 : E.sto l = some c) (hsto : E'.sto l = E.sto l) (hV : ∀ S ws R0, ValOfR E S ws R0 → ValOfR E' S ws R0)
    (hrc : E'.rc l ≤ E.rc l) (hini : E'.ini l ≤ E.ini l) (hpf : E.pfr l ≠ none)
    (hVU : ∀ o, ¬ VisU E' ⟨l, o⟩ → ¬ VisU E ⟨l, o⟩)
    (hPU : ∀ o, PredU E ⟨l, o⟩ → PredU E' ⟨l, o⟩)
    (hWbO : ∀ o tw, TermOverCr.CovU E' c l o → ¬ VisU E' ⟨l, o⟩ → TermPlant.LowOwn s ⟨l, o⟩ tw →
      G2 o tw → TermPlant.OverT E' s' ⟨l, o⟩ tw → TermPlant.OverT E s ⟨l, o⟩ tw →
      G o tw ∨
      (∃ x ∈ Fz, ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS i (o - x.2.1) ∧
        x.2.2.2.2.2 i = true) ∨
      ∃ x ∈ Gs, ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS i (o - x.2.1) ∧
        x.2.2.2.2.2 i = true)
    (hcpl : Ty.coupledOKIn [] c.ty = true) (hni : noIallV c.ty = true)
    (hL : TermOverCr.OverCrL E s cr l c G Gs) (hHL : TermOverCr.HolderLow s l Gs)
    (hnd : (Gd.map TermPiece.GdE.key).Nodup)
    (hT : ∀ g ∈ Gd, ∀ t, tg g = some t → ∃ m us, s'.mem[t]? = some m ∧ m.loc.label = g.l ∧
      (∀ t' m', t' ∈ s'.promises → s'.mem[t']? = some m' → m'.loc.label = m.loc.label →
        g.b ≤ m'.loc.offset → m'.loc.offset < g.b + nWords us → t ≤ t') ∧
      TermPiece.Piece c.ty g.b g.S ∧ accs g.S = some us ∧ g.b ≤ m.loc.offset ∧
      m.loc.offset < g.b + nWords us)
    (hTp : ∀ g ∈ Gd, ∀ t, tg g = some t → t ∈ s.promises)
    (hTl : ∀ g ∈ Gd, ∀ t, tg g = some t → g.l = l)
    (hD : ∀ y ∈ dnOf l tg (Kf) Gd,
      TermOverCr.CrItemQ E s (fun t => cr t + TermPlant.plantD1 Gd TermPiece.GdE.R tg t) l c y)
    (hwaD : ∀ y ∈ dnOf l tg (Kf) Gd, ∀ usS i o, accs y.2.2.1 = some usS → y.2.2.2.2.2 i = true →
      InAcc usS i o → ∃ t0, TermPlant.LowOwn s ⟨l, y.2.1 + o⟩ t0)
    (hFi : ∀ x ∈ Fz, TermOverCr.CrItemQ E s (fun t => cr t + TermPlant.plantD1 Gd TermPiece.GdE.R tg t) l c x)
    (hFR : ∀ x ∈ Fz, x.2.2.2.2.1 = .zero)
    (hFwa : ∀ x ∈ Fz, ∀ usS i o, accs x.2.2.1 = some usS → x.2.2.2.2.2 i = true → InAcc usS i o →
      ∃ t0, TermPlant.LowOwn s ⟨l, x.2.1 + o⟩ t0)
    (hFHL : TermOverCr.HolderLow s l Fz)
    (hent : ∀ o tw, TermOverCr.CovU E' c l o → ¬ VisU E' ⟨l, o⟩ → TermPlant.LowOwn s ⟨l, o⟩ tw →
      G2 o tw → TermPlant.OverT E' s' ⟨l, o⟩ tw → ¬ TermPlant.OverT E s ⟨l, o⟩ tw →
      (∃ y ∈ dnOf l tg Kf Gd, ∃ usS i, accs y.2.2.1 = some usS ∧ y.2.1 ≤ o ∧ InAcc usS i (o - y.2.1) ∧
        y.2.2.2.2.2 i = true) ∨
      (∃ x ∈ Fz, ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS i (o - x.2.1) ∧
        x.2.2.2.2.2 i = true) ∨
      ∃ x ∈ Gs, ∃ usS i, accs x.2.2.1 = some usS ∧ x.2.1 ≤ o ∧ InAcc usS i (o - x.2.1) ∧
        x.2.2.2.2.2 i = true) :
    ∃ Gs2 : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool)),
      TermOverCr.OverCrL E' s' (fun t => cr t + TermPlant.plantD1 Gd TermPiece.GdE.R tg t) l c G2 Gs2 ∧
      TermOverCr.HolderLow s' l Gs2 := by
  have hpm : ∀ g ∈ Gd, ∀ t m, tg g = some t → s'.mem[t]? = some m → s.mem[t]? = some m := by
    intro g hg t m ht hm
    rw [← hpre t (hP t (hTp g hg t ht))]
    exact hm
  have hinj := tg_inj (E := E) (s := s) (tg := tg) (Gd := Gd) (fun g hg t ht => by
    obtain ⟨m, us, hm, hml, -, hpc, hus, h1, h2⟩ := hT g hg t ht
    exact ⟨m, us, c, hpm g hg t m ht hm, hml, by rw [hTl g hg t ht]; exact hsto0, hpc, hus, h1, h2⟩) hnd
  have hlab : ∀ g ∈ Gd, ∀ t m, tg g = some t → s.mem[t]? = some m → m.loc.label = g.l := by
    intro g hg t m ht hm
    obtain ⟨m', us, hm', hml, -⟩ := hT g hg t ht
    rw [hpm g hg t m' ht hm'] at hm
    cases hm
    exact hml
  obtain ⟨hDR, hDnd, hδD⟩ := dnOf_facts (s := s) (l := l) (Kf := Kf) hinj hlab hnd
  have hHLD : TermOverCr.HolderLow s l (dnOf l tg (Kf) Gd) := by
    refine holderLow_dnOfL (fun g hg hgl t ht us hus => ?_)
    obtain ⟨m, us1, hm, hml, hpl, hpc, hus1, h1, h2⟩ := hT g hg t ht
    rw [hus] at hus1
    cases hus1
    intro t' m' ht' hm' hl' h1' h2'
    exact hpl t' m' (by rw [hpr]; exact ht') (by rw [hpre t' (hP t' ht')]; exact hm') (by rw [hl', hml, hgl])
      h1' h2'
  refine overCr_foreignMOGG (Dn := dnOf l tg (Kf) Gd ++ Fz) hpre hpr hP hsto hV
    (covU_back hsto0 hsto hpf hini hrc) hVU hPU
    (fun o tw hi hv hl hg hov hold => (hWbO o tw hi hv hl hg hov hold).imp id
      (fun h2 => h2.imp (fun ⟨x, hx, hr⟩ => ⟨x, List.mem_append_right _ hx, hr⟩) id)) hcpl hni hL hHL
    (fun y hy => (List.mem_append.1 hy).elim (hD y) (hFi y)) (fun t => ?_)
    (fun y hy => (List.mem_append.1 hy).elim (hwaD y) (hFwa y))
    (fun y hy => (List.mem_append.1 hy).elim (fun h1 => hHLD y h1) (fun h1 => hFHL y h1))
    (fun o tw hI hv hl hw hov => ?_)
    (fun t m ht hm hl hnz => List.map_append ▸ List.mem_append_left _ (hδD t m hm hl hnz))
  · rw [sumH_append, sumH_zero hFR, Res.add_zero]
    exact sumH_le_of_nodup hDnd hDR t
  · rcases overT_dec (E := E) (s := s) (a := ⟨l, o⟩) (tw := tw) with hold | hold
    · exact .inl hold
    · right
      rcases hent o tw hI hv hl hw hov hold with ⟨y, hy, hr⟩ | ⟨x, hx, hr⟩ | hgs
      · exact .inl ⟨y, List.mem_append_left _ hy, hr⟩
      · exact .inl ⟨x, List.mem_append_right _ hx, hr⟩
      · exact .inr hgs


end TermGuardA
#print axioms TermGuardA.overCr_foreignOGG
#print axioms TermGuardA.overCr_foreignMOGG

#print axioms TermGuardA.overT_dec
#print axioms TermGuardA.foreign_overCrPZOGA
