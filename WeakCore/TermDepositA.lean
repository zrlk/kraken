import WeakCore.TermGuardAWb
import WeakCore.TermOverCrFG
import WeakCore.TermPredUPin
/-! (namespace TermGuardA) the WinGA deposit producer, item level.
`kfA` is `kfOf` (TermOverCrD) with `KOk` replaced by `KOkA`, the `gd_itemAQ` side condition
(WinGA window or the predicted-unit first write).  `dn_itemsA` is `dn_items` calling `gd_itemAQ`. -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain
  TermPool TermOverCrW
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- The `gd_itemAQ` side condition at one lowest own promise `tw'` of word `o` of entry `g`. -/
def KOkAt (Eg : GEnv) (c : Cfg) (j : Nat) (thj : TTh) (Sj : AllocLabel → Prop) (l : AllocLabel)
    (g : TermPiece.GdE) (o : Nat) (tw' : Ts) : Prop :=
  g.L o = true ∧
  (∀ t m, tw' < t → c.mem[t]? = some m → m.loc = ⟨l, g.b + o⟩ →
    t ∈ PromAt (Cut Eg j Sj) (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩) ∧
  ((WinA (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩ tw' ∧
    (∀ m0, c.mem[thj.vs.coh ⟨l, g.b + o⟩]? = some m0 → m0.loc = ⟨l, g.b + o⟩ →
      thj.vs.coh ⟨l, g.b + o⟩ ∉ allProms c) ∧
    (∀ t m, t ∈ thj.promises → c.mem[t]? = some m → m.loc = ⟨l, g.b + o⟩ →
      t ∈ PromAt (Cut Eg j Sj) (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩)) ∨
   (PredU (Cut Eg j Sj) ⟨l, g.b + o⟩ ∧ FirstW c.mem ⟨l, g.b + o⟩ tw' ∧
    tw' ∉ PromAt (Cut Eg j Sj) (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩))

/-- The WinGA side condition at word `o` of entry `g` (`KOk`, WinGA form). -/
def KOkA (Eg : GEnv) (c : Cfg) (j : Nat) (thj : TTh) (Sj : AllocLabel → Prop) (l : AllocLabel)
    (g : TermPiece.GdE) (o : Nat) : Prop :=
  (∃ t0, TermPlant.LowOwn (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩ t0) ∧
    ∀ tw', TermPlant.LowOwn (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩ tw' → KOkAt Eg c j thj Sj l g o tw'

/-- The WinGA unit mask of entry `g`: units all of whose words meet `KOkA`. -/
noncomputable def kfA (Eg : GEnv) (c : Cfg) (j : Nat) (thj : TTh) (Sj : AllocLabel → Prop)
    (l : AllocLabel) (g : TermPiece.GdE) (i : Nat) : Bool := by
  classical
  exact decide (∃ us, accs g.S = some us ∧ ∀ o, InAcc us i o → KOkA Eg c j thj Sj l g o)

theorem kfA_spec {Eg : GEnv} {c : Cfg} {j : Nat} {thj : TTh} {Sj : AllocLabel → Prop} {l : AllocLabel}
    {g : TermPiece.GdE} {i : Nat} {us : List Acc}
    (hus : accs g.S = some us) (h : kfA Eg c j thj Sj l g i = true) :
    ∀ o, InAcc us i o → KOkA Eg c j thj Sj l g o := by
  classical
  unfold kfA at h
  obtain ⟨us', hus', hk⟩ := of_decide_eq_true h
  rw [hus] at hus'
  cases hus'
  exact hk

/-- A single-word unit whose word meets `KOkA` is in the mask (`kfOf_single`, WinGA form). -/
theorem kfA_single {Eg : GEnv} {c : Cfg} {j : Nat} {thj : TTh} {Sj : AllocLabel → Prop} {l : AllocLabel}
    {g : TermPiece.GdE} {i o : Nat} {us : List Acc}
    (hus : accs g.S = some us) (hsing : ∀ o', InAcc us i o' → o' = o) (hk : KOkA Eg c j thj Sj l g o) :
    kfA Eg c j thj Sj l g i = true := by
  classical
  unfold kfA
  exact decide_eq_true ⟨us, hus, fun o' h => by rw [hsing o' h]; exact hk⟩

/-- **The WinGA new items of a foreign store are credited** at `cr + δ` and window-safe
(`dn_items` with `gd_itemAQ`; no `pfr` premise, plus `CohAt`). -/
theorem dn_itemsA {Eg : GEnv} {c : Cfg} {j k : Nat} {thj thk : TTh} {Sj Sk : AllocLabel → Prop}
    {cr δ : Ts → Res} {l : AllocLabel} {cl : Cell} {tg : TermPiece.GdE → Option Ts}
    {Gd : List TermPiece.GdE}
    (hP : PromsOK Eg c) (hj : c.ths[j]? = some thj) (hk : c.ths[k]? = some thk) (hsh : Eg.Shared l)
    (hc : (Cut Eg j Sj).sto l = some cl) (hCA : TermLiveProps.CohAt c.mem thj.vs)
    (hGd : ∀ g ∈ Gd, g.l = l → ∀ t, tg g = some t →
      TermPiece.GdOK (Cut Eg k Sk) (stOf c.mem c.pairs thk) g ∧ noOR g.S = true ∧
      ∃ us mh, accs g.S = some us ∧ c.mem[t]? = some mh ∧ mh.loc.label = l ∧
        TermPlant.LowOwn (stOf c.mem c.pairs thj) mh.loc t ∧ ¬ WordUnit (Cut Eg j Sj) mh.loc ∧
        g.b ≤ mh.loc.offset ∧ mh.loc.offset < g.b + nWords us)
    (hR : ∀ y ∈ dnOf l tg (kfA Eg c j thj Sj l) Gd, y.2.2.2.2.1 ≤ δ y.1) :
    (∀ y ∈ dnOf l tg (kfA Eg c j thj Sj l) Gd,
      TermOverCr.CrItemQ (Cut Eg j Sj) (stOf c.mem c.pairs thj) (fun t => cr t + δ t) l cl y) ∧
    (∀ y ∈ dnOf l tg (kfA Eg c j thj Sj l) Gd, ∀ usS i o,
      accs y.2.2.1 = some usS → y.2.2.2.2.2 i = true → InAcc usS i o →
      ∃ t0, TermPlant.LowOwn (stOf c.mem c.pairs thj) ⟨l, y.2.1 + o⟩ t0) := by
  refine ⟨fun y hy => ?_, fun y hy usS i o h1 h2 h3 => ?_⟩
  · have hRy := hR y hy
    obtain ⟨g, hg, hgl, t, ht, rfl⟩ := mem_dnOf.1 hy
    obtain ⟨hok, hnr, us, mh, hus, hm, hlab, hlow, hnw, h1, h2⟩ := hGd g hg hgl t ht
    refine gd_itemAQ hP hj hk hsh hc hgl hok hnr hus hm hlab hlow hnw h1 h2
      (Res.le_trans hRy (fun _ => by simp)) hCA (fun i o tw' hKi hio hl => ?_)
    exact (kfA_spec hus hKi o hio).2 tw' hl
  · obtain ⟨g, -, -, t, -, rfl⟩ := mem_dnOf.1 hy
    exact (kfA_spec h1 h2 o h3).1

/-- **The WinGA side condition at one word** of an own frontier non-word affine unit, not yet
overtaken above its lowest own promise `tw`, with (A) at `tw`.  The coherence message is no
outstanding promise by `OwnCohNoProm` (the unit is no epoch pair: `PromNoTwoOK` and `tw` is promised
there); own promises are skipped off predicted units, and at a predicted unit `predU_cases` gives
the first-write arm or skipping.  `hqd` (the `PredU` split) is a premise. -/
theorem kOkAt_of {Eg : GEnv} {c : Cfg} {j : Nat} {thj : TTh} {Sj : AllocLabel → Prop} {l : AllocLabel}
    {cl : Cell} {g : TermPiece.GdE} {o : Nat} {tw : Ts}
    (hj : c.ths[j]? = some thj) (hc : (Cut Eg j Sj).sto l = some cl) (hown : cl.owner = some j)
    (hpf : Eg.pfr l ≠ none) (hsh : Eg.Shared l) (hlay : LayT cl.ty) (hnt : PromNoTwoOK Eg c)
    (hco : OwnCohNoProm Eg c) (hnu : ∀ t m, t ∈ thj.promises → c.mem[t]? = some m → m.val ≠ .undef)
    (hnw : ¬ WordUnit (Cut Eg j Sj) ⟨l, g.b + o⟩) (hv : ¬ VisU (Cut Eg j Sj) ⟨l, g.b + o⟩)
    (haf : AffAt cl.ty (g.b + o))
    (hqd : PredU (Cut Eg j Sj) ⟨l, g.b + o⟩ ∨ ¬ PredU (Cut Eg j Sj) ⟨l, g.b + o⟩)
    (hlo : TermPlant.LowOwn (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩ tw) (hgL : g.L o = true)
    (hA : WinA (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩ tw)
    (hov : ¬ TermPlant.OverT (Cut Eg j Sj) (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩ tw) :
    KOkAt Eg c j thj Sj l g o tw := by
  refine ⟨hgL, fun t m ht hm hl => above_of_notOverT (s := stOf c.mem c.pairs thj) hov ht hm hl, ?_⟩
  have hep : ¬ TermReadCls.EPairUnit (Cut Eg j Sj) ⟨l, g.b + o⟩ := fun he => by
    obtain ⟨q, hq2, hoq⟩ := TermReadCls.epairUnit_twoAtT he hc hlay
    obtain ⟨m, hm, hml⟩ := hlo.2.1
    have hs : Eg.sto m.loc.label = some cl := by
      rw [hml]; exact (TermOverCr4.cutSto_sh hsh).symm.trans hc
    have hno := hnt j thj tw m cl hj hlo.1 hm hs q hq2
    rcases hoq with e | e
    · exact hno.1 (by rw [hml]; exact e)
    · exact hno.2 (by rw [hml]; exact e)
  have hcoh := fun m0 h0 hl0 => hco j thj Sj l cl (g.b + o) m0 hj hc hown hpf hnw hep haf h0 hl0
  rcases hqd with hq | hq
  · rcases predU_cases (s := stOf c.mem c.pairs thj) hv hq hlo hnu with ⟨hf, hn⟩ | hall
    · exact .inr ⟨hq, hf, hn⟩
    · exact .inl ⟨hA, hcoh, hall⟩
  · exact .inl ⟨hA, hcoh, fun _ _ ht _ _ => own_promAt (s := stOf c.mem c.pairs thj) hv hq ht⟩

/-- **The WinGA deposit**: a unit newly overtaken by a foreign store, at an affine unit with (A) for
its lowest own promise, is covered by a WinGA drop item (mask `kfA`).  `hcore` is the conclusion of
`hent_ofG` at `Gw := WinA` (the cfg level supplies it); the per-unit premises are the
non-word / predicted-split facts that the cfg level derives. -/
theorem hentA {Eg : GEnv} {c : Cfg} {j : Nat} {thj : TTh} {Sj : AllocLabel → Prop} {l : AllocLabel}
    {cl : Cell} {E' : TEnv} {s' : St} {tg : TermPiece.GdE → Option Ts} {Gd : List TermPiece.GdE}
    (hj : c.ths[j]? = some thj) (hc : (Cut Eg j Sj).sto l = some cl) (hown : cl.owner = some j)
    (hpf : Eg.pfr l ≠ none) (hsh : Eg.Shared l) (hlay : LayT cl.ty) (hnt : PromNoTwoOK Eg c)
    (hco : OwnCohNoProm Eg c) (hnu : ∀ t m, t ∈ thj.promises → c.mem[t]? = some m → m.val ≠ .undef)
    (hcore : ∀ o tw, ¬ VisU E' ⟨l, o⟩ → TermPlant.LowOwn (stOf c.mem c.pairs thj) ⟨l, o⟩ tw →
      TermPlant.OverT E' s' ⟨l, o⟩ tw →
      ¬ TermPlant.OverT (Cut Eg j Sj) (stOf c.mem c.pairs thj) ⟨l, o⟩ tw →
      WinA (stOf c.mem c.pairs thj) ⟨l, o⟩ tw →
      ∃ g ∈ Gd, g.l = l ∧ (∃ t, tg g = some t) ∧ ∃ us i, accs g.S = some us ∧ g.b ≤ o ∧
        InAcc us i (o - g.b) ∧ (∀ o', InAcc us i o' → o' = o - g.b) ∧ g.L (o - g.b) = true)
    (hnw : ∀ o, ¬ VisU E' ⟨l, o⟩ → ¬ WordUnit (Cut Eg j Sj) ⟨l, o⟩)
    (hVU : ∀ o, ¬ VisU E' ⟨l, o⟩ → ¬ VisU (Cut Eg j Sj) ⟨l, o⟩)
    (hqd : ∀ o, PredU (Cut Eg j Sj) ⟨l, o⟩ ∨ ¬ PredU (Cut Eg j Sj) ⟨l, o⟩) :
    ∀ o tw, ¬ VisU E' ⟨l, o⟩ → TermPlant.LowOwn (stOf c.mem c.pairs thj) ⟨l, o⟩ tw →
      TermPlant.OverT E' s' ⟨l, o⟩ tw →
      ¬ TermPlant.OverT (Cut Eg j Sj) (stOf c.mem c.pairs thj) ⟨l, o⟩ tw →
      AffAt cl.ty o → WinA (stOf c.mem c.pairs thj) ⟨l, o⟩ tw →
      ∃ y ∈ dnOf l tg (kfA Eg c j thj Sj l) Gd, ∃ usS i, accs y.2.2.1 = some usS ∧ y.2.1 ≤ o ∧
        InAcc usS i (o - y.2.1) ∧ y.2.2.2.2.2 i = true := by
  intro o tw hv hlo hov' hov haf hA
  obtain ⟨g, hg, hgl, ⟨t, ht⟩, us, i, hus, hb, hio, hsing, hgL⟩ := hcore o tw hv hlo hov' hov hA
  obtain ⟨o', rfl⟩ : ∃ o', o = g.b + o' := ⟨o - g.b, (Nat.add_sub_cancel' hb).symm⟩
  rw [Nat.add_sub_cancel_left] at hio hsing hgL
  have hK : KOkA Eg c j thj Sj l g o' := ⟨⟨tw, hlo⟩, fun tw' hl' => by
    obtain rfl := TermPiece.LowOwn_uniq hlo hl'
    exact kOkAt_of hj hc hown hpf hsh hlay hnt hco hnu (hnw _ hv) (hVU _ hv) haf (hqd _) hlo hgL hA hov⟩
  refine ⟨_, mem_dnOf.2 ⟨g, hg, hgl, t, ht, rfl⟩, us, i, hus, hb, ?_, kfA_single hus hsing hK⟩
  rw [Nat.add_sub_cancel_left]; exact hio

end TermGuardA
#print axioms TermGuardA.kfA_single
#print axioms TermGuardA.dn_itemsA
#print axioms TermGuardA.kOkAt_of
#print axioms TermGuardA.hentA
