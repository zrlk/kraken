import WeakCore.TermPredCoh
import WeakCore.TermOverCr4
import WeakCore.TermGuardADefs
/-! the K-pin under window (A) (namespace TermGuardA).
`gd_itemQ` (TermOverCr4:318) pins a drop entry's word at a K unit through the fp clause (B)
(`hf`, every footprint promise at the unit lies above the lowest own promise).  Under (A) ∧ ¬(B)
that clause fails.  Here (B) is replaced by (A) + `CohAt` + the coherence message being no outstanding
promise (`OwnCohNoPromAny`'s conclusion), + own promises and every message above `tw'` being skipped (the
latter is "not yet overtaken" before the store). -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermPool
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- **The K-pin under (A)**, direct: a `LatestNP` word at a unit where (A) holds for the lowest own
promise `tw` is `tw`'s predecessor, given that the coherence message (if any) is not skipped. -/
theorem pin_of_A {s : St} {a : Address} {tw : Ts} {P : List Ts} {w : Word}
    (hlo : TermPlant.LowOwn s a tw) (hA : WinA s a tw) (hCA : TermLiveProps.CohAt s.mem s.vs)
    (hnp : ∀ m0, s.mem[s.vs.coh a]? = some m0 → m0.loc = a → s.vs.coh a ∉ P)
    (hown : ∀ t m, t ∈ s.promises → s.mem[t]? = some m → m.loc = a → t ∈ P)
    (habove : ∀ t m, tw < t → s.mem[t]? = some m → m.loc = a → t ∈ P)
    (hL : LatestNP s.mem P a w) : PredAt s.mem a tw w := by
  obtain ⟨t, m, htP, hm, hl, hw, hlast⟩ := hL
  obtain ⟨mt, hmt, hlt⟩ := hlo.2.1
  have htw : t < tw := by
    rcases Nat.lt_or_ge t tw with h | h
    · exact h
    · rcases Nat.lt_or_eq_of_le h with h | h
      · exact absurd (habove t m h hm hl) htP
      · rw [← h] at htP; exact absurd (hown tw mt hlo.1 hmt hlt) htP
  refine ⟨t, m, htw, hm, hl, hw, fun t' m' h1 h2 hm' hl' => ?_⟩
  have hc' : t' ≤ s.vs.coh a := by
    rcases hA t' m' hm' hl' (Nat.le_of_lt h2) with h | h
    · exact absurd (hlo.2.2 t' m' h hm' hl') (Nat.not_le.2 h2)
    · rw [hl'] at h; exact h
  rcases hCA a with h0 | ⟨m0, h0, hl0⟩
  · rw [h0] at hc'; exact absurd (Nat.lt_of_lt_of_le h1 hc') (Nat.not_lt_zero _)
  · exact hnp m0 h0 hl0 (hlast _ m0 (Nat.lt_of_lt_of_le h1 hc') h0 hl0)

/-- **`gd_itemQ` under (A)** (no fp clause): the drop entry `g` of a foreign store gives a credited
item at holder `tP` whose K units are pinned at `PredAt`, given at every K unit (A), that the
owner's coherence message there (if any) is no outstanding promise of anyone (`OwnCohNoPromAny`), that own
promises are skipped and that every message above the unit's lowest own promise is skipped. -/
theorem gd_itemA {Eg : GEnv} {c : Cfg} {j k : Nat} {thj thk : TTh} {Sj Sk : AllocLabel → Prop}
    {cr : Ts → Res} {l : AllocLabel} {cl : Cell} {g : TermPiece.GdE} {tP : Ts} {mh : Msg}
    {us : List Acc} {K : Nat → Bool}
    (hP : PromsOK Eg c) (hj : c.ths[j]? = some thj) (hk : c.ths[k]? = some thk) (hsh : Eg.Shared l)
    (hc : (Cut Eg j Sj).sto l = some cl) (hgl : g.l = l)
    (hg : TermPiece.GdOK (Cut Eg k Sk) (stOf c.mem c.pairs thk) g) (hnr : noOR g.S = true)
    (hus : accs g.S = some us)
    (hm : c.mem[tP]? = some mh) (hlab : mh.loc.label = l)
    (hlow : TermPlant.LowOwn (stOf c.mem c.pairs thj) mh.loc tP)
    (hnw : ¬ WordUnit (Cut Eg j Sj) mh.loc) (h1 : g.b ≤ mh.loc.offset) (h2 : mh.loc.offset < g.b + nWords us)
    (hR : g.R ≤ cr tP) (hCA : TermLiveProps.CohAt c.mem thj.vs)
    (hK : ∀ i o tw', K i = true → InAcc us i o → TermPlant.LowOwn (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩ tw' →
      g.L o = true ∧ WinA (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩ tw' ∧
      (∀ m0, c.mem[thj.vs.coh ⟨l, g.b + o⟩]? = some m0 → m0.loc = ⟨l, g.b + o⟩ →
        thj.vs.coh ⟨l, g.b + o⟩ ∉ allProms c) ∧
      (∀ t m, t ∈ thj.promises → c.mem[t]? = some m → m.loc = ⟨l, g.b + o⟩ →
        t ∈ PromAt (Cut Eg j Sj) (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩) ∧
      (∀ t m, tw' < t → c.mem[t]? = some m → m.loc = ⟨l, g.b + o⟩ →
        t ∈ PromAt (Cut Eg j Sj) (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩)) :
    TermOverCr.CrItemQ (Cut Eg j Sj) (stOf c.mem c.pairs thj) cr l cl (tP, g.b, g.S, g.ws, g.R, K) := by
  obtain ⟨c1, hc1, -, -, hpc, hwc, hlat, hv⟩ := hg
  have e1 : (Cut Eg k Sk).sto l = Eg.sto l := TermOverCr4.cutSto_sh hsh
  have e2 : (Cut Eg j Sj).sto l = Eg.sto l := TermOverCr4.cutSto_sh hsh
  rw [hgl, e1, ← e2, hc] at hc1
  cases hc1
  have hlen : g.ws.length = nWords us := Option.some.inj (hwc.symm.trans (wc_of_accs hus))
  refine ⟨mh, us, hm, hlab, hlow, hnw, hpc.1, hpc.2.1, hus, h1, h2, hlen,
    ValOfR_transferS (InclS_cut Eg k j Sk Sj) hnr hv, hR, fun i o w tw' hKi hio hw hl => .inl ?_⟩
  obtain ⟨hL, hA, hnp, hown, hab⟩ := hK i o tw' hKi hio hl
  have hiff := fun t => TermOverCr4.promAt_sh_iff (o := g.b + o) (Sj := Sj) (Sk := Sk) hP hj hk hsh t
  have hLat : LatestNP c.mem (PromAt (Cut Eg k Sk) (stOf c.mem c.pairs thk) ⟨l, g.b + o⟩) ⟨l, g.b + o⟩ w := by
    have := hlat o w hL hw
    rw [hgl] at this
    exact this
  exact pin_of_A (s := stOf c.mem c.pairs thj) hl hA hCA
    (fun m0 h0 hl0 h => hnp m0 h0 hl0 ((hP k thk hk _).1 (TermOverCr4.promAt_sub h)))
    (fun t m a b c' => (hiff t).1 (hown t m a b c')) (fun t m a b c' => (hiff t).1 (hab t m a b c')) hLat

end TermGuardA
#print axioms TermGuardA.pin_of_A
#print axioms TermGuardA.gd_itemA
