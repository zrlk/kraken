import WeakCore.TermKPinSide
import WeakCore.TermPromStep
/-! the predicted-unit (`PredU`) arm of the (A) pin (namespace
TermGuardA).  Route-independent: about one credited item (`CrItemQ`), no list, no guard, no `stoW`.
At a predicted unit `PromAt` keeps only promises above the first write (`AboveFW`):
* the unit's lowest own promise `tw` IS the first write: it is not skipped, so the latest unskipped
  message is `tw` itself and the item pins `tw`'s own word (`CrItemQ`'s `.inr` form);
* otherwise every own promise there lies above the first write and is skipped, as off `PredU`. -/
namespace TermGuardA
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermPool
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- The first write is not above itself (first writes are unique). -/
theorem not_aboveFW_self {mem : Memory} {a : Address} {tw : Ts} (h : FirstW mem a tw) :
    ¬ AboveFW mem a tw := by
  rintro ⟨h0, ⟨⟨m0, hm0, hl0, hv0⟩, -⟩, hlt⟩
  exact hv0 (h.2 h0 m0 hlt hm0 hl0)

/-- A first write lies at or below any non-placeholder message at the unit. -/
theorem firstW_le {mem : Memory} {a : Address} {h t : Ts} {m : Msg} (hf : FirstW mem a h)
    (hm : mem[t]? = some m) (hl : m.loc = a) (hv : m.val ≠ .undef) : h ≤ t := by
  rcases Nat.lt_or_ge t h with hlt | hge
  · exact absurd (hf.2 t m hlt hm hl) hv
  · exact hge

/-- **The first-write pin**: if the lowest own promise `tw` is not skipped and everything above it
is, the latest unskipped word is `tw`'s own. -/
theorem pin_first {s : St} {a : Address} {tw : Ts} {P : List Ts} {w : Word}
    (hlo : TermPlant.LowOwn s a tw) (hnP : tw ∉ P)
    (habove : ∀ t m, tw < t → s.mem[t]? = some m → m.loc = a → t ∈ P)
    (hL : LatestNP s.mem P a w) : ∃ m, s.mem[tw]? = some m ∧ mw m = w := by
  obtain ⟨t, m, htP, hm, hl, hw, hlast⟩ := hL
  obtain ⟨mt, hmt, hlt⟩ := hlo.2.1
  rcases Nat.lt_trichotomy t tw with h | h | h
  · exact absurd (hlast tw mt h hmt hlt) hnP
  · subst h; exact ⟨m, hm, hw⟩
  · exact absurd (habove t m h hm hl) htP

/-- **The two cases at a predicted unit**: the lowest own promise is the first write and is not
skipped, or every own promise at the unit is skipped. -/
theorem predU_cases {E : TEnv} {s : St} {a : Address} {tw : Ts} (hv : ¬ VisU E a) (hq : PredU E a)
    (hlo : TermPlant.LowOwn s a tw)
    (hnu : ∀ t m, t ∈ s.promises → s.mem[t]? = some m → m.val ≠ .undef) :
    (FirstW s.mem a tw ∧ tw ∉ PromAt E s a) ∨
      ∀ t m, t ∈ s.promises → s.mem[t]? = some m → m.loc = a → t ∈ PromAt E s a := by
  obtain ⟨mt, hmt, hlt⟩ := hlo.2.1
  obtain ⟨h, hf⟩ := TermPromStep.firstW_of_exists tw mt hmt hlt (hnu tw mt hlo.1 hmt)
  rcases Nat.lt_or_eq_of_le (firstW_le hf hmt hlt (hnu tw mt hlo.1 hmt)) with hlt2 | heq
  · refine .inr fun t m ht hm hl => (mem_PromAt_pred hv hq).2 ⟨List.mem_append_left _ ht, h, hf, ?_⟩
    exact Nat.lt_of_lt_of_le hlt2 (hlo.2.2 t m ht hm hl)
  · subst heq
    exact .inl ⟨hf, fun hin => not_aboveFW_self hf ((mem_PromAt_pred hv hq).1 hin).2⟩

/-- **`gd_itemA` with the predicted-unit arm**: at each `K` unit either the (A) bundle (`.inl` pin,
`pin_of_A`) or the lowest own promise is an unskipped first write at a predicted unit (`.inr` pin,
`pin_first`); in both cases every message above it is skipped. -/
theorem gd_itemAQ {Eg : GEnv} {c : Cfg} {j k : Nat} {thj thk : TTh} {Sj Sk : AllocLabel → Prop}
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
      g.L o = true ∧
      (∀ t m, tw' < t → c.mem[t]? = some m → m.loc = ⟨l, g.b + o⟩ →
        t ∈ PromAt (Cut Eg j Sj) (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩) ∧
      ((WinA (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩ tw' ∧
        (∀ m0, c.mem[thj.vs.coh ⟨l, g.b + o⟩]? = some m0 → m0.loc = ⟨l, g.b + o⟩ →
          thj.vs.coh ⟨l, g.b + o⟩ ∉ allProms c) ∧
        (∀ t m, t ∈ thj.promises → c.mem[t]? = some m → m.loc = ⟨l, g.b + o⟩ →
          t ∈ PromAt (Cut Eg j Sj) (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩)) ∨
       (PredU (Cut Eg j Sj) ⟨l, g.b + o⟩ ∧ FirstW c.mem ⟨l, g.b + o⟩ tw' ∧
        tw' ∉ PromAt (Cut Eg j Sj) (stOf c.mem c.pairs thj) ⟨l, g.b + o⟩))) :
    TermOverCr.CrItemQ (Cut Eg j Sj) (stOf c.mem c.pairs thj) cr l cl (tP, g.b, g.S, g.ws, g.R, K) := by
  obtain ⟨c1, hc1, -, -, hpc, hwc, hlat, hv⟩ := hg
  have e1 : (Cut Eg k Sk).sto l = Eg.sto l := TermOverCr4.cutSto_sh hsh
  have e2 : (Cut Eg j Sj).sto l = Eg.sto l := TermOverCr4.cutSto_sh hsh
  rw [hgl, e1, ← e2, hc] at hc1
  cases hc1
  have hlen : g.ws.length = nWords us := Option.some.inj (hwc.symm.trans (wc_of_accs hus))
  refine ⟨mh, us, hm, hlab, hlow, hnw, hpc.1, hpc.2.1, hus, h1, h2, hlen,
    ValOfR_transferS (InclS_cut Eg k j Sk Sj) hnr hv, hR, fun i o w tw' hKi hio hw hl => ?_⟩
  obtain ⟨hL, hab, hbr⟩ := hK i o tw' hKi hio hl
  have hiff := fun t => TermOverCr4.promAt_sh_iff (o := g.b + o) (Sj := Sj) (Sk := Sk) hP hj hk hsh t
  have hLat : LatestNP c.mem (PromAt (Cut Eg k Sk) (stOf c.mem c.pairs thk) ⟨l, g.b + o⟩) ⟨l, g.b + o⟩ w := by
    have := hlat o w hL hw
    rw [hgl] at this
    exact this
  have hab' := fun t m a b c' => (hiff t).1 (hab t m a b c')
  rcases hbr with ⟨hA, hnp, hown⟩ | ⟨hq, hfw, hnP⟩
  · exact .inl (pin_of_A (s := stOf c.mem c.pairs thj) hl hA hCA
      (fun m0 h0 hl0 h => hnp m0 h0 hl0 ((hP k thk hk _).1 (TermOverCr4.promAt_sub h)))
      (fun t m a b c' => (hiff t).1 (hown t m a b c')) hab' hLat)
  · exact .inr ⟨hq, hfw, pin_first (s := stOf c.mem c.pairs thj) hl (fun h => hnP ((hiff tw').2 h)) hab' hLat⟩

end TermGuardA
#print axioms TermGuardA.not_aboveFW_self
#print axioms TermGuardA.pin_first
#print axioms TermGuardA.predU_cases
#print axioms TermGuardA.gd_itemAQ
