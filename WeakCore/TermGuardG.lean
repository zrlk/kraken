import WeakCore.TermOverCrDefs

/-! # TermGuardG: the owner's credited cover over a guard parameter

`OverCrE`/`OverCrG` fix the cover's guard to the window `WinG`.  Here the guard is a parameter
`G E s l cl o tw`; `OverCrEG`/`OverCrGG` are the covers at `G`, and at the window instance
`winGg` they are `OverCrE`/`OverCrG` by unfolding.  `GuardOK G` collects what the own-cover
proofs use of the guard:
* `back`: the guard at a unit transports back along a step that keeps the pre-step messages,
  adds no promise, does not raise the coherence at the unit and keeps its footprint promises;
* `win`: the guard gives the re-pin window `TermPiece.WinGU`;
* `cut`: the guard at a cut does not read the cut's `seen`.
-/

namespace TermGuardG
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- A cover guard at a unit `⟨l, o⟩` of cell `cl` and bound `tw`. -/
abbrev Guard := TEnv → St → AllocLabel → Cell → Nat → Ts → Prop

/-- Window condition (A) at the unit `⟨l, o⟩`: every message there up to `tw` is an own promise
or seen. -/
def WinAU (s : St) (l : AllocLabel) (o : Nat) (tw : Ts) : Prop :=
  ∀ t m, s.mem[t]? = some m → m.loc = ⟨l, o⟩ → t ≤ tw → t ∈ s.promises ∨ t ≤ s.vs.coh m.loc

/-- The re-pin window gives (A). -/
theorem winAU_of_winGU {E : TEnv} {s : St} {l : AllocLabel} {o : Nat} {tw : Ts}
    (h : TermPiece.WinGU E s l o tw) : WinAU s l o tw := h

/-- What the own-cover proofs use of a guard. -/
structure GuardOK (G : Guard) : Prop where
  back : ∀ {E E' : TEnv} {s s' : St} {l : AllocLabel} {cl : Cell} {o : Nat} {tw : Ts},
    (∀ t, t < s.mem.size → s'.mem[t]? = s.mem[t]?) → (∀ t, t ∈ s'.promises → t ∈ s.promises) →
    s'.vs.coh ⟨l, o⟩ ≤ s.vs.coh ⟨l, o⟩ →
    (∀ t m, t ∈ FpAt E ⟨l, 0⟩ → s.mem[t]? = some m → m.loc = ⟨l, o⟩ → t ∈ FpAt E' ⟨l, 0⟩) →
    G E' s' l cl o tw → G E s l cl o tw
  win : ∀ {E : TEnv} {s : St} {l : AllocLabel} {cl : Cell} {o : Nat} {tw : Ts},
    G E s l cl o tw → TermPiece.WinGU E s l o tw
  cut : ∀ {X : GEnv} {i : Nat} {S S' : AllocLabel → Prop} {s : St} {l : AllocLabel} {cl : Cell} {o : Nat}
    {tw : Ts}, G (Cut X i S) s l cl o tw → G (Cut X i S') s l cl o tw

/-- A guard gives (A). -/
theorem GuardOK.winA {G : Guard} (hG : GuardOK G) {E : TEnv} {s : St} {l : AllocLabel} {cl : Cell}
    {o : Nat} {tw : Ts} (h : G E s l cl o tw) : WinAU s l o tw :=
  winAU_of_winGU (hG.win h)

/-- (A) transports back along such a step. -/
theorem winAU_back {s s' : St} {l : AllocLabel} {o : Nat} {tw : Ts}
    (hpre : ∀ t, t < s.mem.size → s'.mem[t]? = s.mem[t]?) (hsub : ∀ t, t ∈ s'.promises → t ∈ s.promises)
    (hcoh : s'.vs.coh ⟨l, o⟩ ≤ s.vs.coh ⟨l, o⟩) (h : WinAU s' l o tw) : WinAU s l o tw := by
  intro t m hm hl ht
  have ht' : t < s.mem.size := TermPiece.lt_size_of_some hm
  by_cases hin : t ∈ s.promises
  · exact .inl hin
  rcases h t m (by rw [hpre t ht']; exact hm) hl ht with h1 | h1
  · exact absurd (hsub t h1) hin
  · exact .inr (by rw [hl] at h1 ⊢; exact Nat.le_trans h1 hcoh)

/-- The window instance. -/
abbrev winGg : Guard := fun E s l _ => TermOverCr.WinG E s l

/-- The window is a guard. -/
theorem guardOK_winG : GuardOK winGg where
  back := fun hpre hsub hcoh hfp h =>
    ⟨winAU_back hpre hsub hcoh h.1, fun t m ht hm hl =>
      h.2 t m (hfp t m ht hm hl) (by rw [hpre t (TermPiece.lt_size_of_some hm)]; exact hm) hl⟩
  win := fun h => h.1
  cut := fun h => h

/-- The credited cover at guard `G`, its item list hidden (`OverCrE` at `winGg`). -/
def OverCrEG (G : Guard) (E : TEnv) (s : St) (cr : Ts → Res) (l : AllocLabel) (c : Cell) : Prop :=
  ∃ Gs : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool)),
    TermOverCr.OverCrL E s cr l c (G E s l c) Gs ∧ TermOverCr.HolderLow s l Gs

/-- Every thread's own frontier cells carry the credited cover at guard `G`, at every cut
(`OverCrG` at `winGg`). -/
def OverCrGG (G : Guard) (Eg : GEnv) (c : Cfg) (cr : Nat → Ts → Res) : Prop :=
  ∀ i th (S : AllocLabel → Prop), c.ths[i]? = some th → ∀ l cl, (Cut Eg i S).sto l = some cl →
    cl.owner = some i → Eg.pfr l ≠ none → OverCrEG G (Cut Eg i S) (stOf c.mem c.pairs th) (cr i) l cl

/-- A cover with a guard is one with any narrower guard. -/
theorem overCrL_guard {E : TEnv} {s : St} {cr : Ts → Res} {l : AllocLabel} {c : Cell} {G1 G2 : Nat → Ts → Prop}
    {Gs : List (Ts × Nat × Ty × List Word × Res × (Nat → Bool))} (h : TermOverCr.OverCrL E s cr l c G1 Gs)
    (hG : ∀ o tw, G2 o tw → G1 o tw) : TermOverCr.OverCrL E s cr l c G2 Gs :=
  ⟨h.1, h.2.1, fun o tw h1 h2 h3 h4 h5 => h.2.2.1 o tw h1 h2 h3 (hG o tw h4) h5, h.2.2.2.1, h.2.2.2.2⟩

/-- The cover at a cut does not read the cut's `seen`. -/
theorem overCrEG_cut {G : Guard} (hG : GuardOK G) {X : GEnv} {i : Nat} {S S' : AllocLabel → Prop} {s : St}
    {cr : Ts → Res} {l : AllocLabel} {c : Cell} (h : OverCrEG G (Cut X i S) s cr l c) :
    OverCrEG G (Cut X i S') s cr l c := by
  obtain ⟨Gs, hL, hH⟩ := h
  have hL' : TermOverCr.OverCrL (Cut X i S') s cr l c (G (Cut X i S) s l c) Gs := hL
  exact ⟨Gs, overCrL_guard hL' fun _ _ h => hG.cut h, hH⟩

theorem overCrEG_winG {E : TEnv} {s : St} {cr : Ts → Res} {l : AllocLabel} {c : Cell} :
    OverCrEG winGg E s cr l c ↔ TermOverCr.OverCrE E s cr l c := Iff.rfl

theorem overCrGG_winG {Eg : GEnv} {c : Cfg} {cr : Nat → Ts → Res} :
    OverCrGG winGg Eg c cr ↔ TermOverCr.OverCrG Eg c cr := Iff.rfl

end TermGuardG

#print axioms TermGuardG.guardOK_winG
#print axioms TermGuardG.overCrGG_winG
