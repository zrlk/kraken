import WeakCore.TermNoBufOwn
import WeakCore.TermPlantF

/-!
# TermBufPubT: the thread-step post-publish `bufInit` exclusion (runAgree)

`TermPlantF.BufInitPubTR` (the `hZo` of the thread-step typed runs at `PubZO`) holds from the raw
certificate-window hypotheses: an own cell of the post-step environment with a frontier is a start cell of the
promiser's cut (`post_pfr_sto`), or the step publishes it, and in both cases `TermNoBufOwn.noBufT_pub`
rules out a `bufInit` after the run's publish.
-/

namespace TermBufPubT
variable {Sp : TermRun.Cfg → TermRun.Cfg → Prop}
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv TermSound TermMem TermStep TermCut TermSys
  TermTyped TermMain TermPlantF TermCertScope
open WeakMem (Msg Memory Address VState Ts Arch AllocLabel)

/-- A fencing op (`publish`, `region`, `intoRgn`) naming the stepper's own cell is the step's publish
(`PubStepOf`): the reference's offset `0` is an instance of `PubStepOf`'s `g'`. -/
theorem pubStep_of {Eg : GEnv} {i : Nat} {th : TTh} {l : AllocLabel} {cl : Cell}
    (h : TermOwnG0Defs.PubAt th l) (hs : Eg.sto l = some cl) (ho : cl.owner = some i) : PubStepOf Eg i th l :=
  let ⟨a, rt, ws, ad, h1, h2, h3, h4⟩ := h
  ⟨cl, a, rt, ws, ad, 0, hs, ho, h1, h2, h3, h4⟩

/-- (shared) **A cell of the post-step environment with a frontier** is a start cell of the stepper's
cut with that frontier (the footprint keeps the frontier of a start cell, fresh cells have none), or
the step sets the frontier, which is the step's publish (`PfrG`). -/
theorem post_pfr_sto {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop} {c0 : Cfg}
    {c c' : Cfg} {Eg : GEnv} {Tot HP : Nat → Res} {HS : Res} {cr db : Nat → Ts → Res} {i : Nat}
    {th : TTh} {r : Memory × List Ts × TTh} {S : AllocLabel → Prop} {η : TEnv} {E' : TEnv}
    (X : TCtxX p k arch Sp Init MintOK c0 c c' Eg Tot HP HS cr db i th r) (hCE : CE η = Cut Eg i S)
    (hF : EFoot (gOf p k arch c i) (CE η) E' (stOf c.mem c.pairs th) (stOf r.1 r.2.1 r.2.2))
    (hPfrP : PfrG { gOf p k arch c i with pf := fun l => TermOwnG0Defs.PubAt th l } (CE η) E')
    {l : AllocLabel} {cl : Cell} {f : Ts} (hcl : E'.sto l = some cl) (hf : E'.pfr l = some f) :
    (Eg.sto l = some cl ∧ Eg.pfr l = some f) ∨ PubStepOf Eg i th l ∨
      (FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc l ∧ (cl.ty.devMemCellOK = true ∨
        ∃ K e, cl.ty = .array (.lit K) e ∧ e.devMemCellOK = true ∧ K ≤ E'.ini l ∧ K ≤ E'.rini l)) := by
  rcases hF.2.2.2.2.2.1 l with e2 | ⟨hn, F, eF, -, -, ⟨cc, hcc, hoc⟩, -⟩ | ⟨-, -, hs0⟩ |
      ⟨hfr4, -, -, -, -, -, -, -, -, -, hdv⟩
  · have hpf : Eg.pfr l = some f := by
      have h := e2.symm.trans hf
      rw [hCE] at h
      exact h
    rcases hF.2.2.1 l with es | ⟨hfr, -⟩
    · rw [es, hCE] at hcl
      exact .inl ⟨cutSto_sub hcl, hpf⟩
    · have h := (X.inv.gfresh X.hth r.2.2.nalloc l hfr).2.2
      rw [hpf] at h
      cases h
  · have hpub : TermOwnG0Defs.PubAt th l :=
      hPfrP l (by rw [hcc]; exact fun e => by cases e) (by rw [eF, hn]; exact fun e => by cases e)
    rw [hCE] at hcc hoc
    exact .inr (.inl (pubStep_of hpub (cutSto_sub hcc) hoc))
  · rw [hs0] at hcl
    cases hcl
  · exact .inr (.inr ⟨hfr4, hdv cl hcl⟩)

/-- (Dev, R2) A device cell type (`devMemCellOK`: fixed-width leaves and pairs) has no array at any
offset. -/
theorem atOff_devArr {t : Ty} {o : Nat} {u : Ty} (h : AtOff t o u) :
    t.devMemCellOK = true → ∀ N U, u ≠ .array (.lit N) U := by
  induction h with
  | here _ => intro hd N U e; subst e; simp [Ty.devMemCellOK] at hd
  | fst _ ih => intro hd; simp only [Ty.devMemCellOK, Bool.and_eq_true] at hd; exact ih hd.1
  | snd _ _ ih => intro hd; simp only [Ty.devMemCellOK, Bool.and_eq_true] at hd; exact ih hd.2
  | elem _ _ _ _ => intro hd; simp [Ty.devMemCellOK] at hd
  | mu _ _ _ _ => intro hd; simp [cl, Ty.devMemCellOK] at hd
  | fold _ _ _ _ _ => intro _ N U e; simp [cl] at e

/-- **`BufInitPubTR` holds**, from the thread-step certificate-window hypotheses. -/
theorem bufInitPubTR_of [TermTyped.WrIniC] {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {MintOK : Res → Prop}
    {c0 : Cfg} (hV0 : TermViewInv.ViewInvR p k arch Sp c0) [ProgRetIall p] [TermA4.ProgCkWC p] (hP : ProgT p)
    (hsc : CertScopeC p k arch Sp Init MintOK c0) (hw : CertWinC p k arch Sp Init MintOK c0) (hPS : PwSkel)
    (hSub : PwSubS) (hSig : PwSig) : BufInitPubTR p k arch Sp Init MintOK c0 := by
  intro c c' Eg Tot HP HS cr db i th r S ρ η cx Rf Rs E' Tot' HP' HS' C F cr' db' δ X Y Z hPfrP hS c1 th1 c1' c3 th3
    l cl f h1 hth1 hpub hs h2 hc3 hth3 hcl ho hf hA
  have hCE : CE η = Cut Eg i S := Y.1
  have hF := Z.1
  have htid : E'.tid = i := by rw [hF.2.1, hCE]; rfl
  -- (R4b-A) a device array created and published in this step (no start cell): P-C at `c'`
  by_cases hda : FreshIn (gOf p k arch c i) th.nalloc r.2.2.nalloc l ∧
      ∃ K e, cl.ty = .array (.lit K) e ∧ e.devMemCellOK = true
  · obtain ⟨hfr, K, e, hT, hd⟩ := hda
    exact TermNoBufOwn.noBufT_devArr hV0 hP X Y (Z.toC Rf Rs (HP i + HS) (cr i) (db i)) hPfrP hS
      (hsc X c (.refl _) (TermGlob.certified_back (TermMain.stepA_solo X.hc' (.refl _)) X.cert))
      (fun c2 h0 hc0 => TermOwnK5.winQC hsc hw X hS c2 (TermMain.stepA_solo X.hc' h0) hc0)
      ⟨hfr, by rw [hf]; exact Option.some_ne_none _, cl, K, e, hcl, hT, hd⟩ hPS hSub hSig c3
      (TermGlob.solo_trans h1.toSolo (.thread hs h2)) hc3 th3 hth3
  obtain ⟨cl0, hsto, hoi⟩ : ∃ cl0, Eg.sto l = some cl0 ∧ cl0.owner = some i := by
    rcases post_pfr_sto X hCE hF hPfrP hcl hf with ⟨h, -⟩ | ⟨cl0, -, -, -, -, -, hs0, ho0, -⟩ | ⟨hfr4, hdv⟩
    · exact ⟨cl, h, by rw [ho, htid]⟩
    · exact ⟨cl0, hs0, ho0⟩
    · rcases hdv with hdv | ⟨K, e, hK, hdc, -, -⟩
      · obtain ⟨o, N, U, hat⟩ := hA
        exact (atOff_devArr hat hdv N U rfl).elim
      · exact absurd ⟨hfr4, K, e, hK, hdc⟩ hda
  exact TermNoBufOwn.noBufT_pub (hV0 := hV0) hP hsc hw X hsto (.inl hoi) h1.toSolo hth1 hpub hs h2 hc3 hth3 hPS hSub hSig

end TermBufPubT

#print axioms TermBufPubT.pubStep_of
#print axioms TermBufPubT.post_pfr_sto
#print axioms TermBufPubT.bufInitPubTR_of
