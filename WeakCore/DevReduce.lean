import WeakCore.TermMain
import WeakCore.TermPtrStab
import WeakCore.TermK2aLabsV
import WeakCore.TermPromAlloc
import WeakCore.TermBNamed
import WeakCore.TermTyped
import WeakCore.TermInit
/-! # DevReduce: with `nDev = 0` every device clause is its pre-device form. -/
namespace DevReduce
open CoreLang CoreTerm CoreTyping TermRun TermSound TermStep TermCut TermSys TermMain
open WeakMem (AllocLabel Ts)

private theorem nd {η : TEnv} (h : η.nDev = 0) (l : AllocLabel) : ¬ (η.devLo ≤ l ∧ l < η.devLo + η.nDev) :=
  TEnv.not_devL_of_nDev h l

private theorem or3 {A B C : Prop} (h : ¬ C) : (A ∨ B ∨ C) ↔ (A ∨ B) :=
  ⟨fun x => x.elim .inl fun y => y.elim .inr fun z => absurd z h, fun x => x.elim .inl fun y => .inr (.inl y)⟩

/-- `or3` with a trailing code-label disjunct kept. -/
private theorem or4 {A B C D : Prop} (h : ¬ C) : (A ∨ B ∨ C ∨ D) ↔ (A ∨ B ∨ D) :=
  ⟨fun x => x.elim .inl fun y => y.elim (fun b => .inr (.inl b)) fun z => z.elim (fun c => absurd c h) fun d => .inr (.inr d),
   fun x => x.elim .inl fun y => y.elim (fun b => .inr (.inl b)) fun d => .inr (.inr (.inr d))⟩

/-- `Ext`: the device clauses are the range equality alone. -/
theorem Ext_of_nDev {η η' : TEnv} (h0 : η.nDev = 0) :
    Ext η η' ↔ (Coh η' ∧ η'.wit = η.wit ∧ η'.prog = η.prog ∧ η'.tid = η.tid ∧
      (∀ l c, η.sto l = some c → η'.sto l = some c) ∧ (∀ l, η.ini l ≤ η'.ini l) ∧
      (∀ l f, η.pfr l = some f → η'.pfr l = some f) ∧ (∀ l, η.seen l → η'.seen l) ∧
      (∀ l B, η.box l = some B → η'.box l = some B) ∧ η.rid ≤ η'.rid ∧ CohR η' ∧
      (∀ l, η.rini l ≤ η'.rini l) ∧ η'.devOf = η.devOf) ∧ η'.devLo = η.devLo ∧ (η'.nDev, η'.wal) = (η.nDev, η.wal) := by
  unfold Ext
  constructor
  · rintro ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15, -, -, -⟩
    exact ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, a14, a15⟩
  · rintro ⟨⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩, a14, a15⟩
    exact ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13, a14, a15,
      fun l _ _ _ hl => nd h0 l hl, fun l _ _ _ hl => nd h0 l hl, fun l hl => absurd hl (nd h0 l)⟩

/-- `EnvOK`: `DevFree` is free. -/
theorem EnvOK_of_nDev {p : Prog} {η : TEnv} (h0 : η.nDev = 0) : EnvOK p η ↔ η.prog = p ∧ Coh η ∧ CohR η :=
  ⟨fun h => ⟨h.1, h.2.1, h.2.2.1⟩, fun h => ⟨h.1, h.2.1, h.2.2, DevFree.of_nDev h0⟩⟩

/-- `FreshLP`: the range clause is free. -/
theorem FreshLP_of_nDev {g : G} {E : TEnv} {s : St} (h0 : E.nDev = 0) :
    FreshLP g E s ↔ (∀ j, s.nalloc ≤ j →
      E.sto (freshLabel g.lbase g.n g.i j) = none ∧
      (∀ (t : Nat) (m : WeakMem.Msg), s.mem[t]? = some m → m.loc.label = freshLabel g.lbase g.n g.i j → t ∈ s.promises) ∧
      E.ini (freshLabel g.lbase g.n g.i j) = 0 ∧ E.rini (freshLabel g.lbase g.n g.i j) = 0 ∧
      E.pfr (freshLabel g.lbase g.n g.i j) = none) ∧ PrivCoh E s :=
  ⟨fun h => ⟨h.1, h.2.1⟩, fun h => ⟨h.1, h.2, .inl h0⟩⟩

/-- `Insp`/`InspM`/`LPGood`/`LPGoodV`/`QV`/`Alloc`: the `DevL` disjunct is empty. -/
theorem Insp_of_nDev {η : TEnv} {l : AllocLabel} {v : Ts} (h0 : η.nDev = 0) :
    Insp η l v ↔ (∃ c f, η.sto l = some c ∧ η.pfr l = some f ∧ (η.seen l ∨ f ≤ v)) ∨
      (∃ B, η.box l = some B ∧ ((η.seen l ∧ ∃ f, η.pfr l = some f ∧ B.fr ≤ f) ∨ B.fr ≤ v)) ∨ l < η.prog.length := by
  unfold Insp; exact or4 (TEnv.not_devL_of_nDev h0 l)

theorem InspM_of_nDev {η : TEnv} {l : AllocLabel} {v : Ts} (h0 : η.nDev = 0) :
    InspM η l v ↔ (∃ c f, η.sto l = some c ∧ η.pfr l = some f ∧ f ≤ v) ∨ (∃ B, η.box l = some B ∧ B.fr ≤ v) ∨
      l < η.prog.length := by
  unfold InspM; exact or4 (TEnv.not_devL_of_nDev h0 l)

theorem LPGood_of_nDev {η : TEnv} {l : AllocLabel} (h0 : η.nDev = 0) :
    TermTyped.LPGood η l ↔ (∃ c f, η.sto l = some c ∧ η.pfr l = some f) ∨ (∃ B, η.box l = some B) ∨
      l < η.prog.length := by
  unfold TermTyped.LPGood; exact or4 (TEnv.not_devL_of_nDev h0 l)

theorem LPGoodV_of_nDev {η : TEnv} {l : AllocLabel} {v : Ts} (h0 : η.nDev = 0) :
    TermPromAlloc.LPGoodV η l v ↔
      (∃ c f, η.sto l = some c ∧ η.pfr l = some f ∧ (η.seen l ∨ f ≤ v)) ∨ (∃ B, η.box l = some B) ∨
        l < η.prog.length := by
  unfold TermPromAlloc.LPGoodV; exact or4 (TEnv.not_devL_of_nDev h0 l)

theorem QV_of_nDev {η : TEnv} {l : AllocLabel} {v : Ts} (h0 : η.nDev = 0) :
    TermK2aLabsV.QV η l v ↔ (∃ f, η.pfr l = some f ∧ (η.seen l ∨ f ≤ v)) ∨ (∃ B, η.box l = some B) ∨
      l < η.prog.length := by
  unfold TermK2aLabsV.QV; exact or4 (TEnv.not_devL_of_nDev h0 l)

theorem Alloc_of_nDev {η : TEnv} {l : AllocLabel} (h0 : η.nDev = 0) :
    TermBNamed.Alloc η l ↔ (∃ c, η.sto l = some c) ∨ (∃ B, η.box l = some B) ∨ l < η.prog.length := by
  unfold TermBNamed.Alloc; exact or4 (TEnv.not_devL_of_nDev h0 l)

theorem GAlloc_of_nDev {Eg : GEnv} {l : AllocLabel} (h0 : Eg.nDev = 0) :
    TermBNamed.GAlloc Eg l ↔ (∃ c, Eg.sto l = some c) ∨ (∃ B, Eg.box l = some B) ∨ l < Eg.prog.length := by
  unfold TermBNamed.GAlloc
  exact or4 fun ⟨h1, h2⟩ => by rw [h0, Nat.add_zero] at h2; exact absurd h1 (Nat.not_le.2 h2)

/-- `Foot`: the `¬ DevL` conjunct is free. -/
theorem Foot_of_nDev {g : G} {E E' : TEnv} {s s' : St} (h0 : E.nDev = 0) :
    Foot g E E' s s' ↔ EFootP g E E' s s' ∧ ∀ l, FreshIn g s.nalloc s'.nalloc l →
      E.sto l = none ∧ E.box l = none ∧ E.ini l = 0 ∧ E.pfr l = none := by
  unfold Foot
  exact ⟨fun ⟨a, b⟩ => ⟨a, fun l hl => (b l hl).imp_right fun h => h.imp_right fun h => h.imp_right fun h => h.1⟩,
    fun ⟨a, b⟩ => ⟨a, fun l hl => let x := b l hl; ⟨x.1, x.2.1, x.2.2.1, x.2.2.2, TEnv.not_devL_of_nDev h0 l⟩⟩⟩

/-- `EnvLbl`/`LblSto`/`ThLbl` at `DevR c` with `c.nDev = 0` are the `False` (pre-device) forms. -/
theorem DevR_of_nDev {c : Cfg} (h0 : c.nDev = 0) (l : AllocLabel) : ¬ TermPtrRts.DevR c l := by
  unfold TermPtrRts.DevR; rw [h0, Nat.add_zero]; intro ⟨h1, h2⟩; exact absurd h1 (Nat.not_le.2 h2)

theorem EnvLbl_of_nDev {Eg : GEnv} {env : Env} {c : Cfg} (h0 : c.nDev = 0) :
    TermPtrRts.EnvLbl Eg env (TermPtrRts.DevR c) ↔ TermPtrRts.EnvLbl Eg env := by
  unfold TermPtrRts.EnvLbl
  constructor
  · intro h x rt ws hm w hw l hn
    rcases h x rt ws hm w hw l hn with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd h (DevR_of_nDev h0 l)
  · intro h x rt ws hm w hw l hn
    rcases h x rt ws hm w hw l hn with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact h.elim

theorem LblSto_of_nDev {Eg : GEnv} {c : Cfg} (h0 : c.nDev = 0) :
    TermPtrRts.LblSto Eg c ↔ ∀ (i : Nat) th, c.ths[i]? = some th →
      TermPtrRts.EnvLbl Eg th.env (fun l => l < Eg.prog.length) ∧
        ∀ f ∈ th.stack, TermPtrRts.EnvLbl Eg f.env (fun l => l < Eg.prog.length) := by
  have e : (fun l => TermPtrRts.DevR c l ∨ l < Eg.prog.length) = (fun l => l < Eg.prog.length) :=
    funext fun l => propext ⟨fun h => h.resolve_left (DevR_of_nDev h0 l), Or.inr⟩
  unfold TermPtrRts.LblSto
  rw [e]

theorem NonPromLbl_of_nDev {Eg : GEnv} {c : Cfg} (h0 : c.nDev = 0) :
    TermPtrStab.NonPromLbl Eg c ↔ ∀ (u : Ts) (m : WeakMem.Msg) (L : AllocLabel), c.mem[u]? = some m →
      TermPtrRts.PlantEdge Eg.sto m L → (∀ (q : Nat) (thq : TTh), c.ths[q]? = some thq → u ∉ thq.promises) →
        Eg.pfr L ≠ none ∨ Eg.box L ≠ none ∨ L < Eg.prog.length := by
  unfold TermPtrStab.NonPromLbl
  constructor
  · intro h u m L a b d
    rcases h u m L a b d with h | h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact absurd h (DevR_of_nDev h0 L)
    · exact .inr (.inr h)
  · intro h u m L a b d
    rcases h u m L a b d with h | h | h
    · exact .inl h
    · exact .inr (.inl h)
    · exact .inr (.inr (.inr h))

/-- `SysInvN`/`SysInvW` dev clauses at `nDev = 0`: `devFree` is free; `devIn` says the register map is empty. -/
theorem devFree_of_nDev {Eg : GEnv} (h0 : Eg.nDev = 0) :
    ∀ l, Eg.devLo ≤ l ∧ l < Eg.devLo + Eg.nDev → Eg.sto l = none ∧ Eg.box l = none ∧ Eg.ini l = 0 ∧ Eg.pfr l = none :=
  fun l ⟨h1, h2⟩ => by rw [h0, Nat.add_zero] at h2; exact absurd h1 (Nat.not_le.2 h2)

theorem devIn_of_nDev {Eg : GEnv} (h0 : Eg.nDev = 0) :
    (∀ r v, Eg.devOf r = some v → Eg.devLo ≤ v ∧ v < Eg.devLo + Eg.nDev) ↔ ∀ r, Eg.devOf r = none := by
  constructor
  · intro h r
    cases e : Eg.devOf r with
    | none => rfl
    | some v => have := h r v e; rw [h0, Nat.add_zero] at this; exact absurd this.1 (Nat.not_le.2 this.2)
  · intro h r v e; rw [h r] at e; cases e

/-- `InitShape` is `InitShapeD` at the empty register map (definitional). -/
theorem InitShape_eq (p : Prog) (c0 : Cfg) : TermInit.InitShape p c0 = TermInit.InitShapeD p c0 (fun _ => none) := rfl

end DevReduce

#print axioms DevReduce.Ext_of_nDev
#print axioms DevReduce.Foot_of_nDev
#print axioms DevReduce.LblSto_of_nDev
#print axioms DevReduce.NonPromLbl_of_nDev
#print axioms DevReduce.devIn_of_nDev
#print axioms DevReduce.FreshLP_of_nDev
