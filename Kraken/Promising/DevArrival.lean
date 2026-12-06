/-
Device-endpoint ordering facts of the device-access rule (`devSuccs`).

Each lemma is one row of the ordering table for a device endpoint: the view an
earlier event raises appears in the later access's bound (`devBound`), so the
later arrival timestamp is strictly above the earlier one. The lemmas are
generic over the access (`DevOp`: a device read or a device write), and the
steps between the two events are any run of the thread's event tree: views only
grow along a run (`runTree_dmono`).

Barrier kinds used: `fence .sy` (`DMB SY`, every `DMB`/`DSB` option of the
full-barrier group, x86 `MFENCE`), `fence .ld` (`DMB LD`), `fence .st`
(`DMB ST`), `fence .stAll` (`DSB ST`), acquire/release accesses, and address
dependencies. `fence .isb` is not used.
-/
import Kraken.Promising.AcqFloor
import Kraken.Promising.ReleasePrefixNT

namespace Kraken.Promising.DevArrival

open Kraken Kraken.Promising

local macro "omega_t" : tactic => `(tactic| ((try simp only [Time, View] at *); omega))

/-! ## Views grow along a run -/

/-- The views that device-endpoint ordering reads only grow. -/
structure DMono (c c' : Ctx) : Prop where
  vm : c.VMono c'
  vrNew : c.views.vrNew ≤ c'.views.vrNew
  vwOld : c.views.vwOld ≤ c'.views.vwOld
  vwOldNT : c.views.vwOldNT ≤ c'.views.vwOldNT
  vRel : c.views.vRel ≤ c'.views.vRel
  coh : ∀ l, c.views.getCoh l ≤ c'.views.getCoh l
  pcoh : ∀ p, c.views.getPcoh p ≤ c'.views.getPcoh p

theorem DMono.refl (c : Ctx) : DMono c c :=
  ⟨Ctx.VMono.refl c, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _,
    fun _ => Nat.le_refl _⟩

theorem DMono.trans {a b c : Ctx} (h₁ : DMono a b) (h₂ : DMono b c) : DMono a c :=
  ⟨h₁.vm.trans h₂.vm, Nat.le_trans h₁.vrNew h₂.vrNew, Nat.le_trans h₁.vwOld h₂.vwOld,
    Nat.le_trans h₁.vwOldNT h₂.vwOldNT, Nat.le_trans h₁.vRel h₂.vRel,
    fun l => Nat.le_trans (h₁.coh l) (h₂.coh l), fun p => Nat.le_trans (h₁.pcoh p) (h₂.pcoh p)⟩

section Steps

variable (A : Arch) (tid : Nat) (iv : InstrViews)

theorem readSuccs_dmono {c : Ctx} {k : LoadKind} {xcl : Bool} {l : Loc} {noRet : Bool}
    {x : Time × Val × Ctx} (hx : x ∈ readSuccs A iv c k xcl l noRet) : DMono c x.2.2 := by
  have hvm := readSuccs_vmono A iv hx
  obtain ⟨v, -, -, h⟩ := readSuccs_shape A iv hx
  rw [h] at hvm ⊢
  refine ⟨hvm, ?_, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _,
    fun l' => Views.getCoh_le_setCoh _ _ _ _, fun _ => Nat.le_refl _⟩
  simp only; split <;> omega_t

private theorem afterWrite_dmono {xr : View} (iv' : InstrViews) (c c0 : Ctx) (hc : c0.views = c.views)
    (k : StoreKind) (xcl : Bool) (l : Loc) (v : Val) (t : Time) (νf : View) (b : Bool) :
    DMono c (afterWrite A iv' c0 k xcl l v t νf b xr) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, fun l' => ?_, fun _ => ?_⟩
  all_goals first
    | (rw [← hc]; exact Views.getCoh_le_setCoh _ _ _ _)
    | (simp only [afterWrite, Views.setCoh, hc]; (try split) <;> omega_t)
    | (simp only [afterWrite, Views.setCoh, hc, Views.getPcoh]; exact Nat.le_refl _)

theorem writeSuccs_dmono {xr : View} {c : Ctx} {iv' : InstrViews} {k : StoreKind} {xcl : Bool} {l : Loc} {v : Val}
    {tr : Option Time} {extra : View} {c' : Ctx} (h : c' ∈ writeSuccs A tid iv' c k xcl l v tr extra xr) :
    DMono c c' := by
  unfold writeSuccs at h
  rw [List.mem_append, List.mem_filterMap] at h
  rcases h with ⟨t, -, h⟩ | h
  · split at h
    · obtain ⟨-, h⟩ := Option.ite_none_right_eq_some.mp h
      simp only [Option.some.injEq] at h
      subst h
      exact afterWrite_dmono A iv' c c rfl _ _ _ _ _ _ _
    · cases h
  · split at h
    rw [List.mem_ite_nil_right, List.mem_singleton] at h
    obtain ⟨-, rfl⟩ := h
    refine afterWrite_dmono A iv' c _ ?_ _ _ _ _ _ _ _
    rfl

theorem fenceStep_dmono (c : Ctx) (k : FenceKind) : DMono c (fenceStep c k) := by
  refine ⟨fenceStep_vmono c k, ?_, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_⟩ <;>
    cases k <;> simp only [fenceStep] <;> first | omega_t | exact Nat.le_refl _

theorem rmwPost_dmono (c : Ctx) (k : RmwKind) (noRet : Bool) (l : Loc) : DMono c (rmwPost A k noRet l c) := by
  refine ⟨rmwPost_vmono A c k noRet l, ?_, ?_, ?_, ?_, fun _ => ?_, fun _ => ?_⟩ <;>
    unfold rmwPost <;> split <;> simp only <;> first | omega_t | exact Nat.le_refl _

theorem devSuccs_dmono {c : Ctx} {op : DevOp} {pr : BitVec 64} {dl : Loc} {vals : List Val} {v : Val}
    {c' : Ctx} (h : (v, c') ∈ devSuccs A tid iv c op pr dl vals) : DMono c c' := by
  obtain ⟨h1, h2, h3, -, -⟩ := devSuccs_grow_views A tid iv h
  refine ⟨devSuccs_vmono A tid iv h, h3, ?_, ?_, ?_, h1, h2⟩ <;>
    cases op <;> rcases ((mem_devSuccs_iff A tid iv).mp h).2 with ⟨_, _, _, _, rfl⟩ | ⟨_, rfl⟩ <;>
    simp only [DevOp.prof, afterDev, Views.setCoh, Views.setPcoh, devNowCtx] <;> (try split) <;> omega_t

/-- **Views only grow along a run** of an event tree, device accesses included. -/
theorem runTree_dmono {σ : Type} (tree : EvTree σ) :
    ∀ (c : Ctx) (s : σ) (c' : Ctx), .ok (s, c') ∈ runTree A tid iv c tree → DMono c c' :=
  runTree_preservesD A tid iv DMono DMono.refl (fun _ _ _ h₁ h₂ => h₁.trans h₂)
    (fun _ _ _ _ _ _ hx => readSuccs_dmono A iv hx) (fun _ _ _ _ _ _ _ _ _ _ h => writeSuccs_dmono A tid h)
    fenceStep_dmono (fun _ _ =>
      ⟨⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, Nat.le_refl _⟩, Nat.le_refl _, Nat.le_refl _,
        Nat.le_refl _, Nat.le_refl _, fun _ => Nat.le_refl _, fun _ => Nat.le_refl _⟩)
    (fun c k noRet l => rmwPost_dmono A c k noRet l) (fun _ _ _ _ _ _ _ h => devSuccs_dmono A tid iv h) tree

end Steps

/-! ## The arrival -/

/-- What a device access `q` (kind already the profile's) of register `dl` of
peripheral `pr` arriving at `t` guarantees: `t` is above its bound; `t` is then
in the register's `coh`, the peripheral's `pcoh`, `vrOld` (a read) or `vwOld` (a
write), `vrNew`/`vwNew` (an acquire read) and `vRel` (a release write). -/
structure Arr (iv : InstrViews) (c c' : Ctx) (q : DevOp) (pr : BitVec 64) (dl : Loc) (t : Time) : Prop where
  bound : devBound iv c q pr dl < t
  coh : t ≤ c'.views.getCoh dl
  pcoh : t ≤ c'.views.getPcoh pr
  rd : ∀ k, q = .rd k → t ≤ c'.views.vrOld ∧ (k.isAcquire = true → t ≤ c'.views.vrNew ∧ t ≤ c'.views.vwNew)
  wr : ∀ k, q = .wr k → t ≤ c'.views.vwOld ∧ (k = .rel → t ≤ c'.views.vRel)

section Rules

variable (A : Arch) (tid : Nat) (iv : InstrViews)

private theorem arr_afterDev (c : Ctx) (q : DevOp) (pr : BitVec 64) (dl : Loc) (v : Val) (t : Time) (ful : Bool)
    (hb : devBound iv c q pr dl < t) (c' : Ctx) (hv : c'.views = (afterDev iv c q pr dl v t ful).views) :
    Arr iv c c' q pr dl t := by
  obtain ⟨-, -, hc, hp, -⟩ := afterDev_grow iv c q pr dl v t ful
  refine ⟨hb, hv ▸ hc, hv ▸ hp, ?_, ?_⟩
  · rintro k rfl; rw [hv]; simp only [afterDev]
    exact ⟨by omega_t, fun hk => by simp only [hk, ite_true]; constructor <;> omega_t⟩
  · rintro k rfl; rw [hv]; simp only [afterDev]
    exact ⟨by omega_t, fun hk => by subst hk; rw [ite_eq_left (by decide)]; omega_t⟩

/-- **A device access arrives at some `t`** with the guarantees of `Arr`. -/
theorem devArr {c c' : Ctx} {op : DevOp} {pr : BitVec 64} {dl : Loc} {vals : List Val} {v : Val}
    (h : (v, c') ∈ devSuccs A tid iv c op pr dl vals) : ∃ t, Arr iv c c' (op.prof A) pr dl t := by
  rcases ((mem_devSuccs_iff A tid iv).mp h).2 with ⟨t, -, -, hb, rfl⟩ | ⟨hb, rfl⟩
  · exact ⟨t, arr_afterDev iv c _ pr dl v t true hb _ rfl⟩
  · exact ⟨_, arr_afterDev iv c _ pr dl v _ false hb _ rfl⟩

/-! ### What the bound contains -/

theorem devBound_pcoh (c : Ctx) (q : DevOp) (pr : BitVec 64) (dl : Loc) :
    c.views.getPcoh pr ≤ devBound iv c q pr dl := by
  simp only [devBound]; omega_t

theorem devBound_coh (c : Ctx) (q : DevOp) (pr : BitVec 64) (dl : Loc) :
    c.views.getCoh dl ≤ devBound iv c q pr dl := by
  simp only [devBound]; omega_t

/-- A read's bound has `vrNew`, a write's `vwNew`: either way the smaller. -/
theorem devBound_new (c : Ctx) (q : DevOp) (pr : BitVec 64) (dl : Loc) :
    min c.views.vrNew c.views.vwNew ≤ devBound iv c q pr dl := by
  cases q <;> simp only [devBound] <;> omega_t

/-! ### The ordering table -/

/-- **Address dependency into a device access** (`devArrival_dep`): a read's
arrival is above the address registers' view `addrR`, a write's above `addrW`,
`dataW` and `condW`. -/
theorem devArrival_dep {c c' : Ctx} {op : DevOp} {pr : BitVec 64} {dl : Loc} {vals : List Val} {v : Val}
    (h : (v, c') ∈ devSuccs A tid iv c op pr dl vals) :
    ∃ t, (match op with | .rd _ => iv.addrR | .wr _ => max iv.addrW (max iv.dataW iv.condW)) < t ∧
      t ≤ c'.views.getCoh dl := by
  obtain ⟨t, ha⟩ := devArr A tid iv h
  refine ⟨t, ?_, ha.coh⟩
  have hb := ha.bound
  cases op <;> simp only [DevOp.prof, devBound] at hb ⊢ <;> omega_t

/-- **`DMB SY` (or `MFENCE`), any steps, then a device access**
(`devArrival_after_dmb_sy`): the arrival is above every read and write view of
the thread before the barrier, so above every earlier access's timestamp
recorded there (device accesses included). -/
theorem devArrival_after_dmb_sy {c0 c c' : Ctx} {op : DevOp} {pr : BitVec 64} {dl : Loc} {vals : List Val}
    {v : Val} (hm : DMono (fenceStep c0 .sy) c) (h : (v, c') ∈ devSuccs A tid iv c op pr dl vals) :
    ∃ t, max (max c0.views.vrOld c0.views.vrOldNR) (max c0.views.vwOld c0.views.vwOldNT) < t ∧
      t ≤ c'.views.getCoh dl := by
  obtain ⟨t, ha⟩ := devArr A tid iv h
  refine ⟨t, ?_, ha.coh⟩
  have := devBound_new iv c (op.prof A) pr dl
  have := ha.bound; have := hm.vrNew; have := hm.vm.vwNew
  simp only [fenceStep] at *; omega_t

/-- **`DMB LD`, any steps, then a device access**: the arrival is above every
earlier read (`vrOld`; a device read raises `vrOld` to its arrival). -/
theorem devArrival_after_dmb_ld {c0 c c' : Ctx} {op : DevOp} {pr : BitVec 64} {dl : Loc} {vals : List Val}
    {v : Val} (hm : DMono (fenceStep c0 .ld) c) (h : (v, c') ∈ devSuccs A tid iv c op pr dl vals) :
    ∃ t, c0.views.vrOld < t ∧ t ≤ c'.views.getCoh dl := by
  obtain ⟨t, ha⟩ := devArr A tid iv h
  refine ⟨t, ?_, ha.coh⟩
  have := devBound_new iv c (op.prof A) pr dl
  have := ha.bound; have := hm.vrNew; have := hm.vm.vwNew
  simp only [fenceStep] at *; omega_t

/-- **`DSB ST`, any steps, then a device access**: the arrival is above every
earlier write (`vwOld`, `vwOldNT`; a device write raises `vwOld`). -/
theorem devArrival_after_dsb_st {c0 c c' : Ctx} {op : DevOp} {pr : BitVec 64} {dl : Loc} {vals : List Val}
    {v : Val} (hm : DMono (fenceStep c0 .stAll) c) (h : (v, c') ∈ devSuccs A tid iv c op pr dl vals) :
    ∃ t, max c0.views.vwOld c0.views.vwOldNT < t ∧ t ≤ c'.views.getCoh dl := by
  obtain ⟨t, ha⟩ := devArr A tid iv h
  refine ⟨t, ?_, ha.coh⟩
  have := devBound_new iv c (op.prof A) pr dl
  have := ha.bound; have := hm.vrNew; have := hm.vm.vwNew
  simp only [fenceStep] at *; omega_t

/-- **`DMB ST`, any steps, then a device write**: the arrival is above every
earlier write. -/
theorem devArrival_after_dmb_st {c0 c c' : Ctx} {k : StoreKind} {pr : BitVec 64} {dl : Loc} {vals : List Val}
    {v : Val} (hm : DMono (fenceStep c0 .st) c) (h : (v, c') ∈ devSuccs A tid iv c (.wr k) pr dl vals) :
    ∃ t, max c0.views.vwOld c0.views.vwOldNT < t ∧ t ≤ c'.views.getCoh dl := by
  obtain ⟨t, ha⟩ := devArr A tid iv h
  refine ⟨t, ?_, ha.coh⟩
  have hb := ha.bound; have := hm.vm.vwNew
  simp only [DevOp.prof, devBound, fenceStep] at *; omega_t

/-- The timestamp a device access leaves in `vrOld` (a read) or `vwOld` (a
write), whichever its direction. -/
private theorem arr_old {c c' : Ctx} {q : DevOp} {pr : BitVec 64} {dl : Loc} {t : Time}
    (ha : Arr iv c c' q pr dl t) : t ≤ max c'.views.vrOld c'.views.vwOld := by
  cases q with
  | rd k => have := (ha.rd k rfl).1; omega_t
  | wr k => have := (ha.wr k rfl).1; omega_t

/-- **A device access, any steps, `DMB SY`** (`devArrival_dmb_sy`): the barrier
puts the arrival into `vrNew` and `vwNew`, so (after any further steps) into the
bound of every later read, write and device access. -/
theorem devArrival_dmb_sy {c c' c2 c3 : Ctx} {op : DevOp} {pr : BitVec 64} {dl : Loc} {vals : List Val}
    {v : Val} (h : (v, c') ∈ devSuccs A tid iv c op pr dl vals) (hm : DMono c' c2)
    (hm3 : DMono (fenceStep c2 .sy) c3) :
    ∃ t, t ≤ c'.views.getCoh dl ∧ t ≤ c3.views.vrNew ∧ t ≤ c3.views.vwNew := by
  obtain ⟨t, ha⟩ := devArr A tid iv h
  refine ⟨t, ha.coh, ?_⟩
  have := arr_old iv ha; have := hm.vwOld; have := hm.vm.vrOld; have := hm3.vrNew; have := hm3.vm.vwNew
  simp only [fenceStep] at *; constructor <;> omega_t

/-- **A device read, any steps, `DMB LD` or `DMB SY`** (`devArrival_dmb_ld`):
the arrival is in `vrNew` and `vwNew` after the barrier. -/
theorem devArrival_dmb_ld {c c' c2 c3 : Ctx} {k : LoadKind} {pr : BitVec 64} {dl : Loc} {vals : List Val}
    {v : Val} (h : (v, c') ∈ devSuccs A tid iv c (.rd k) pr dl vals) (hm : DMono c' c2)
    (fk : FenceKind) (hfk : fk = .ld ∨ fk = .sy) (hm3 : DMono (fenceStep c2 fk) c3) :
    ∃ t, t ≤ c'.views.getCoh dl ∧ t ≤ c3.views.vrNew ∧ t ≤ c3.views.vwNew := by
  obtain ⟨t, ha⟩ := devArr A tid iv h
  refine ⟨t, ha.coh, ?_⟩
  have := (ha.rd _ rfl).1; have := hm.vm.vrOld; have := hm3.vrNew; have := hm3.vm.vwNew
  rcases hfk with rfl | rfl <;> simp only [fenceStep] at * <;> constructor <;> omega_t

/-- **A device write, any steps, `DMB ST` or `DSB ST`**: the arrival is in
`vwNew` after the barrier, so below every later write and device write. -/
theorem devArrival_dmb_st {c c' c2 c3 : Ctx} {k : StoreKind} {pr : BitVec 64} {dl : Loc} {vals : List Val}
    {v : Val} (h : (v, c') ∈ devSuccs A tid iv c (.wr k) pr dl vals) (hm : DMono c' c2)
    (fk : FenceKind) (hfk : fk = .st ∨ fk = .stAll) (hm3 : DMono (fenceStep c2 fk) c3) :
    ∃ t, t ≤ c'.views.getCoh dl ∧ t ≤ c3.views.vwNew := by
  obtain ⟨t, ha⟩ := devArr A tid iv h
  refine ⟨t, ha.coh, ?_⟩
  have := (ha.wr _ rfl).1; have := hm.vwOld; have := hm3.vm.vwNew
  rcases hfk with rfl | rfl <;> simp only [fenceStep] at * <;> omega_t

/-- **An acquire device read** (`devArrival_acq`): the arrival is in `vrNew`
and `vwNew`, so (after any steps) below every later access of the thread. -/
theorem devArrival_acq {c c' c3 : Ctx} {k : LoadKind} {pr : BitVec 64} {dl : Loc} {vals : List Val} {v : Val}
    (h : (v, c') ∈ devSuccs A tid iv c (.rd k) pr dl vals) (hk : (A.loadKind k).isAcquire = true)
    (hm : DMono c' c3) :
    ∃ t, t ≤ c'.views.getCoh dl ∧ t ≤ c3.views.vrNew ∧ t ≤ c3.views.vwNew := by
  obtain ⟨t, ha⟩ := devArr A tid iv h
  obtain ⟨h1, h2⟩ := (ha.rd _ rfl).2 hk
  exact ⟨t, ha.coh, Nat.le_trans h1 hm.vrNew, Nat.le_trans h2 hm.vm.vwNew⟩

/-- **A device access, any steps, then a release write** (`devArrival_rel`):
every timestamp the release write may take is above the arrival (its pre-view
has `vrOld` and `vwOld`). -/
theorem devArrival_rel {c c' c2 : Ctx} {op : DevOp} {pr : BitVec 64} {dl : Loc} {vals : List Val} {v : Val}
    (h : (v, c') ∈ devSuccs A tid iv c op pr dl vals) (hm : DMono c' c2) :
    ∃ t, t ≤ c'.views.getCoh dl ∧ ∀ (iv2 : InstrViews) (k2 : StoreKind) (l : Loc) (tr : Option Time) (extra : View)
      (tw : Time), A.storeKind k2 = .rel → WriteOk A tid iv2 c2 k2 l tr extra tw → t < tw := by
  obtain ⟨t, ha⟩ := devArr A tid iv h
  refine ⟨t, ha.coh, fun iv2 k2 l tr extra tw hk hw => ?_⟩
  have h1 := hw.1
  simp only [writePre, hk] at h1
  rw [ite_eq_left (by decide)] at h1
  have := arr_old iv ha; have := hm.vwOld; have := hm.vm.vrOld
  omega_t

/-- **A device access, any steps, then a release device write**: the release
write's arrival is above the earlier arrival. -/
theorem devArrival_rel_dev {c c' c2 c2' : Ctx} {op : DevOp} {pr pr2 : BitVec 64} {dl dl2 : Loc}
    {vals vals2 : List Val} {v v2 : Val} {k2 : StoreKind}
    (h : (v, c') ∈ devSuccs A tid iv c op pr dl vals) (hm : DMono c' c2) (iv2 : InstrViews)
    (h2 : (v2, c2') ∈ devSuccs A tid iv2 c2 (.wr k2) pr2 dl2 vals2) (hk : A.storeKind k2 = .rel) :
    ∃ t t2, t ≤ c'.views.getCoh dl ∧ t < t2 ∧ t2 ≤ c2'.views.getCoh dl2 := by
  obtain ⟨t, ha⟩ := devArr A tid iv h
  obtain ⟨t2, ha2⟩ := devArr A tid iv2 h2
  refine ⟨t, t2, ha.coh, ?_, ha2.coh⟩
  have hb := ha2.bound
  simp only [DevOp.prof, devBound, hk] at hb
  rw [ite_eq_left (by decide)] at hb
  have := arr_old iv ha; have := hm.vwOld; have := hm.vm.vrOld
  omega_t

/-- **A release write, any steps, then a strong-acquire device read**: the
arrival is above `vRel` (release then acquire, RCsc). -/
theorem devArrival_after_rel {c1 c c' : Ctx} {pr : BitVec 64} {dl : Loc} {vals : List Val} {v : Val}
    {k : LoadKind} (hm : DMono c1 c) (h : (v, c') ∈ devSuccs A tid iv c (.rd k) pr dl vals)
    (hk : A.loadKind k = .acq) :
    ∃ t, c1.views.vRel < t ∧ t ≤ c'.views.getCoh dl := by
  obtain ⟨t, ha⟩ := devArr A tid iv h
  refine ⟨t, ?_, ha.coh⟩
  have hb := ha.bound
  simp only [DevOp.prof, devBound, hk] at hb
  rw [ite_eq_left (by decide)] at hb
  have := hm.vRel
  omega_t

/-- **Same-peripheral program order** (`devArrival_nR_po`, non-Reordering,
B2-288): a device access, any steps, then a device access to the same
peripheral (any register, either direction): the later arrival is above the
earlier one, through `pcoh`. -/
theorem devArrival_nR_po {c c' c2 c2' : Ctx} {op op2 : DevOp} {pr : BitVec 64} {dl dl2 : Loc}
    {vals vals2 : List Val} {v v2 : Val} (iv2 : InstrViews)
    (h : (v, c') ∈ devSuccs A tid iv c op pr dl vals) (hm : DMono c' c2)
    (h2 : (v2, c2') ∈ devSuccs A tid iv2 c2 op2 pr dl2 vals2) :
    ∃ t t2, t ≤ c'.views.getCoh dl ∧ t < t2 ∧ t2 ≤ c2'.views.getCoh dl2 := by
  obtain ⟨t, ha⟩ := devArr A tid iv h
  obtain ⟨t2, ha2⟩ := devArr A tid iv2 h2
  refine ⟨t, t2, ha.coh, ?_, ha2.coh⟩
  have := ha.pcoh; have := hm.pcoh pr; have := devBound_pcoh iv2 c2 (op2.prof A) pr dl2; have := ha2.bound
  omega_t

/-- The same with the run between the two accesses an event tree. -/
theorem devArrival_nR_po_run {σ : Type} {c c' c2 c2' : Ctx} {op op2 : DevOp} {pr : BitVec 64} {dl dl2 : Loc}
    {vals vals2 : List Val} {v v2 : Val} (iv2 : InstrViews) (tree : EvTree σ) (s : σ)
    (h : (v, c') ∈ devSuccs A tid iv c op pr dl vals) (hr : .ok (s, c2) ∈ runTree A tid iv2 c' tree)
    (h2 : (v2, c2') ∈ devSuccs A tid iv2 c2 op2 pr dl2 vals2) :
    ∃ t t2, t ≤ c'.views.getCoh dl ∧ t < t2 ∧ t2 ≤ c2'.views.getCoh dl2 :=
  devArrival_nR_po A tid iv iv2 h (runTree_dmono A tid iv2 tree c' s c2 hr) h2

/-- **A device access, any steps, then a write to the same register**: every
timestamp of the write is above the arrival (through `coh`). -/
theorem devArrival_nR_po_write {c c' c2 : Ctx} {op : DevOp} {pr : BitVec 64} {dl : Loc} {vals : List Val}
    {v : Val} (h : (v, c') ∈ devSuccs A tid iv c op pr dl vals) (hm : DMono c' c2) :
    ∃ t, t ≤ c'.views.getCoh dl ∧ ∀ (iv2 : InstrViews) (k2 : StoreKind) (tr : Option Time) (extra : View)
      (tw : Time), WriteOk A tid iv2 c2 k2 dl tr extra tw → t < tw := by
  obtain ⟨t, ha⟩ := devArr A tid iv h
  refine ⟨t, ha.coh, fun iv2 k2 tr extra tw hw => ?_⟩
  have h1 := hw.1; have := hm.coh dl; have := ha.coh
  omega_t

end Rules

end Kraken.Promising.DevArrival
