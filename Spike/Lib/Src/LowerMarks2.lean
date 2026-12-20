import Spike.Lib.Src.LowerEnvImm2Of

/-!
# The lowering's placement trace is in its walk

`lowerExpr cx env e`, run from a state with an open block, adds to the
placement trace (`BState.marks`) only points of `lowerEnvs2 cx env n e`, `n`
the state's counter (`lowerExpr_marks`): the walk visits every (environment,
term) point the lowering records.

- `HM h m`: from a state whose source point is `h`, `m` keeps it and every
  mark it adds is at `h` (the builder steps below `lowerExpr`: `emit` and
  `startBlock` mark the source point being lowered; `lowerOp` and every
  step it uses, by the `hm` tactic).
-/

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm
open Scc.IR
open Scc.Lower

section Marks

/-- **From source point `h`, `m` keeps it and marks only at it.** -/
def HM {α : Type} (h : Option Point) (m : B α) : Prop :=
  ∀ s a s', s.here = h → m s = .ok (a, s') → s'.here = h ∧ ∀ mk ∈ s'.marks, mk ∈ s.marks ∨ h = some mk.2

theorem bind_ok_inv {α β : Type} {m : B α} {f : α → B β} {s s'' : BState} {b : β}
    (h : (m >>= f) s = .ok (b, s'')) : ∃ a s', m s = .ok (a, s') ∧ f a s' = .ok (b, s'') := by
  rcases hm : m s with e | ⟨a, s'⟩
  · rw [bind_error hm] at h; cases h
  · rw [Scc.Lower.Inv.bind_ok hm] at h; exact ⟨a, s', rfl, h⟩

theorem HM.bind {α β : Type} {h : Option Point} {m : B α} {f : α → B β} (hm : HM h m) (hf : ∀ a, HM h (f a)) :
    HM h (m >>= f) := by
  intro s b s'' hs hr
  obtain ⟨a, s', h1, h2⟩ := bind_ok_inv hr
  obtain ⟨e1, m1⟩ := hm s a s' hs h1
  obtain ⟨e2, m2⟩ := hf a s' b s'' e1 h2
  refine ⟨e2, fun mk hk => ?_⟩
  rcases m2 mk hk with hk | hk
  · exact m1 mk hk
  · exact Or.inr hk

theorem HM.pure {α : Type} {h : Option Point} (a : α) : HM h (Pure.pure a : B α) := by
  intro s b s' hs hr
  cases hr
  exact ⟨hs, fun mk hk => Or.inl hk⟩

theorem HM.throw {α : Type} {h : Option Point} (e : String) : HM h (MonadExcept.throw e : B α) := by
  intro s b s' _ hr; cases hr

theorem HM.get {α : Type} {h : Option Point} {g : BState → B α} (hg : ∀ s0, s0.here = h → HM h (g s0)) :
    HM h (get >>= g) :=
  fun s a s' hs hr => hg s hs s a s' hs hr

theorem HM.modify {h : Option Point} {f : BState → BState} (hf : ∀ s, (f s).here = s.here ∧ (f s).marks = s.marks) :
    HM h (modify f) := by
  intro s a s' hs hr
  rw [Scc.Lower.Inv.modify_eq] at hr
  cases hr
  obtain ⟨h1, h2⟩ := hf s
  exact ⟨h1.trans hs, fun mk hk => Or.inl (h2 ▸ hk)⟩

theorem hm_markAt {h : Option Point} {n : Node} {p : Point} (hp : h = some p) : HM h (markAt n p) := by
  intro s a s' hs hr
  cases hr
  refine ⟨hs, fun mk hk => ?_⟩
  simp only [Array.mem_push, List.mem_toArray, List.mem_filter, Array.mem_toList_iff] at hk
  rcases hk with hk | rfl
  · exact Or.inl hk.1
  · exact Or.inr hp

theorem hm_fresh {h : Option Point} (hint : String) : HM h (fresh hint) := by
  intro s a s' hs hr
  rw [Scc.Lower.Inv.fresh_eq] at hr
  cases hr
  exact ⟨hs, fun mk hk => Or.inl hk⟩

theorem hm_freshLabel {h : Option Point} (hint : String) : HM h (freshLabel hint) := by
  intro s a s' hs hr
  rw [Scc.Lower.Inv.freshLabel_eq] at hr
  cases hr
  exact ⟨hs, fun mk hk => Or.inl hk⟩

theorem HM.forIn {α β : Type} {h : Option Point} (xs : List α) (b : β) {f : α → β → B (ForInStep β)}
    (hf : ∀ a b, HM h (f a b)) : HM h (forIn xs b f) := by
  induction xs generalizing b with
  | nil => exact HM.pure b
  | cons x xs ih =>
    rw [List.forIn_cons]
    refine HM.bind (hf x b) fun r => ?_
    cases r with
    | done b' => exact HM.pure b'
    | yield b' => exact ih b'

theorem HM.mapM {α β : Type} {h : Option Point} (xs : List α) {f : α → B β} (hf : ∀ a, HM h (f a)) :
    HM h (xs.mapM f) := by
  induction xs with
  | nil => exact HM.pure []
  | cons x xs ih =>
    rw [List.mapM_cons]
    exact HM.bind (hf x) fun a => HM.bind ih fun as => HM.pure _

/-- The steps proved `HM` so far (extended after each lemma). -/
syntax "hm_leaf" : tactic
macro_rules | `(tactic| hm_leaf) => `(tactic| fail "no leaf")

syntax "hm_core" : tactic
macro_rules
  | `(tactic| hm_core) => `(tactic| first
      | with_reducible (first
        | hm_leaf
        | exact HM.pure _
        | exact HM.throw _
        | exact hm_fresh _
        | exact hm_freshLabel _
        | (apply HM.modify; intro _; (try split) <;> exact ⟨rfl, rfl⟩)
        | (apply hm_markAt; simp_all)
        | apply HM.get
        | apply HM.bind
        | apply HM.forIn
        | apply HM.mapM
        | split))

/-- Decompose a builder program into its steps, for `HM`. -/
macro "hm" : tactic => `(tactic| repeat' (first | with_reducible intro _ | hm_core))

theorem hm_emit (h : Option Point) (i : Inst) : HM h (emit i) := by
  unfold emit; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_emit)

theorem hm_terminate (h : Option Point) (t : Term) : HM h (terminate t) := by
  unfold terminate; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_terminate)

theorem hm_startBlock (h : Option Point) (l : Label) : HM h (startBlock l) := by
  unfold startBlock; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_startBlock)

theorem hm_binR (h : Option Point) (op : BinOp) (a b : Operand) (hint : String) :
    HM h (binR op a b hint) := by
  unfold binR <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_binR)

theorem hm_needSome (h : Option Point) {α : Type} (o : Option α) (msg : String) :
    HM h (needSome o msg) := by
  unfold needSome <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_needSome)

theorem hm_words (h : Option Point) (t : Ty) :
    HM h (words t) := by
  unfold words <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_words)

theorem hm_regOf (h : Option Point) (t : Ty) :
    HM h (regOf t) := by
  unfold regOf <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_regOf)

theorem hm_countsOf (h : Option Point) (o : Scc.ObjLayout) (t : Ty) :
    HM h (countsOf o t) := by
  unfold countsOf <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_countsOf)

theorem hm_header (h : Option Point) (o : Scc.ObjLayout) (k : Scc.Obj.HeaderKind) (n m : Nat) :
    HM h (header o k n m) := by
  unfold header <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_header)

theorem hm_evalAt (h : Option Point) (env : Env) (a : At) :
    HM h (evalAt env a) := by
  cases a <;> simp only [evalAt, lookupV] <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_evalAt)

theorem hm_one (h : Option Point) (ws : List Operand) (what : String) :
    HM h (one ws what) := by
  unfold one <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_one)

theorem hm_evalOne (h : Option Point) (env : Env) (a : At) (what : String) :
    HM h (evalOne env a what) := by
  unfold evalOne <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_evalOne)

theorem hm_inReg (h : Option Point) (o : Operand) (hint : String) :
    HM h (inReg o hint) := by
  unfold inReg <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_inReg)

theorem hm_markHeap (h : Option Point) (r : Reg) : HM h (markHeap r) := by
  unfold markHeap; apply HM.modify; intro _; split <;> exact ⟨rfl, rfl⟩
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_markHeap)

theorem hm_markScalar (h : Option Point) (r : Reg) : HM h (markScalar r) := by
  unfold markScalar; apply HM.modify; intro _; split <;> exact ⟨rfl, rfl⟩
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_markScalar)

theorem hm_markDev (h : Option Point) (r : Reg) : HM h (markDev r) := by
  unfold markDev; apply HM.modify; intro _; split <;> exact ⟨rfl, rfl⟩
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_markDev)

theorem hm_markWords (h : Option Point) (t : Ty) (ws : List Operand) :
    HM h (markWords t ws) := by
  unfold markWords <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_markWords)

theorem hm_refOf (h : Option Point) (ws : List Operand) (what : String) :
    HM h (refOf ws what) := by
  unfold refOf <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_refOf)

theorem hm_lendPair (h : Option Point) (env : Env) (a : At) (what : String) :
    HM h (lendPair env a what) := by
  unfold lendPair <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_lendPair)

theorem hm_lendHeader (h : Option Point) (o : Scc.ObjLayout) (τ : Ty) (b : Reg) (k : Operand) :
    HM h (lendHeader o τ b k) := by
  unfold lendHeader <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_lendHeader)

theorem hm_lowerRebind (h : Option Point) (env : Env) (a : At) : HM h (lowerRebind env a) := by
  unfold lowerRebind <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_lowerRebind)

theorem hm_offAdd (h : Option Point) (a b : Operand) :
    HM h (offAdd a b) := by
  unfold offAdd <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_offAdd)

theorem hm_offMul (h : Option Point) (i : Operand) (c : Nat) :
    HM h (offMul i c) := by
  unfold offMul <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_offMul)

theorem hm_cellAddrsBig (h : Option Point) (b : Reg) (sb tb : Nat) (bias : Int) (sl : List (Bool × Nat)) :
    HM h (cellAddrsBig b sb tb bias sl) := by
  unfold cellAddrsBig <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_cellAddrsBig)

theorem hm_cellAddrsImm (h : Option Point) (b : Reg) (bias : Int) (w : UInt64) (sl : List (Bool × Nat)) :
    HM h (cellAddrsImm b bias w sl) := by
  unfold cellAddrsImm <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_cellAddrsImm)

theorem hm_cellAddrs (h : Option Point) (o : Scc.ObjLayout) (base off : Operand) (u : Ty) :
    HM h (cellAddrs o base off u) := by
  unfold cellAddrs <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_cellAddrs)

theorem hm_loadAt (h : Option Point) (o : Order) (as : List Addr) (hint : String) :
    HM h (loadAt o as hint) := by
  unfold loadAt <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_loadAt)

theorem hm_storeAt (h : Option Point) (o : Order) (as : List Addr) (ws : List Operand) :
    HM h (storeAt o as ws) := by
  unfold storeAt <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_storeAt)

theorem hm_slotLoc (h : Option Point) (base off i : Operand) (u : Ty) :
    HM h (slotLoc base off i u) := by
  unfold slotLoc <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_slotLoc)

theorem hm_mask (h : Option Point) (w : Wd) (a : Operand) :
    HM h (mask w a) := by
  unfold mask <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_mask)

theorem hm_sext (h : Option Point) (w : Wd) (a : Operand) :
    HM h (sext w a) := by
  unfold sext <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_sext)

theorem hm_fval (h : Option Point) (sg : Bool) (w : Wd) (a : Operand) :
    HM h (fval sg w a) := by
  unfold fval <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_fval)

theorem hm_fop (h : Option Point) (sg : Bool) (w : Wd) (o : FOp) (x y : Operand) :
    HM h (fop sg w o x y) := by
  unfold fop <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_fop)

theorem hm_fcmp (h : Option Point) (sg : Bool) (w : Wd) (o : FCmp) (x y : Operand) :
    HM h (fcmp sg w o x y) := by
  unfold fcmp <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_fcmp)

theorem hm_fop1 (h : Option Point) (w : Wd) (o : FOp1) (x : Operand) :
    HM h (fop1 w o x) := by
  unfold fop1 <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_fop1)

theorem hm_cvt (h : Option Point) (src : Ty) (w : Wd) (x : Operand) :
    HM h (cvt src w x) := by
  unfold cvt <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_cvt)

theorem hm_laneShift (h : Option Point) (w : Wd) (j : Operand) :
    HM h (laneShift w j) := by
  unfold laneShift <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_laneShift)

theorem hm_lane (h : Option Point) (w : Wd) (x j : Operand) :
    HM h (lane w x j) := by
  unfold lane <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_lane)

theorem hm_setLane (h : Option Point) (w : Wd) (x j v : Operand) :
    HM h (setLane w x j v) := by
  unfold setLane <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_setLane)

theorem hm_bitOp (h : Option Point) (o : BitOp) :
    HM h (bitOp o) := by
  unfold bitOp <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_bitOp)

theorem hm_callBlock (h : Option Point) (cx : Scc.Lower.Ctx) (f : String) (args : List Operand) (nres : Nat) :
    HM h (callBlock cx f args nres) := by
  unfold callBlock <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_callBlock)

theorem hm_tcbLayout (h : Option Point) (o : Scc.ObjLayout) (T : Ty) :
    HM h (tcbLayout o T) := by
  unfold tcbLayout <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_tcbLayout)

theorem hm_spawn (h : Option Point) (o : Scc.ObjLayout) (f : String) (T : Ty) (args : List Operand) :
    HM h (spawn o f T args) := by
  unfold spawn <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_spawn)

theorem hm_devReg (h : Option Point) (r : Operand) : HM h (devReg r) := by
  unfold devReg <;> hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_devReg)

theorem hm_markCell (h : Option Point) (r : Reg) : HM h (markCell r) := by
  unfold markCell; apply HM.modify; intro _; split <;> exact ⟨rfl, rfl⟩
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_markCell)

theorem hm_cellReg (h : Option Point) (base : Operand) (off : Option Operand) : HM h (cellReg base off) := by
  unfold cellReg; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_cellReg)

theorem hm_devCells (h : Option Point) (base off : Operand) (u : Ty) (what : String) :
    HM h (Scc.Lower.devCells base off u what) := by
  unfold Scc.Lower.devCells; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_devCells)

theorem hm_devLoad (h : Option Point) (o : Order) (base off : Operand) (u : Ty) (hint : String) :
    HM h (devLoad o base off u hint) := by
  unfold devLoad; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_devLoad)

theorem hm_devStore (h : Option Point) (o : Order) (base off : Operand) (u : Ty) (vs : List Operand) :
    HM h (devStore o base off u vs) := by
  unfold devStore; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_devStore)

theorem hm_devSlot (h : Option Point) (base off i : Operand) (u : Ty) : HM h (devSlot base off i u) := by
  unfold devSlot; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_devSlot)

theorem hm_devFld (h : Option Point) (i : Nat) (base off : Operand) (c1 c2 : Ty) :
    HM h (devFld i base off c1 c2) := by
  unfold devFld; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_devFld)

theorem hm_regionBase_regionAdd (h : Option Point) (b : Reg) (sub : Bool) (off : Operand) (used : Bool) :
    HM h (regionBase.regionAdd b sub off used) := by
  unfold regionBase.regionAdd; (try dsimp only); hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_regionBase_regionAdd)

theorem hm_regionBase (h : Option Point) (b : Reg) (sub : Bool) (off : Operand) (used : Bool) :
    HM h (regionBase b sub off used) := by
  unfold regionBase; (try dsimp only); hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_regionBase)

theorem hm_cellAddrs3 (h : Option Point) (o : Scc.ObjLayout) (base so to : Operand) (u : Ty) :
    HM h (cellAddrs3 o base so to u) := by
  unfold cellAddrs3; (try dsimp only); hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_cellAddrs3)

theorem hm_slotLoc3 (h : Option Point) (base so to i : Operand) (u : Ty) :
    HM h (slotLoc3 base so to i u) := by
  unfold slotLoc3; (try dsimp only); hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_slotLoc3)

theorem hm_offHi (h : Option Point) (x : Operand) :
    HM h (offHi x) := by
  unfold offHi; (try dsimp only); hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_offHi)

theorem hm_locWords (h : Option Point) (μ : Mode) (c : Ty) (b so to : Operand) :
    HM h (locWords μ c b so to) := by
  unfold locWords; (try dsimp only); hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_locWords)

theorem hm_locOf2 (h : Option Point) (μ : Mode) (c : Ty) (base off : Operand) :
    HM h (locOf2 μ c base off) := by
  unfold locOf2; (try dsimp only); hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_locOf2)

theorem hm_fld3 (h : Option Point) (μ : Mode) (i : Nat) (b so to : Operand) (c1 c2 : Ty) :
    HM h (fld3 μ i b so to c1 c2) := by
  unfold fld3; (try dsimp only); hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_fld3)

theorem hm_ifnullBind (h : Option Point) (t : Ty) (p : Operand) : HM h (ifnullBind t p) := by
  unfold ifnullBind; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_ifnullBind)

-- The sum steps (`Scc.Lower.Sum`).
/-- The compare chain of a sum dispatch, given its arm bodies. -/
theorem hm_sum_chain (h : Option Point) (v : Operand) (cs : List (Nat × B Unit)) (hc : ∀ c ∈ cs, HM h c.2) :
    HM h (Scc.Lower.Sum.chain v cs) := by
  induction cs with
  | nil => simp only [Scc.Lower.Sum.chain]; exact hm_terminate _ _
  | cons c rest ih =>
    obtain ⟨k, body⟩ := c
    rcases rest with _ | ⟨d, rest⟩
    · simp only [Scc.Lower.Sum.chain]; exact hc _ (List.mem_singleton_self _)
    · simp only [Scc.Lower.Sum.chain]
      have hb : HM h body := hc _ List.mem_cons_self
      have hr : HM h (Scc.Lower.Sum.chain v (d :: rest)) :=
        ih fun c hc' => hc c (List.mem_cons_of_mem _ hc')
      hm
      all_goals first | exact hb | exact hr

theorem hm_sum_chain_map {α : Type} (h : Option Point) (v : Operand) (xs : List α) (f : α → Nat)
    (g : α → B Unit) (hg : ∀ a, HM h (g a)) : HM h (Scc.Lower.Sum.chain v (xs.map fun a => (f a, g a))) :=
  hm_sum_chain h v _ fun c hc => by
    simp only [List.mem_map] at hc
    obtain ⟨a, -, rfl⟩ := hc
    exact hg a

-- `hm` for a sum dispatch, with its arm continuation `hk`; every step is matched
-- reducibly, so the large arm terms are not unfolded.
set_option hygiene false in
macro "hm_disp" : tactic => `(tactic| repeat' (first
  | with_reducible intro _
  | with_reducible (first
    | exact hk _ _
    | exact HM.throw _
    | exact HM.pure _
    | exact hm_terminate _ _
    | exact hm_startBlock _ _
    | exact hm_freshLabel _
    | exact hm_fresh _
    | exact hm_emit _ _
    | exact hm_binR _ _ _ _ _
    | (apply hm_sum_chain_map; intro _)
    | apply HM.bind)
  | split))

theorem hm_sum_dispatch_enum (h : Option Point) (arms : List Scc.Lower.Sum.Arm) (ws : List Operand)
    (k : Nat → List Operand → B Unit) (hk : ∀ j p, HM h (k j p)) :
    HM h (Scc.Lower.Sum.dispatch ⟨arms, .enum⟩ ws k) := by
  rcases ws with _ | ⟨w, _ | ⟨w2, rest⟩⟩ <;> simp only [Scc.Lower.Sum.dispatch] <;> hm_disp

theorem hm_sum_dispatch_wide (h : Option Point) (arms : List Scc.Lower.Sum.Arm) (tr : Bool) (sc : Nat)
    (ws : List Operand) (k : Nat → List Operand → B Unit) (hk : ∀ j p, HM h (k j p)) :
    HM h (Scc.Lower.Sum.dispatch ⟨arms, .wide tr sc⟩ ws k) := by
  rcases ws with _ | ⟨t, rest⟩ <;> simp only [Scc.Lower.Sum.dispatch] <;> hm_disp

theorem hm_sum_dispatch_niche (h : Option Point) (arms : List Scc.Lower.Sum.Arm) (off : Nat)
    (ws : List Operand) (k : Nat → List Operand → B Unit) (hk : ∀ j p, HM h (k j p)) :
    HM h (Scc.Lower.Sum.dispatch ⟨arms, .niche off⟩ ws k) := by
  rcases ws with _ | ⟨w, rest⟩
  · simp only [Scc.Lower.Sum.dispatch]; exact HM.throw _
  unfold Scc.Lower.Sum.dispatch
  dsimp only
  generalize List.filter (fun x : Scc.Lower.Sum.Arm × Nat => x.fst.k == .ptr || x.fst.k == .opt) arms.zipIdx = P
  generalize List.filter (fun x : Scc.Lower.Sum.Arm × Nat => x.fst.k == .nil || x.fst.k == .opt) arms.zipIdx = S
  hm_disp

/-- The dispatch on a sum value, given its arm continuation. -/
theorem hm_sum_dispatch (h : Option Point) (tb : Scc.Lower.Sum.Table) (ws : List Operand)
    (k : Nat → List Operand → B Unit) (hk : ∀ j p, HM h (k j p)) : HM h (Scc.Lower.Sum.dispatch tb ws k) := by
  rcases tb with ⟨arms, _ | off | ⟨tr, sc⟩⟩
  · exact hm_sum_dispatch_enum h arms ws k hk
  · exact hm_sum_dispatch_niche h arms off ws k hk
  · exact hm_sum_dispatch_wide h arms tr sc ws k hk

theorem hm_sum_tableB (h : Option Point) (t : Ty) : HM h (Scc.Lower.Sum.tableB t) := by
  unfold Scc.Lower.Sum.tableB; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_sum_tableB)

theorem hm_sum_armAt (h : Option Point) (tb : Scc.Lower.Sum.Table) (j : Nat) :
    HM h (Scc.Lower.Sum.armAt tb j) := by
  unfold Scc.Lower.Sum.armAt; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_sum_armAt)

theorem hm_sum_addSlot (h : Option Point) (p : Operand) (g : Nat) : HM h (Scc.Lower.Sum.addSlot p g) := by
  unfold Scc.Lower.Sum.addSlot; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_sum_addSlot)

theorem hm_sum_optWord (h : Option Point) (p : Operand) (j g : Nat) : HM h (Scc.Lower.Sum.optWord p j g) := by
  unfold Scc.Lower.Sum.optWord; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_sum_optWord)

theorem hm_sum_encode (h : Option Point) (tb : Scc.Lower.Sum.Table) (j : Nat) (p : List Operand) :
    HM h (Scc.Lower.Sum.encode tb j p) := by
  unfold Scc.Lower.Sum.encode; hm
  all_goals (dsimp only; hm)
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_sum_encode)

theorem hm_sum_ofArm (h : Option Point) (t : Ty) (j : Nat) (p : List Operand) :
    HM h (Scc.Lower.Sum.ofArm t j p) := by
  unfold Scc.Lower.Sum.ofArm; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_sum_ofArm)

theorem hm_sum_joinRegs (h : Option Point) (t : Ty) : HM h (Scc.Lower.Sum.joinRegs t) := by
  unfold Scc.Lower.Sum.joinRegs; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_sum_joinRegs)

theorem hm_sum_intoJoin (h : Option Point) (js : List Reg) (q : List Operand) (l : Label) :
    HM h (Scc.Lower.Sum.intoJoin js q l) := by
  unfold Scc.Lower.Sum.intoJoin; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_sum_intoJoin)

theorem hm_sum_traceRegs (h : Option Point) (t : Ty) (q : List Operand) :
    HM h (Scc.Lower.Sum.traceRegs t q) := by
  unfold Scc.Lower.Sum.traceRegs; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_sum_traceRegs)

theorem hm_sum_inject (h : Option Point) (t : Ty) (ws : List Operand) (S : Ty) (off : Nat) :
    HM h (Scc.Lower.Sum.inject t ws S off) := by
  unfold Scc.Lower.Sum.inject
  hm
  all_goals (apply hm_sum_dispatch; intro _ _; hm)
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_sum_inject)

theorem hm_sum_caseOf (h : Option Point) (u w : Ty) (ws : List Operand) :
    HM h (Scc.Lower.Sum.caseOf u w ws) := by
  unfold Scc.Lower.Sum.caseOf
  hm
  all_goals (apply hm_sum_dispatch; intro _ _; hm)
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_sum_caseOf)

theorem hm_caseStep (h : Option Point) (env : Env) (a : At) : HM h (caseStep env a) := by
  unfold caseStep; hm

-- The arms of `opPart` 0, proved one by one.
theorem hm_lowerOp_fld (h : Option Point) (cx : Scc.Lower.Ctx) (env : Env) (x : String) (i : Nat)
    (a : At) : HM h (lowerOp cx env x (.fld i a)) := by
  simp only [lowerOp]; hm

theorem hm_lowerOp_load (h : Option Point) (cx : Scc.Lower.Ctx) (env : Env) (x : String) (acq : Bool)
    (a : At) : HM h (lowerOp cx env x (.load acq a)) := by
  simp only [lowerOp]; hm

theorem hm_lowerOp_store (h : Option Point) (cx : Scc.Lower.Ctx) (env : Env) (x : String) (rel : Bool)
    (a v : At) (tok : Option At) : HM h (lowerOp cx env x (.store rel a v tok)) := by
  simp only [lowerOp]; hm

theorem hm_lowerOp_devNew (h : Option Point) (cx : Scc.Lower.Ctx) (env : Env) (x : String) (hd : At)
    (n : Option At) (τ : Ty) : HM h (lowerOp cx env x (.devNew hd n τ)) := by
  cases n <;> simp only [lowerOp] <;> hm

/-! The window leaves of `hm_leaf` are local to `section WinHM`, as for `resp_leaf` and `kc_leaf`
(`LowerEnvImm2Of.lean`). -/

section WinHM

theorem hm_placeBlocks (h : Option Point) (bs : List Block) : HM h (placeBlocks bs) := by
  unfold placeBlocks; hm
local macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_placeBlocks)

theorem hm_winRegs (h : Option Point) (env : Env) (a : At) (what : String) : HM h (winRegs env a what) := by
  unfold winRegs; hm
local macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_winRegs)

theorem hm_winRead (h : Option Point) (b len o : Reg) (w : Wd) (mo : Mo) : HM h (winRead b len o w mo) := by
  unfold winRead; hm
local macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_winRead)

theorem hm_lowerOp_ext (h : Option Point) (cx : Scc.Lower.Ctx) (env : Env) (x : String) (n : ExtName)
    (a : At) : HM h (lowerOp cx env x (.ext n a)) := by
  cases n <;> simp only [lowerOp] <;> hm

end WinHM

theorem hm_lowerOp_xchg (h : Option Point) (cx : Scc.Lower.Ctx) (env : Env) (x : String) (a v : At) :
    HM h (lowerOp cx env x (.xchg a v)) := by
  simp only [lowerOp]; hm

theorem hm_lowerOp_1 (h : Option Point) (cx : Scc.Lower.Ctx) (env : Env) (x : String) (op : Op)
    (hp : opPart op = 1) : HM h (lowerOp cx env x op) := by
  cases op <;> simp [opPart] at hp <;> simp only [lowerOp] <;> hm

theorem hm_lowerOp_2 (h : Option Point) (cx : Scc.Lower.Ctx) (env : Env) (x : String) (op : Op)
    (hp : opPart op = 2) : HM h (lowerOp cx env x op) := by
  cases op <;> simp [opPart] at hp <;> simp only [lowerOp] <;> hm

theorem hm_lowerOp_3 (h : Option Point) (cx : Scc.Lower.Ctx) (env : Env) (x : String) (op : Op)
    (hp : opPart op = 3) : HM h (lowerOp cx env x op) := by
  cases op <;> simp [opPart] at hp <;> simp only [lowerOp] <;> hm

theorem hm_lowerOp_4 (h : Option Point) (cx : Scc.Lower.Ctx) (env : Env) (x : String) (op : Op)
    (hp : opPart op = 4) : HM h (lowerOp cx env x op) := by
  cases op <;> simp [opPart] at hp <;> simp only [lowerOp] <;> hm

theorem hm_lowerOp_5 (h : Option Point) (cx : Scc.Lower.Ctx) (env : Env) (x : String) (op : Op)
    (hp : opPart op = 5) : HM h (lowerOp cx env x op) := by
  cases op <;> simp [opPart] at hp <;> simp only [lowerOp] <;> hm

theorem hm_lowerOp (h : Option Point) (cx : Scc.Lower.Ctx) (env : Env) (x : String) (op : Op) :
    HM h (lowerOp cx env x op) := by
  cases op with
  | tcall t f is a T ts => cases t <;> simp only [lowerOp] <;> hm
  | fld i a => exact hm_lowerOp_fld h cx env x i a
  | load acq a => exact hm_lowerOp_load h cx env x acq a
  | store rel a v tok => exact hm_lowerOp_store h cx env x rel a v tok
  | devNew hd n τ => exact hm_lowerOp_devNew h cx env x hd n τ
  | xchg a v => exact hm_lowerOp_xchg h cx env x a v
  | ext n a => exact hm_lowerOp_ext h cx env x n a
  | _ =>
    first
      | exact hm_lowerOp_1 h cx env x _ rfl
      | exact hm_lowerOp_2 h cx env x _ rfl
      | exact hm_lowerOp_3 h cx env x _ rfl
      | exact hm_lowerOp_4 h cx env x _ rfl
      | exact hm_lowerOp_5 h cx env x _ rfl
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_lowerOp)

theorem hm_splitStep (h : Option Point) (env : Env) (a : At) : HM h (splitStep env a) := by
  unfold splitStep; hm

theorem hm_ifStep (h : Option Point) (env : Env) (a b : At) : HM h (ifStep env a b) := by
  unfold ifStep; hm

theorem hm_ifltStep (h : Option Point) (env : Env) (a b : At) : HM h (ifltStep env a b) := by
  unfold ifltStep; hm

theorem hm_ifnullStep (h : Option Point) (env : Env) (a : At) : HM h (ifnullStep env a) := by
  unfold ifnullStep; hm

theorem hm_casPlain (h : Option Point) (o : Scc.ObjLayout) (base off : Scc.IR.Operand) (u : Ty)
    (e n : Scc.IR.Operand) : HM h (Scc.Lower.casPlain o base off u e n) := by
  unfold Scc.Lower.casPlain; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_casPlain)

theorem hm_casHead (h : Option Point) (cx : Scc.Lower.Ctx) (env : Env) (w e v : At) :
    HM h (Scc.Lower.casHead cx env w e v) := by
  unfold Scc.Lower.casHead; hm
macro_rules | `(tactic| hm_leaf) => `(tactic| apply hm_casHead)

/-! ## The trace's points are the walk's -/

/-- `p` is a point of walk `W`. -/
def InW (W : List (Expr × Env × Nat)) (p : Point) : Prop := ∃ q ∈ W, (q.2.1, q.1) = p

theorem InW.head {W : List (Expr × Env × Nat)} {e : Expr} {env : Env} {n : Nat} (h : (e, env, n) ∈ W) :
    InW W (env, e) := ⟨_, h, rfl⟩

theorem InW.cons {W : List (Expr × Env × Nat)} {q : Expr × Env × Nat} {p : Point} (h : InW W p) :
    InW (q :: W) p :=
  let ⟨r, hr, he⟩ := h; ⟨r, List.mem_cons_of_mem _ hr, he⟩

theorem InW.append_left {W V : List (Expr × Env × Nat)} {p : Point} (h : InW W p) : InW (W ++ V) p :=
  let ⟨r, hr, he⟩ := h; ⟨r, List.mem_append_left _ hr, he⟩

theorem InW.append_right {W V : List (Expr × Env × Nat)} {p : Point} (h : InW V p) : InW (W ++ V) p :=
  let ⟨r, hr, he⟩ := h; ⟨r, List.mem_append_right _ hr, he⟩

/-- The walk starts at its own point. -/
theorem mem_lowerEnvs2_head (cx : Scc.Lower.Ctx) (env : Env) (n : Nat) (e : Expr) :
    (e, env, n) ∈ lowerEnvs2 cx env n e := by
  cases e <;> simp [lowerEnvs2]

theorem inW_here {cx : Scc.Lower.Ctx} {env : Env} {n : Nat} {e : Expr} {p : Point} (h : some (env, e) = some p) :
    InW (lowerEnvs2 cx env n e) p := by
  cases h; exact InW.head (mem_lowerEnvs2_head cx env n e)

theorem marks_of_hm {α : Type} {P : Point} {m : B α} (hm : HM (some P) m) {s : BState} {a : α} {s' : BState}
    (hr : m { s with here := some P } = .ok (a, s')) : ∀ mk ∈ s'.marks, mk ∈ s.marks ∨ some P = some mk.2 :=
  (hm _ a s' rfl hr).2

theorem markAt_ok {n : Node} {p : Point} {s s' : BState} {a : Unit} (h : markAt n p s = .ok (a, s')) :
    s'.next = s.next ∧ s'.cur = s.cur ∧ s'.here = s.here ∧
      ∀ mk ∈ s'.marks, (mk ∈ s.marks ∧ (mk.1 != n) = true) ∨ mk = (n, p) := by
  cases h
  refine ⟨rfl, rfl, rfl, fun mk hk => ?_⟩
  simp only [Array.mem_push, List.mem_toArray, List.mem_filter, Array.mem_toList_iff] at hk
  exact hk

theorem terminate_ok {t : Term} {s s' : BState} {a : Unit} (h : terminate t s = .ok (a, s')) :
    s'.next = s.next ∧ s'.marks = s.marks := by
  unfold terminate at h; rw [Scc.Lower.Inv.modify_eq] at h; cases h; constructor <;> split <;> rfl

/-- `startBlock l` adds marks only at `l`'s start. -/
theorem startBlock_marks (l : Label) (s t : BState) (h : startBlock l s = .ok ((), t)) :
    ∀ mk ∈ t.marks, mk ∈ s.marks ∨ mk.1 = .block l := by
  unfold startBlock at h
  rcases hc : s.cur with _ | ⟨l', is⟩ <;> rcases hh : s.here with _ | p <;>
    simp [hc, hh, bind, StateT.bind, get, getThe, MonadStateOf.get, StateT.get, Except.bind, terminate,
      modify, modifyGet, MonadStateOf.modifyGet, StateT.modifyGet, Except.pure, StateT.pure, pure, markAt] at h <;>
    subst h <;> simp <;>
    (intro a b c hk; first | exact Or.inl hk | (rcases hk with ⟨hk, -⟩ | ⟨hk, -⟩ <;> simp [hk]))

theorem block_bne_self (l : Label) : (Node.block l != Node.block l) = false := by
  have : (Node.block l == Node.block l) = true := by show (l == l) = true; simp
  show (!(Node.block l == Node.block l)) = false
  rw [this]; rfl

/-- `startBlock l; markAt (.block l) p`: the old marks, and one at `p`. -/
theorem startMark_marks {l : Label} {p : Point} {s t u : BState} {a : Unit} (h1 : startBlock l s = .ok ((), t))
    (h2 : markAt (.block l) p t = .ok (a, u)) : ∀ mk ∈ u.marks, mk ∈ s.marks ∨ mk.2 = p := by
  intro mk hk
  rcases (markAt_ok h2).2.2.2 mk hk with ⟨hk, hb⟩ | rfl
  · rcases startBlock_marks l s t h1 mk hk with hk | hk
    · exact Or.inl hk
    · rw [hk, block_bne_self] at hb; cases hb
  · exact Or.inr rfl

/-- **The lowering marks only points of its walk**: run from a state with an
open block, every mark `lowerExpr cx env e` adds is at a point of
`lowerEnvs2 cx env n e`, `n` the state's counter. -/
theorem lowerExpr_marks (cx : Scc.Lower.Ctx) (e : Expr) : ∀ (env : Env) (s s' : BState), s.cur.isSome = true →
    lowerExpr cx env e s = .ok ((), s') →
    ∀ mk ∈ s'.marks, mk ∈ s.marks ∨ InW (lowerEnvs2 cx env s.next e) mk.2 := by
  induction e with
  | let_ x op e ih =>
    intro env s s' hc hr
    have h0 : setHere (env, Expr.let_ x op e) s = .ok ((), { s with here := some (env, .let_ x op e) }) := rfl
    rw [lowerExpr, Scc.Lower.Inv.bind_ok h0] at hr
    have hc1 : ∀ P : Point, (BState.cur { s with here := some P }).isSome = true := fun _ => hc
    obtain ⟨⟨t, ws⟩, s2, h1, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    obtain ⟨hh2, hm2⟩ := hm_lowerOp _ cx env x op _ _ s2 rfl h1
    have hc2 : s2.cur.isSome = true := kc_lowerOp cx env x op _ _ s2 (hc1 _) h1
    have cont : ∀ s3 : BState, s3.next = s2.next → s3.cur = s2.cur → s3.here = s2.here →
        (∀ mk ∈ s3.marks, mk ∈ s2.marks ∨ mk.2 = ((x, t, ws) :: env, e)) →
        (markWords t ws >>= fun _ => lowerExpr cx ((x, t, ws) :: env) e) s3 = .ok ((), s') →
        ∀ mk ∈ s'.marks, mk ∈ s.marks ∨ InW (lowerEnvs2 cx env s.next (.let_ x op e)) mk.2 := by
      intro s3 hn3 hcur3 hh3 hm3 hr
      obtain ⟨_, s4, h4, hr⟩ := bind_ok_inv hr
      have hc3 : s3.cur.isSome = true := by rw [hcur3]; exact hc2
      have hc4 := kc_markWords t ws s3 _ s4 hc3 h4
      obtain ⟨-, hm4⟩ := hm_markWords _ t ws s3 _ s4 (hh3.trans hh2) h4
      have hr4 := resp_markWords t ws s2 s3 ⟨hn3.symm, by rw [hcur3]⟩
      rcases h4' : markWords t ws s2 with _ | ⟨u, s4'⟩ <;> rw [h4', h4] at hr4 <;> simp only [ResRel] at hr4
      obtain ⟨-, hn4, -⟩ := hr4
      have hl : letStep cx env x op e s = .ok ((t, ws), s4') := by
        unfold letStep
        exact (Scc.Lower.Inv.bind_ok h0).trans ((Scc.Lower.Inv.bind_ok h1).trans
          ((Scc.Lower.Inv.bind_ok h4').trans rfl))
      have hrun : runB (letStep cx env x op e) s.next = some ((t, ws), s4.next) :=
        (runB_some_iff (resp_letStep cx env x op e) (s := s) hc).2 ⟨s4', hl, hn4⟩
      have hW : lowerEnvs2 cx env s.next (.let_ x op e) =
          (.let_ x op e, env, s.next) :: lowerEnvs2 cx ((x, t, ws) :: env) s4.next e := by
        rw [lowerEnvs2, hrun]
      intro mk hk
      rcases ih _ s4 s' hc4 hr mk hk with hk | hk
      · rcases hm4 mk hk with hk | hk
        · rcases hm3 mk hk with hk | hk
          · rcases hm2 mk hk with hk | hk
            · exact Or.inl hk
            · exact Or.inr (inW_here hk)
          · right; rw [hW, hk]; exact InW.cons (InW.head (mem_lowerEnvs2_head _ _ _ _))
        · exact Or.inr (inW_here hk)
      · right; rw [hW]; exact InW.cons hk
    cases op
    all_goals first
      | exact cont s2 rfl rfl rfl (fun mk h => Or.inl h) hr
      | skip
    dsimp only at hr
    split at hr
    · obtain ⟨d, s3, hg, hr⟩ := bind_ok_inv hr
      cases hg
      revert hr
      generalize Array.back? _ = o
      rcases o with _ | ⟨_ | _, _⟩ <;> intro hr
      · exact cont s2 rfl rfl rfl (fun mk h => Or.inl h) hr
      · exact cont s2 rfl rfl rfl (fun mk h => Or.inl h) hr
      · obtain ⟨_, s3, hm, hr⟩ := bind_ok_inv hr
        obtain ⟨n3, c3, h3, m3⟩ := markAt_ok hm
        exact cont s3 n3 c3 h3 (fun mk hk => (m3 mk hk).imp (·.1) (congrArg Prod.snd)) hr
    · exact cont s2 rfl rfl rfl (fun mk h => Or.inl h) hr
  | split a x y e ih =>
    intro env s s' hc hr
    have h0 : setHere (env, Expr.split a x y e) s = .ok ((), { s with here := some (env, .split a x y e) }) := rfl
    rw [lowerExpr, Scc.Lower.Inv.bind_ok h0] at hr
    have hc1 : ∀ P : Point, (BState.cur { s with here := some P }).isSome = true := fun _ => hc
    obtain ⟨⟨t, ws⟩, s2, h2, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    obtain ⟨⟨u, w⟩, s3, h3, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    obtain ⟨k, s4, h4, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    have hl : splitStep env a { s with here := some (env, .split a x y e) } = .ok ((u, w, ws, k), s4) := by
      unfold splitStep
      exact (Scc.Lower.Inv.bind_ok h2).trans ((Scc.Lower.Inv.bind_ok h3).trans
        ((Scc.Lower.Inv.bind_ok h4).trans rfl))
    have hc4 := kc_splitStep env a _ _ s4 (hc1 _) hl
    obtain ⟨-, hm4⟩ := hm_splitStep _ env a _ _ s4 rfl hl
    have hrun : runB (splitStep env a) s.next = some ((u, w, ws, k), s4.next) :=
      (runB_some_iff (resp_splitStep env a) (hc1 _)).2
        ⟨s4, hl, rfl⟩
    intro mk hk
    rcases ih _ s4 s' hc4 hr mk hk with hk | hk
    · rcases hm4 mk hk with hk | hk
      · exact Or.inl hk
      · exact Or.inr (inW_here hk)
    · right; rw [lowerEnvs2, hrun]; exact InW.cons hk
  | unpack a i x e ih =>
    intro env s s' hc hr
    have h0 : setHere (env, Expr.unpack a i x e) s = .ok ((), { s with here := some (env, .unpack a i x e) }) :=
      rfl
    rw [lowerExpr, Scc.Lower.Inv.bind_ok h0] at hr
    have hc1 : ∀ P : Point, (BState.cur { s with here := some P }).isSome = true := fun _ => hc
    obtain ⟨⟨t, ws⟩, s2, h2, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    have hc2 := kc_evalAt env a _ _ s2 (hc1 _) h2
    obtain ⟨-, hm2⟩ := hm_evalAt _ env a _ _ s2 rfl h2
    split at hr
    · subst_vars
      have hrun : runB (evalAt env a) s.next = some ((_, ws), s2.next) :=
        (runB_some_iff (resp_evalAt env a) (hc1 _)).2 ⟨s2, h2, rfl⟩
      intro mk hk
      rcases ih _ s2 s' hc2 hr mk hk with hk | hk
      · rcases hm2 mk hk with hk | hk
        · exact Or.inl hk
        · exact Or.inr (inW_here hk)
      · right; rw [lowerEnvs2, hrun]; exact InW.cons hk
    · cases hr
  | unpackT a α x e ih =>
    intro env s s' hc hr
    have h0 : setHere (env, Expr.unpackT a α x e) s =
        .ok ((), { s with here := some (env, .unpackT a α x e) }) := rfl
    rw [lowerExpr, Scc.Lower.Inv.bind_ok h0] at hr
    have hc1 : ∀ P : Point, (BState.cur { s with here := some P }).isSome = true := fun _ => hc
    obtain ⟨⟨t, ws⟩, s2, h2, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    have hc2 := kc_evalAt env a _ _ s2 (hc1 _) h2
    obtain ⟨-, hm2⟩ := hm_evalAt _ env a _ _ s2 rfl h2
    split at hr
    · subst_vars
      have hrun : runB (evalAt env a) s.next = some ((_, ws), s2.next) :=
        (runB_some_iff (resp_evalAt env a) (hc1 _)).2 ⟨s2, h2, rfl⟩
      intro mk hk
      rcases ih _ s2 s' hc2 hr mk hk with hk | hk
      · rcases hm2 mk hk with hk | hk
        · exact Or.inl hk
        · exact Or.inr (inW_here hk)
      · right; rw [lowerEnvs2, hrun]; exact InW.cons hk
    · cases hr
  | ifeq a b yes no ihy ihn =>
    intro env s s' hc hr
    have h0 : setHere (env, Expr.ifeq a b yes no) s =
        .ok ((), { s with here := some (env, .ifeq a b yes no) }) := rfl
    rw [lowerExpr, Scc.Lower.Inv.bind_ok h0] at hr
    have hc1 : ∀ P : Point, (BState.cur { s with here := some P }).isSome = true := fun _ => hc
    obtain ⟨p, s2, h2, hr⟩ := bind_ok_inv hr
    obtain ⟨q, s3, h3, hr⟩ := bind_ok_inv hr
    obtain ⟨ly, s4, h4, hr⟩ := bind_ok_inv hr
    obtain ⟨ln, s5, h5, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s6, h6, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s7, h7, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s8, h8, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s9, h9, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s10, h10, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s11, h11, hr⟩ := bind_ok_inv hr
    have hl : ifStep env a b { s with here := some (env, .ifeq a b yes no) } = .ok ((), s5) := by
      unfold ifStep
      exact (Scc.Lower.Inv.bind_ok h2).trans ((Scc.Lower.Inv.bind_ok h3).trans
        ((Scc.Lower.Inv.bind_ok h4).trans ((Scc.Lower.Inv.bind_ok h5).trans rfl)))
    obtain ⟨-, hm5⟩ := hm_ifStep _ env a b _ _ s5 rfl hl
    have hrun : runB (ifStep env a b) s.next = some ((), s5.next) :=
      (runB_some_iff (resp_ifStep env a b) (hc1 _)).2
        ⟨s5, hl, rfl⟩
    obtain ⟨hn6, hk6⟩ := terminate_ok h6
    have hm8 := startMark_marks h7 h8
    obtain ⟨s7', h7', hn7, hc7⟩ := startBlock_shape ly s6
    rw [h7'] at h7; cases h7
    obtain ⟨hn8, hc8, -, -⟩ := markAt_ok h8
    have hc8' : s8.cur.isSome = true := by rw [hc8]; exact hc7
    have hrunY : runB (lowerExpr cx env yes) s8.next = _ :=
      (runB_some_iff (resp_lowerExpr cx yes env) hc8').2 ⟨s9, h9, rfl⟩
    have hm11 := startMark_marks h10 h11
    obtain ⟨s10', h10', hn10, hc10⟩ := startBlock_shape ln s9
    rw [h10'] at h10; cases h10
    obtain ⟨hn11, hc11, -, -⟩ := markAt_ok h11
    have hc11' : s11.cur.isSome = true := by rw [hc11]; exact hc10
    have hn85 : s8.next = s5.next := hn8.trans (hn7.trans hn6)
    have hW : lowerEnvs2 cx env s.next (.ifeq a b yes no) = (.ifeq a b yes no, env, s.next) ::
        (lowerEnvs2 cx env s8.next yes ++ lowerEnvs2 cx env s11.next no) := by
      rw [lowerEnvs2, hrun]
      dsimp only
      rw [← hn85, hrunY]
      dsimp only
      rw [hn11, hn10]
    intro mk hk
    rw [hW]
    rcases ihn _ s11 s' hc11' hr mk hk with hk | hk
    · rcases hm11 mk hk with hk | hk
      · rcases ihy _ s8 s9 hc8' h9 mk hk with hk | hk
        · rcases hm8 mk hk with hk | hk
          · rw [hk6] at hk
            rcases hm5 mk hk with hk | hk
            · exact Or.inl hk
            · exact Or.inr ⟨_, List.mem_cons_self .., Option.some.inj hk⟩
          · right; rw [hk]; exact InW.cons (InW.append_left (InW.head (mem_lowerEnvs2_head _ _ _ _)))
        · exact Or.inr (InW.cons (InW.append_left hk))
      · right; rw [hk]; exact InW.cons (InW.append_right (InW.head (mem_lowerEnvs2_head _ _ _ _)))
    · exact Or.inr (InW.cons (InW.append_right hk))
  | iflt a b x lt ge ihy ihn =>
    intro env s s' hc hr
    have h0 : setHere (env, Expr.iflt a b x lt ge) s =
        .ok ((), { s with here := some (env, .iflt a b x lt ge) }) := rfl
    rw [lowerExpr, Scc.Lower.Inv.bind_ok h0] at hr
    have hc1 : ∀ P : Point, (BState.cur { s with here := some P }).isSome = true := fun _ => hc
    obtain ⟨⟨t, aw⟩, s1, h1, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    obtain ⟨p, s2, h2, hr⟩ := bind_ok_inv hr
    obtain ⟨q, s3, h3, hr⟩ := bind_ok_inv hr
    obtain ⟨ly, s4, h4, hr⟩ := bind_ok_inv hr
    obtain ⟨ln, s5, h5, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s6, h6, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    obtain ⟨_, s7, h7, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s8, h8, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s9, h9, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s10, h10, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s11, h11, hr⟩ := bind_ok_inv hr
    have hl : ifltStep env a b { s with here := some (env, .iflt a b x lt ge) } = .ok ((t, p), s5) := by
      unfold ifltStep
      exact (Scc.Lower.Inv.bind_ok h1).trans ((Scc.Lower.Inv.bind_ok h2).trans ((Scc.Lower.Inv.bind_ok h3).trans
        ((Scc.Lower.Inv.bind_ok h4).trans ((Scc.Lower.Inv.bind_ok h5).trans rfl))))
    obtain ⟨-, hm5⟩ := hm_ifltStep _ env a b _ _ s5 rfl hl
    have hrun : runB (ifltStep env a b) s.next = some ((t, p), s5.next) :=
      (runB_some_iff (resp_ifltStep env a b) (hc1 _)).2 ⟨s5, hl, rfl⟩
    obtain ⟨hn6, hk6⟩ := terminate_ok h6
    have hm8 := startMark_marks h7 h8
    obtain ⟨s7', h7', hn7, hc7⟩ := startBlock_shape ly s6
    rw [h7'] at h7; cases h7
    obtain ⟨hn8, hc8, -, -⟩ := markAt_ok h8
    have hc8' : s8.cur.isSome = true := by rw [hc8]; exact hc7
    have hrunY : runB (lowerExpr cx ((x, t, [p]) :: env) lt) s8.next = _ :=
      (runB_some_iff (resp_lowerExpr cx lt _) hc8').2 ⟨s9, h9, rfl⟩
    have hm11 := startMark_marks h10 h11
    obtain ⟨s10', h10', hn10, hc10⟩ := startBlock_shape ln s9
    rw [h10'] at h10; cases h10
    obtain ⟨hn11, hc11, -, -⟩ := markAt_ok h11
    have hc11' : s11.cur.isSome = true := by rw [hc11]; exact hc10
    have hn85 : s8.next = s5.next := hn8.trans (hn7.trans hn6)
    have hW : lowerEnvs2 cx env s.next (.iflt a b x lt ge) = (.iflt a b x lt ge, env, s.next) ::
        (lowerEnvs2 cx ((x, t, [p]) :: env) s8.next lt ++ lowerEnvs2 cx ((x, t, [p]) :: env) s11.next ge) := by
      rw [lowerEnvs2, hrun]
      dsimp only
      rw [← hn85, hrunY]
      dsimp only
      rw [hn11, hn10]
    intro mk hk
    rw [hW]
    rcases ihn _ s11 s' hc11' hr mk hk with hk | hk
    · rcases hm11 mk hk with hk | hk
      · rcases ihy _ s8 s9 hc8' h9 mk hk with hk | hk
        · rcases hm8 mk hk with hk | hk
          · rw [hk6] at hk
            rcases hm5 mk hk with hk | hk
            · exact Or.inl hk
            · exact Or.inr ⟨_, List.mem_cons_self .., Option.some.inj hk⟩
          · right; rw [hk]; exact InW.cons (InW.append_left (InW.head (mem_lowerEnvs2_head _ _ _ _)))
        · exact Or.inr (InW.cons (InW.append_left hk))
      · right; rw [hk]; exact InW.cons (InW.append_right (InW.head (mem_lowerEnvs2_head _ _ _ _)))
    · exact Or.inr (InW.cons (InW.append_right hk))
  | ifnull a isNull y nonNull ihy ihn =>
    intro env s s' hc hr
    have h0 : setHere (env, Expr.ifnull a isNull y nonNull) s =
        .ok ((), { s with here := some (env, .ifnull a isNull y nonNull) }) := rfl
    rw [lowerExpr, Scc.Lower.Inv.bind_ok h0] at hr
    have hc1 : ∀ P : Point, (BState.cur { s with here := some P }).isSome = true := fun _ => hc
    obtain ⟨⟨t, aw⟩, s1, h1, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    obtain ⟨p, s2, h2, hr⟩ := bind_ok_inv hr
    obtain ⟨⟨yt, yw⟩, s3, h3, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    obtain ⟨ln, s4, h4, hr⟩ := bind_ok_inv hr
    obtain ⟨ly, s5, h5, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s6, h6, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    obtain ⟨_, s7, h7, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s8, h8, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s9, h9, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    obtain ⟨_, s10, h10, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s11, h11, hr⟩ := bind_ok_inv hr
    have hl : ifnullStep env a { s with here := some (env, .ifnull a isNull y nonNull) } =
        .ok (((yt, yw), p), s5) := by
      unfold ifnullStep
      exact (Scc.Lower.Inv.bind_ok h1).trans ((Scc.Lower.Inv.bind_ok h2).trans ((Scc.Lower.Inv.bind_ok h3).trans
        ((Scc.Lower.Inv.bind_ok h4).trans ((Scc.Lower.Inv.bind_ok h5).trans rfl))))
    obtain ⟨-, hm5⟩ := hm_ifnullStep _ env a _ _ s5 rfl hl
    have hrun : runB (ifnullStep env a) s.next = some (((yt, yw), p), s5.next) :=
      (runB_some_iff (resp_ifnullStep env a) (hc1 _)).2 ⟨s5, hl, rfl⟩
    obtain ⟨hn6, hk6⟩ := terminate_ok h6
    have hm8 := startMark_marks h7 h8
    obtain ⟨s7', h7', hn7, hc7⟩ := startBlock_shape ln s6
    rw [h7'] at h7; cases h7
    obtain ⟨hn8, hc8, -, -⟩ := markAt_ok h8
    have hc8' : s8.cur.isSome = true := by rw [hc8]; exact hc7
    have hrunY : runB (lowerExpr cx env isNull) s8.next = _ :=
      (runB_some_iff (resp_lowerExpr cx isNull env) hc8').2 ⟨s9, h9, rfl⟩
    have hm11 := startMark_marks h10 h11
    obtain ⟨s10', h10', hn10, hc10⟩ := startBlock_shape ly s9
    rw [h10'] at h10; cases h10
    obtain ⟨hn11, hc11, -, -⟩ := markAt_ok h11
    have hc11' : s11.cur.isSome = true := by rw [hc11]; exact hc10
    have hn85 : s8.next = s5.next := hn8.trans (hn7.trans hn6)
    have hW : lowerEnvs2 cx env s.next (.ifnull a isNull y nonNull) = (.ifnull a isNull y nonNull, env, s.next) ::
        (lowerEnvs2 cx env s8.next isNull ++
          lowerEnvs2 cx ((y, yt, yw) :: env) s11.next nonNull) := by
      rw [lowerEnvs2, hrun]
      dsimp only
      rw [← hn85, hrunY]
      dsimp only
      rw [hn11, hn10]
    intro mk hk
    rw [hW]
    rcases ihn _ s11 s' hc11' hr mk hk with hk | hk
    · rcases hm11 mk hk with hk | hk
      · rcases ihy _ s8 s9 hc8' h9 mk hk with hk | hk
        · rcases hm8 mk hk with hk | hk
          · rw [hk6] at hk
            rcases hm5 mk hk with hk | hk
            · exact Or.inl hk
            · exact Or.inr ⟨_, List.mem_cons_self .., Option.some.inj hk⟩
          · right; rw [hk]; exact InW.cons (InW.append_left (InW.head (mem_lowerEnvs2_head _ _ _ _)))
        · exact Or.inr (InW.cons (InW.append_left hk))
      · right; rw [hk]; exact InW.cons (InW.append_right (InW.head (mem_lowerEnvs2_head _ _ _ _)))
    · exact Or.inr (InW.cons (InW.append_right hk))
  | cas acq rel w e v t ok fail ihy ihn =>
    intro env s s' hc hr
    have h0 : setHere (env, Expr.cas acq rel w e v t ok fail) s =
        .ok ((), { s with here := some (env, .cas acq rel w e v t ok fail) }) := rfl
    rw [lowerExpr, Scc.Lower.Inv.bind_ok h0] at hr
    have hc1 : ∀ P : Point, (BState.cur { s with here := some P }).isSome = true := fun _ => hc
    obtain ⟨⟨ev, d, lok, lfail⟩, s5, h5, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    obtain ⟨_, s6, h6, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    obtain ⟨_, s7, h7, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s8, h8, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s9, h9, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    obtain ⟨_, s10, h10, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s11, h11, hr⟩ := bind_ok_inv hr
    obtain ⟨-, hm5⟩ := hm_casHead _ cx env w e v _ _ s5 rfl h5
    have hrun : runB (Scc.Lower.casHead cx env w e v) s.next = some ((ev, d, lok, lfail), s5.next) :=
      (runB_some_iff (resp_casHead cx env w e v) (hc1 _)).2 ⟨s5, h5, rfl⟩
    obtain ⟨hn6, hk6⟩ := terminate_ok h6
    have hm8 := startMark_marks h7 h8
    obtain ⟨s7', h7', hn7, hc7⟩ := startBlock_shape lok s6
    rw [h7'] at h7; cases h7
    obtain ⟨hn8, hc8, -, -⟩ := markAt_ok h8
    have hc8' : s8.cur.isSome = true := by rw [hc8]; exact hc7
    have hrunY : runB (lowerExpr cx ((t, .unit, []) :: env) ok) s8.next = _ :=
      (runB_some_iff (resp_lowerExpr cx ok _) hc8').2 ⟨s9, h9, rfl⟩
    have hm11 := startMark_marks h10 h11
    obtain ⟨s10', h10', hn10, hc10⟩ := startBlock_shape lfail s9
    rw [h10'] at h10; cases h10
    obtain ⟨hn11, hc11, -, -⟩ := markAt_ok h11
    have hc11' : s11.cur.isSome = true := by rw [hc11]; exact hc10
    have hn85 : s8.next = s5.next := hn8.trans (hn7.trans hn6)
    have hW : lowerEnvs2 cx env s.next (.cas acq rel w e v t ok fail) = (.cas acq rel w e v t ok fail, env, s.next) ::
        (lowerEnvs2 cx ((t, .unit, []) :: env) s8.next ok ++ lowerEnvs2 cx env s11.next fail) := by
      rw [lowerEnvs2, hrun]
      dsimp only
      rw [← hn85, hrunY]
      dsimp only
      rw [hn11, hn10]
    intro mk hk
    rw [hW]
    rcases ihn _ s11 s' hc11' hr mk hk with hk | hk
    · rcases hm11 mk hk with hk | hk
      · rcases ihy _ s8 s9 hc8' h9 mk hk with hk | hk
        · rcases hm8 mk hk with hk | hk
          · rw [hk6] at hk
            rcases hm5 mk hk with hk | hk
            · exact Or.inl hk
            · exact Or.inr ⟨_, List.mem_cons_self .., Option.some.inj hk⟩
          · right; rw [hk]; exact InW.cons (InW.append_left (InW.head (mem_lowerEnvs2_head _ _ _ _)))
        · exact Or.inr (InW.cons (InW.append_left hk))
      · right; rw [hk]; exact InW.cons (InW.append_right (InW.head (mem_lowerEnvs2_head _ _ _ _)))
    · exact Or.inr (InW.cons (InW.append_right hk))
  | case a x e₁ y e₂ ih1 ih2 =>
    intro env s s' hc hr
    have h0 : setHere (env, Expr.case a x e₁ y e₂) s =
        .ok ((), { s with here := some (env, .case a x e₁ y e₂) }) := rfl
    rw [lowerExpr, Scc.Lower.Inv.bind_ok h0] at hr
    have hc1 : ∀ P : Point, (BState.cur { s with here := some P }).isSome = true := fun _ => hc
    obtain ⟨⟨t, ws⟩, s1, h1, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    obtain ⟨⟨u, w⟩, s2, h2, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    obtain ⟨⟨lx, jx, ly, jy⟩, s3, h3, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    obtain ⟨_, s7, h7, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s8, h8, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s9, h9, hr⟩ := bind_ok_inv hr
    try dsimp only at hr
    obtain ⟨_, s10, h10, hr⟩ := bind_ok_inv hr
    obtain ⟨_, s11, h11, hr⟩ := bind_ok_inv hr
    have hl : caseStep env a { s with here := some (env, .case a x e₁ y e₂) } = .ok ((u, w, jx, jy), s3) := by
      unfold caseStep
      exact (Scc.Lower.Inv.bind_ok h1).trans ((Scc.Lower.Inv.bind_ok h2).trans
        ((Scc.Lower.Inv.bind_ok h3).trans rfl))
    obtain ⟨-, hm3⟩ := hm_caseStep _ env a _ _ s3 rfl hl
    have hrun : runB (caseStep env a) s.next = some ((u, w, jx, jy), s3.next) :=
      (runB_some_iff (resp_caseStep env a) (hc1 _)).2 ⟨s3, hl, rfl⟩
    have hm8 := startMark_marks h7 h8
    obtain ⟨s7', h7', hn7, hc7⟩ := startBlock_shape lx s3
    rw [h7'] at h7; cases h7
    obtain ⟨hn8, hc8, -, -⟩ := markAt_ok h8
    have hc8' : s8.cur.isSome = true := by rw [hc8]; exact hc7
    have hrunY : runB (lowerExpr cx ((x, u, jx.map .reg) :: env) e₁) s8.next = _ :=
      (runB_some_iff (resp_lowerExpr cx e₁ _) hc8').2 ⟨s9, h9, rfl⟩
    have hm11 := startMark_marks h10 h11
    obtain ⟨s10', h10', hn10, hc10⟩ := startBlock_shape ly s9
    rw [h10'] at h10; cases h10
    obtain ⟨hn11, hc11, -, -⟩ := markAt_ok h11
    have hc11' : s11.cur.isSome = true := by rw [hc11]; exact hc10
    have hn83 : s8.next = s3.next := hn8.trans hn7
    have hW : lowerEnvs2 cx env s.next (.case a x e₁ y e₂) = (.case a x e₁ y e₂, env, s.next) ::
        (lowerEnvs2 cx ((x, u, jx.map .reg) :: env) s8.next e₁ ++
          lowerEnvs2 cx ((y, w, jy.map .reg) :: env) s11.next e₂) := by
      rw [lowerEnvs2, hrun]
      dsimp only
      rw [← hn83, hrunY]
      dsimp only
      rw [hn11, hn10]
    intro mk hk
    rw [hW]
    rcases ih2 _ s11 s' hc11' hr mk hk with hk | hk
    · rcases hm11 mk hk with hk | hk
      · rcases ih1 _ s8 s9 hc8' h9 mk hk with hk | hk
        · rcases hm8 mk hk with hk | hk
          · rcases hm3 mk hk with hk | hk
            · exact Or.inl hk
            · exact Or.inr ⟨_, List.mem_cons_self .., Option.some.inj hk⟩
          · right; rw [hk]; exact InW.cons (InW.append_left (InW.head (mem_lowerEnvs2_head _ _ _ _)))
        · exact Or.inr (InW.cons (InW.append_left hk))
      · right; rw [hk]; exact InW.cons (InW.append_right (InW.head (mem_lowerEnvs2_head _ _ _ _)))
    · exact Or.inr (InW.cons (InW.append_right hk))
  | _ =>
    intro env s s' _ hr
    rw [lowerExpr, Scc.Lower.Inv.bind_ok (show setHere _ s = .ok ((), { s with here := some _ }) from rfl)] at hr
    try dsimp only at hr
    refine fun mk hk => (marks_of_hm ?_ hr mk hk).imp id inW_here
    hm
    all_goals contradiction

end Marks

end Spike.Lib.LowerNode
