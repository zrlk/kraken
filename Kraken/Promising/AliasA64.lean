/-
**Address aliases on AArch64** (`Kraken/Promising/Alias.lean`): top byte ignore, colours in
the top byte (`lowerBit` 55), over `isaLSE2` (FEAT_LSE2: single-copy-atomic 16-byte `LDP`/`STP`
and `CASP`).

- `AArch64.AliasInv` (W2 on a thread state).
- `AArch64.alias_toEv`: under strict sized declarations, for every effect tree with no merging
  pair (`Effects.NoPairMerge`), `alias ∘ toEv ds` is "normalise before resolve".
- Totality: `AArch64.caspTree_aliasG_total` (the aliased `CASP` tree: its two halves stay
  distinct locations, normalising keeps the page offset), `AArch64.toEv_aliasG_total`,
  `AArch64.toEvCASP_aliasG_total`, and the instance `Lower.A64.aisaLSE2_execTotal`.
- 16-byte accesses: the adapter decides "one 16-byte access" (`pairIsOneLoc`, `caspIsOneLoc`) on
  the raw address. With empty declarations and `Decls.pairUndeclOne` that decision does not
  depend on the colour (`AArch64.pairUndeclOneAt_norm`), so a coloured 16-aligned pair is one
  16-byte access at the normal address: `aexec_ldp_lse2_strict`, `aexec_stp_lse2_strict`,
  `aexec_casp16_strict` (one rewrite of `exec_ldp_lse2` etc. plus the strict shape lemma).
- Lifting `Lower/EventsA64.lean`: `aexec_ldr` (one rewrite of `exec_ldr`), `aexec_ldr_strict`,
  `aexec_ldr_coloured`.
-/
import Kraken.Promising.AliasStrict
import Kraken.Promising.AliasMachine
import Kraken.Promising.Lower.EventsA64
import Kraken.Promising.SLR.EnvG.A64DeclsBridge
import Kraken.Promising.LiveOkStepsA64

namespace Kraken.Promising

/-- Normalising keeps the 4 KiB page offset. -/
theorem AliasCfg.norm_setWidth12 (c : AliasCfg) (x : BitVec 64) : (c.norm x).setWidth 12 = x.setWidth 12 := by
  unfold AliasCfg.norm
  split
  · ext i hi
    have h12 : ∀ j (h : j < 12), (4095#12)[j]'h = true := by decide
    simp [BitVec.getElem_setWidth, AliasCfg.effMask]
    exact fun _ => h12 i hi
  · rfl

/-- Normalising keeps the address modulo 16. -/
theorem AliasCfg.norm_mod16 (c : AliasCfg) (x : BitVec 64) : c.norm x % 16#64 = x % 16#64 := by
  have h' := congrArg BitVec.toNat (c.norm_setWidth12 x)
  simp only [BitVec.toNat_setWidth] at h'
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_umod, BitVec.toNat_umod]
  have e : (16#64).toNat = 16 := rfl
  rw [e, ← Nat.mod_mod_of_dvd (c.norm x).toNat (show 16 ∣ 2 ^ 12 by decide),
    ← Nat.mod_mod_of_dvd x.toNat (show 16 ∣ 2 ^ 12 by decide), h']

/-- (W2) on an AArch64 thread state. -/
def AArch64.AliasInv (c : AliasCfg) (s : AArch64.State) : Prop := c.PrivUpper s.st.1.dmem

/-- **AArch64, every effect tree with no merging pair.** -/
theorem AArch64.alias_toEv {c : AliasCfg} {ds : Decls} (hs : ds.StrictSized) (eff : Effects)
    (hnp : eff.NoPairMerge ds) (h : EvTree.AllGood c ds (AArch64.toEv {} eff)) :
    EvTree.alias c ds (AArch64.toEv ds eff) = EvTree.reresolveN c ds (AArch64.toEv {} eff) := by
  rw [← AArch64.EnvG.toEv_reresolve ds eff hnp]
  exact EvTree.alias_reresolve hs _ h

/-- **With no declarations, `pairUndeclOne`'s test does not see the colour.** -/
theorem AArch64.pairUndeclOneAt_norm {ds : Decls} (h : ds.locs = []) (c : AliasCfg) (a : BitVec 64) :
    AArch64.pairUndeclOneAt ds (c.norm a) = AArch64.pairUndeclOneAt ds a := by
  simp [AArch64.pairUndeclOneAt, h, c.norm_mod16]

/-- What `aliasAtG` does to an access at `l`: a fault, or the continuation at a location with
`l`'s page offset, whatever the continuation. -/
theorem EvTree.aliasAtG_eff (c : AliasCfg) (ds : Decls) (l : Loc) :
    (∃ m, ∀ (σ : Type) (k : Loc → EvTree σ), aliasAtG c ds l k = .fault m) ∨
      ∃ l' : Loc, l'.addr.setWidth 12 = l.addr.setWidth 12 ∧ ∀ (σ : Type) (k : Loc → EvTree σ), aliasAtG c ds l k = k l' := by
  by_cases hc : c.coloured l.addr = true
  · by_cases hn : c.hitsNoAlias (c.norm l.addr) l.bytes = true
    · exact .inl ⟨_, fun _ k => aliasAtG_fault hc hn k⟩
    · have hn' : c.hitsNoAlias (c.norm l.addr) l.bytes = false := by simpa using hn
      cases hr : ds.resolve (c.norm l.addr) l.bytes with
      | error m => exact .inl ⟨m, fun _ k => by rw [aliasAtG_of_coloured hc hn' k]; unfold EvTree.access; rw [hr]⟩
      | ok l' =>
        refine .inr ⟨l', ?_, fun _ k => by rw [aliasAtG_of_coloured hc hn' k]; unfold EvTree.access; rw [hr]⟩
        rw [Decls.addr_of_resolve_ok hr, c.norm_setWidth12]
  · exact .inr ⟨l, rfl, fun _ k => aliasAtG_of_not_coloured (by simpa using hc) k⟩

/-- `Total` of an aliased tree, through `map`. -/
theorem EvTree.Total.map_aliasG {A : Arch} {tid : Nat} {iv : InstrViews} {σ τ : Type} {f : σ → τ} {cf : AliasCfg}
    {ds : Decls} {t : EvTree σ} (h : (EvTree.aliasG cf ds t).Total A tid iv) :
    (EvTree.aliasG cf ds (t.map f)).Total A tid iv := by
  rw [← EvTree.map_aliasG]; exact .map _ h

namespace AArch64

open Kraken

variable {A : Arch} {tid : Nat} {iv : InstrViews}

private theorem setWidth12_add_ne (addr : BitVec 64) (w : MemWidth) :
    (addr + w.bytesv).setWidth 12 ≠ addr.setWidth 12 := by
  cases w <;> simp [MemWidth.bytesv] <;> bv_omega

/-- A 16-byte-aligned pair has naturally aligned halves. -/
private theorem half_aligned {addr : BitVec 64} {w : MemWidth}
    (h : EvTree.naturallyAligned (2 * w.bytes) addr = true) :
    EvTree.naturallyAligned w.bytes addr = true ∧ EvTree.naturallyAligned w.bytes (addr + w.bytesv) = true := by
  cases w <;> simp only [EvTree.naturallyAligned, MemWidth.bytes, MemWidth.bytesv, beq_iff_eq] at h ⊢ <;>
    exact ⟨by omega, by rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega⟩

/-- **The aliased `CASP` tree is total**: as `caspTree_total`, with the effective locations of
the two halves, which differ (normalising keeps the page offset). -/
theorem caspTree_aliasG_total {σ : Type} {cf : AliasCfg} {ds' ds : Decls} {k : RmwKind} {addr : BitVec 64}
    {w : MemWidth} {cmp1 cmp2 new1 new2 : w.type} {ret : w.type → w.type → EvTree σ}
    (h : ∀ o1 o2, (EvTree.aliasG cf ds' (ret o1 o2)).Total A tid iv) :
    (EvTree.aliasG cf ds' (caspTree ds k addr cmp1 cmp2 new1 new2 ret)).Total A tid iv := by
  intro c hc hp hiv
  unfold caspTree
  split
  · exact EvTree.Total.fault _ c hc hp hiv
  rename_i hpa
  obtain ⟨hal1, hal2⟩ := half_aligned (by simpa using hpa)
  have ha1 : atomicOK ds.lse2 w.bytes addr true = true := by rw [atomicOK_eq]; exact hal1
  have ha2 : atomicOK ds.lse2 w.bytes (addr + w.bytesv) true = true := by rw [atomicOK_eq]; exact hal2
  rcases h1 : ds.resolve addr w.bytes with m1 | l1
  · -- the first half faults
    refine EvTree.exists_run_choose 0 (EvTree.exists_run_choose 0 ?_)
    simp only [accessH, EvTree.accessChecked, ha1, ha2, ite_true, EvTree.aliasG, Fin.isValue, Fin.val_zero, beq_self_eq_true, ite_true, EvTree.access, h1]
    exact ⟨_, List.mem_singleton.mpr rfl⟩
  rcases EvTree.aliasAtG_eff cf ds' l1 with ⟨f1, hf1⟩ | ⟨L1, hL1, he1⟩
  · -- the first half's alias faults
    refine EvTree.exists_run_choose 0 (EvTree.exists_run_choose 0 ?_)
    simp only [accessH, EvTree.accessChecked, ha1, ha2, ite_true, EvTree.aliasG, Fin.isValue, Fin.val_zero, beq_self_eq_true, ite_true, EvTree.access, h1, hf1]
    exact ⟨_, List.mem_singleton.mpr rfl⟩
  rcases h2 : ds.resolve (addr + w.bytesv) w.bytes with m2 | l2
  · -- the second half faults: `succ = 0`, no write
    refine EvTree.exists_run_choose 0 (EvTree.exists_run_choose 0 ?_)
    simp only [accessH, EvTree.accessChecked, ha1, ha2, ite_true, EvTree.aliasG, Fin.isValue, Fin.val_zero, beq_self_eq_true, ite_true, Nat.reduceBEq,
      Bool.false_eq_true, ite_false, EvTree.access, h1, h2, he1]
    refine EvTree.exists_run_rmw hc hp hiv fun _ _ _ _ _ => ?_
    exact ⟨_, List.mem_singleton.mpr rfl⟩
  rcases EvTree.aliasAtG_eff cf ds' l2 with ⟨f2, hf2⟩ | ⟨L2, hL2, he2⟩
  · refine EvTree.exists_run_choose 0 (EvTree.exists_run_choose 0 ?_)
    simp only [accessH, EvTree.accessChecked, ha1, ha2, ite_true, EvTree.aliasG, Fin.isValue, Fin.val_zero, beq_self_eq_true, ite_true, Nat.reduceBEq,
      Bool.false_eq_true, ite_false, EvTree.access, h1, h2, he1, hf2]
    refine EvTree.exists_run_rmw hc hp hiv fun _ _ _ _ _ => ?_
    exact ⟨_, List.mem_singleton.mpr rfl⟩
  have hne : L1 ≠ L2 := by
    intro e
    have e1 := Decls.addr_of_resolve_ok h1
    have e2 := Decls.addr_of_resolve_ok h2
    rw [e1] at hL1
    rw [e2] at hL2
    rw [e] at hL1
    exact setWidth12_add_ne addr w (hL2.symm.trans hL1)
  by_cases hm : ((c.mem.finalVal L1).setWidth w.bits == cmp1 && (c.mem.finalVal L2).setWidth w.bits == cmp2) = true
  · -- both halves match: `succ = 1`
    refine EvTree.exists_run_choose 1 (EvTree.exists_run_choose 0 ?_)
    simp only [accessH, EvTree.accessChecked, ha1, ha2, ite_true, EvTree.aliasG, Fin.isValue, Fin.val_zero, Fin.val_one, beq_self_eq_true, ite_true, EvTree.access,
      h1, h2, he1, he2]
    obtain ⟨hm1, hm2⟩ := Bool.and_eq_true_iff.mp hm
    refine EvTree.exists_run_rmw hc hp hiv fun c' hb' hp' hiv' hmem' => ?_
    simp only [hm1, ite_true, Option.map_some] at hmem'
    have hfv : c'.mem.finalVal L2 = c.mem.finalVal L2 := by
      rw [hmem', Live.TicketStep.finalVal_append]; exact ite_eq_right hne
    refine EvTree.exists_run_rmw hb' hp' hiv' fun c'' hb'' hp'' hiv'' _ => ?_
    rw [hfv, hm, Bool.true_beq]
    exact h _ _ c'' hb'' hp'' hiv''
  · -- some half mismatches: `succ = 0`, no write
    refine EvTree.exists_run_choose 0 (EvTree.exists_run_choose 0 ?_)
    simp only [accessH, EvTree.accessChecked, ha1, ha2, ite_true, EvTree.aliasG, Fin.isValue, Fin.val_zero, beq_self_eq_true, ite_true, Nat.reduceBEq,
      Bool.false_eq_true, ite_false, EvTree.access, h1, h2, he1, he2]
    refine EvTree.exists_run_rmw hc hp hiv fun c' hb' hp' hiv' hmem' => ?_
    simp only [Option.map_none] at hmem'
    refine EvTree.exists_run_rmw hb' hp' hiv' fun c'' hb'' hp'' hiv'' _ => ?_
    rw [hmem', Bool.eq_false_iff.mpr hm]
    exact h _ _ c'' hb'' hp'' hiv''

/-- `Total` of an aliased alignment-checked access: the unaligned branch is a fault. -/
theorem Total.aliasG_accessChecked {σ : Type} {cf : AliasCfg} {ds' ds : Decls} {ok : Bool} {rule : String}
    {a : BitVec 64} {n : Nat} {k : Loc → EvTree σ}
    (h : (EvTree.aliasG cf ds' (EvTree.access ds a n k)).Total A tid iv) :
    (EvTree.aliasG cf ds' (EvTree.accessChecked ok rule ds a n k)).Total A tid iv := by
  unfold EvTree.accessChecked; split
  · exact h
  · exact EvTree.Total.fault _

/-- **Every aliased AArch64 event tree is total.** -/
theorem toEv_aliasG_total (cf : AliasCfg) (ds' ds : Decls) (e : Effects) :
    (EvTree.aliasG cf ds' (toEv ds e)).Total A tid iv := by
  induction e with
  | done a => exact .done _
  | unimplemented msg => exact .fault _
  | syscall => exact .fault _
  | unaligned_sp sp => exact .fault _
  | nonmem_load dmem addr w ret ih =>
    simp only [toEv, accessH]
    refine Total.aliasG_accessChecked ?_
    simp only [EvTree.aliasG_access, EvTree.aliasG]
    exact .access fun _ => .aliasAtG fun _ => .load fun _ => ih _ _
  | nonmem_store dmem addr v ret ih =>
    simp only [toEv, accessH]
    refine Total.aliasG_accessChecked ?_
    simp only [EvTree.aliasG_access, EvTree.aliasG]
    exact .access fun _ => .aliasAtG fun _ => .store fun _ => ih _
  | sync_load k xcl dmem addr w ret ih =>
    simp only [toEv, accessH]
    refine Total.aliasG_accessChecked ?_
    simp only [EvTree.aliasG_access, EvTree.aliasG]
    exact .access fun _ => .aliasAtG fun _ => .load fun _ => ih _ _
  | sync_store k xcl dmem addr v ret ih =>
    simp only [toEv, accessH]
    refine Total.aliasG_accessChecked ?_
    simp only [EvTree.aliasG_access, EvTree.aliasG]
    exact .access fun _ => .aliasAtG fun _ => .store fun _ => ih _ _
  | rmw k noRet dmem addr w op ret ih =>
    simp only [toEv, accessH]
    refine Total.aliasG_accessChecked ?_
    simp only [EvTree.aliasG_access, EvTree.aliasG]
    exact .access fun _ => .aliasAtG fun _ => .rmw fun _ => ih _ _
  | sync_load_pair k xcl dmem addr w ret ih =>
    simp only [toEv, accessH]
    split
    · refine Total.aliasG_accessChecked ?_
      simp only [EvTree.aliasG_access, EvTree.aliasG]
      exact .access fun _ => .aliasAtG fun _ => .load fun _ => ih _ _ _
    · split
      · exact EvTree.Total.fault _
      · refine Total.aliasG_accessChecked ?_
        simp only [EvTree.aliasG_access, EvTree.aliasG]
        refine .access fun _ => .aliasAtG fun _ => .load fun _ => ?_
        refine Total.aliasG_accessChecked ?_
        simp only [EvTree.aliasG_access, EvTree.aliasG]
        exact .access fun _ => .aliasAtG fun _ => .load fun _ => ih _ _ _
  | sync_store_pair k xcl dmem addr v1 v2 ret ih =>
    simp only [toEv, accessH]
    split
    · refine Total.aliasG_accessChecked ?_
      simp only [EvTree.aliasG_access, EvTree.aliasG]
      exact .access fun _ => .aliasAtG fun _ => .store fun _ => ih _ _
    · split
      · exact EvTree.Total.fault _
      · refine Total.aliasG_accessChecked ?_
        simp only [EvTree.aliasG_access, EvTree.aliasG]
        refine .access fun _ => .aliasAtG fun _ => .store fun ok => ?_
        cases ok
        · simpa using ih _ _
        · simp only [ite_true]
          refine Total.aliasG_accessChecked ?_
          simp only [EvTree.aliasG_access, EvTree.aliasG]
          exact .access fun _ => .aliasAtG fun _ => .store fun _ => ih _ _
  | rmw_pair k dmem addr cmp1 cmp2 new1 new2 ret ih =>
    simp only [toEv]
    exact caspTree_aliasG_total fun _ _ => ih _ _ _
  | fence k ok ih =>
    simp only [toEv, EvTree.aliasG]
    exact .fence (ih ())
  | @undefined α inst ret ih =>
    cases inst with
    | bool =>
      simp only [toEv, EvTree.aliasG]
      exact .choose (by decide) fun _ => ih _
    | bitvec w => exact .fault _
    | statusFlags => exact .fault _
  | require_read_access addr w ok ih => exact ih ()
  | require_write_access addr w ok ih => exact ih ()
  | require_exec_access p ok ih => exact ih ()

/-- **`toEvCASP`'s aliased trees are total.** -/
theorem toEvCASP_aliasG_total (cf : AliasCfg) (ds' ds : Decls) (e : Effects) :
    (EvTree.aliasG cf ds' (toEvCASP ds e)).Total A tid iv := by
  induction e
  case require_read_access _ _ _ ih => exact ih ()
  case require_write_access _ _ _ ih => exact ih ()
  case require_exec_access _ _ ih => exact ih ()
  case rmw_pair k dmem addr w cmp1 cmp2 new1 new2 ret _ =>
    cases w
    case W64 =>
      simp only [toEvCASP]
      split
      · simp only [EvTree.aliasG_access, EvTree.aliasG]
        exact .access fun _ => .aliasAtG fun _ => .rmw fun _ => toEv_aliasG_total _ _ _ _
      · exact toEv_aliasG_total _ _ _ _
    all_goals exact toEv_aliasG_total _ _ _ _
  all_goals exact toEv_aliasG_total _ _ _ _

end AArch64

end Kraken.Promising

namespace Kraken.Promising.Lower.A64

open Kraken Kraken.Promising Kraken.Promising.AArch64

/-- The aliased AArch64 (LSE2) ISA. -/
abbrev aisaLSE2 (c : AliasCfg) : ISA := isaLSE2.aliasedG c fun s : State => s.decls

/-- **Every tree of the aliased `isaLSE2` is total.** -/
instance aisaLSE2_execTotal (c : AliasCfg) : (aisaLSE2 c).ExecTotal where
  total A tid iv s t ht := by
    obtain ⟨t₀, h0, rfl⟩ := ISA.aliasedG_exec_inv ht
    simp only [isaLSE2, execLSE2] at h0
    split at h0
    · cases h0
    · split at h0
      · cases h0; exact EvTree.Total.map_aliasG (toEv_aliasG_total _ _ _ _)
      · split at h0
        · cases h0; exact EvTree.Total.map_aliasG (toEvCASP_aliasG_total _ _ _ _)
        · cases h0; exact EvTree.Total.map_aliasG (toEv_aliasG_total _ _ _ _)

variable {st : State} {sz : Nat} {c : AliasCfg}

/-- **`exec_ldr`, aliased: one rewrite.** -/
theorem aexec_ldr {dst : RegOrZr .W64} {n : XReg} {i : Int64}
    (hc : CellAt st (.instr ⟨.W64, .LDR dst (.addr ⟨.low (.reg n) .W64, .imm ⟨.int64 i, none⟩⟩)⟩) sz)
    {a : BitVec 64} (ha : BitVec.ofInt 64 ((st.st.1.regs.getXReg n).toBitVec.toInt + i.toInt) = a)
    (hdm : Mem.loadInt st.st.1.dmem a 8 = none) (hal : EvTree.naturallyAligned 8 a = true) :
    (aisaLSE2 c).exec st = some (EvTree.aliasG c st.decls (.access st.decls a 8 fun l => .load .plain false l fun v =>
      .done (after st sz { st.st.1 with regs := st.st.1.regs.setRegOrZr dst (v.setWidth 64) }))) :=
  ISA.aliasedG_exec_of (exec_ldr hc ha hdm hal)

/-- `ldr`, strict sized declarations: `exec_ldr`'s shape at the normal address. -/
theorem aexec_ldr_strict {dst : RegOrZr .W64} {n : XReg} {i : Int64}
    (hc : CellAt st (.instr ⟨.W64, .LDR dst (.addr ⟨.low (.reg n) .W64, .imm ⟨.int64 i, none⟩⟩)⟩) sz)
    {a : BitVec 64} (ha : BitVec.ofInt 64 ((st.st.1.regs.getXReg n).toBitVec.toInt + i.toInt) = a)
    (hdm : Mem.loadInt st.st.1.dmem a 8 = none) (hal : EvTree.naturallyAligned 8 a = true) (hs : st.decls.StrictSized)
    (hg : EvTree.AliasGoodG c st.decls a 8) :
    (aisaLSE2 c).exec st = some (.access st.decls (c.norm a) 8 fun l => .load .plain false l fun v =>
      .done (after st sz { st.st.1 with regs := st.st.1.regs.setRegOrZr dst (v.setWidth 64) })) := by
  refine (aexec_ldr hc ha hdm hal).trans ?_
  rw [EvTree.aliasG_access_load hs hg]
  rfl

/-- `ldr` at a coloured address outside `noAlias` whose normal address agrees: the load of the
normal footprint. -/
theorem aexec_ldr_coloured {dst : RegOrZr .W64} {n : XReg} {i : Int64}
    (hc : CellAt st (.instr ⟨.W64, .LDR dst (.addr ⟨.low (.reg n) .W64, .imm ⟨.int64 i, none⟩⟩)⟩) sz)
    {a : BitVec 64} (ha : BitVec.ofInt 64 ((st.st.1.regs.getXReg n).toBitVec.toInt + i.toInt) = a)
    (hdm : Mem.loadInt st.st.1.dmem a 8 = none) (hal : EvTree.naturallyAligned 8 a = true) (hag : st.decls.AgreesAt a 8)
    (hcol : c.coloured a = true) (hn : c.hitsNoAlias (c.norm a) 8 = false)
    (hagN : st.decls.AgreesAt (c.norm a) 8) :
    (aisaLSE2 c).exec st = some (.load .plain false ⟨c.norm a, 8⟩ fun v =>
      .done (after st sz { st.st.1 with regs := st.st.1.regs.setRegOrZr dst (v.setWidth 64) })) := by
  refine (ISA.aliasedG_exec_of (exec_ldr_agrees hc ha hdm hal hag)).trans ?_
  simp only [EvTree.aliasG, EvTree.aliasAtG_of_coloured (l := ⟨a, 8⟩) hcol hn]
  rw [access_agrees hagN]
  rfl

/-! ### 16-byte accesses -/

/-- **16-aligned `ldp` performed as one 16-byte access** (`pairIsOneLoc` on the raw address,
e.g. by `pairUndeclOne`), strict sized declarations: ONE 16-byte load at the normal address. -/
theorem aexec_ldp_lse2_strict {dst1 dst2 : RegOrZr .W64} {n : XReg} {i : Int64}
    (hc : CellAt st (.instr ⟨.W64, .LDP dst1 dst2 ⟨.low (.reg n) .W64, .imm ⟨.int64 i, none⟩⟩⟩) sz)
    {a : BitVec 64} (ha : BitVec.ofInt 64 ((st.st.1.regs.getXReg n).toBitVec.toInt + i.toInt) = a)
    (h16 : a % 16#64 = 0#64) (hone : pairIsOneLoc st.decls a .W64 = true)
    (hdm1 : Mem.loadInt st.st.1.dmem a 8 = none) (hdm2 : Mem.loadInt st.st.1.dmem (a + 8#64) 8 = none)
    (hs : st.decls.StrictSized) (hg : EvTree.AliasGoodG c st.decls a 16) :
    (aisaLSE2 c).exec st = some (.access st.decls (c.norm a) 16 fun l => .load .plain false l fun v =>
      .done (after st sz
        { st.st.1 with regs := (st.st.1.regs.setRegOrZr dst1 (v.setWidth 64)).setRegOrZr dst2
                                 ((v >>> 64).setWidth 64) })) := by
  refine (ISA.aliasedG_exec_of (exec_ldp_lse2 hc ha h16 hone hdm1 hdm2)).trans ?_
  rw [EvTree.aliasG_access_load hs hg]
  rfl

/-- **16-aligned `stp` performed as one 16-byte access**, strict sized declarations: ONE
16-byte store at the normal address. -/
theorem aexec_stp_lse2_strict {src1 src2 : RegOrZr .W64} {n : XReg} {i : Int64}
    (hc : CellAt st (.instr ⟨.W64, .STP src1 src2 ⟨.low (.reg n) .W64, .imm ⟨.int64 i, none⟩⟩⟩) sz)
    {a : BitVec 64} (ha : BitVec.ofInt 64 ((st.st.1.regs.getXReg n).toBitVec.toInt + i.toInt) = a)
    (h16 : a % 16#64 = 0#64) (hone : pairIsOneLoc st.decls a .W64 = true)
    (hdm1 : Mem.loadInt st.st.1.dmem a 8 = none) (hdm2 : Mem.loadInt st.st.1.dmem (a + 8#64) 8 = none)
    (hs : st.decls.StrictSized) (hg : EvTree.AliasGoodG c st.decls a 16) :
    (aisaLSE2 c).exec st = some (.access st.decls (c.norm a) 16 fun l => .store .plain false l
      (((st.st.1.regs.getRegOrZr src2).setWidth 128 <<< 64) ||| (st.st.1.regs.getRegOrZr src1).setWidth 128)
      fun _ => .done (after st sz st.st.1)) := by
  refine (ISA.aliasedG_exec_of (exec_stp_lse2 hc ha h16 hone hdm1 hdm2)).trans ?_
  rw [EvTree.aliasG_access_store hs hg]
  rfl

/-- **`CASP` of `X` registers performed as one 16-byte RMW** (`caspIsOneLoc` on the raw address,
e.g. by `pairUndeclOne`), strict sized declarations: ONE 16-byte RMW at the normal address. -/
theorem aexec_casp16_strict {rs1 rs2 rt1 rt2 : RegOrZr .W64} {n : XReg} {k : RmwKind}
    (hc : CellAt st (.instr ⟨.W64, .CASP k rs1 rs2 rt1 rt2 (.low (.reg n) .W64)⟩) sz)
    (hdm1 : Mem.loadInt st.st.1.dmem (st.st.1.regs.getXReg n).toBitVec 8 = none)
    (hdm2 : Mem.loadInt st.st.1.dmem ((st.st.1.regs.getXReg n).toBitVec + 8#64) 8 = none)
    (h16 : (st.st.1.regs.getXReg n).toBitVec % 16#64 = 0#64)
    (hone : caspIsOneLoc st.decls (st.st.1.regs.getXReg n).toBitVec = true)
    (hs : st.decls.StrictSized) (hg : EvTree.AliasGoodG c st.decls (st.st.1.regs.getXReg n).toBitVec 16) :
    (aisaLSE2 c).exec st = some (.access st.decls (c.norm (st.st.1.regs.getXReg n).toBitVec) 16 fun l =>
      .rmw k false l (fun old =>
          if old.setWidth 64 == st.st.1.regs.getRegOrZr rs1 && (old >>> 64).setWidth 64 == st.st.1.regs.getRegOrZr rs2
          then some ((st.st.1.regs.getRegOrZr rt2).setWidth 128 <<< 64 ||| (st.st.1.regs.getRegOrZr rt1).setWidth 128)
          else none)
        fun old => .done (after st sz { st.st.1 with
          regs := (st.st.1.regs.setRegOrZr rs1 (old.setWidth 64)).setRegOrZr rs2 ((old >>> 64).setWidth 64) })) := by
  refine (ISA.aliasedG_exec_of (exec_casp16 hc hdm1 hdm2 h16 hone)).trans ?_
  rw [EvTree.aliasG_access_rmw hs hg]
  rfl

end Kraken.Promising.Lower.A64
