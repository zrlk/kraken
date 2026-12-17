/-
**Address aliases on x86-64** (`Kraken/Promising/Alias.lean`): colours in bits 44-46 of
lower-half addresses (`lowerBit` 47), a periodic top-level page table.

- `X64.AliasInv` (W2 on a thread state) and `X64.loadInt_none_of_coloured`: under W2 a
  coloured address never takes the private (`_mapped`) branch of an exact-tree lemma.
- `X64.alias_toEv`: under strict sized declarations, for every effect tree, `alias ∘ toEv ds`
  is "normalise before resolve" (`toEv {}` re-resolved at normalised addresses), given
  `AllGood`; `X64.alias_toEv_empty`: no declarations, no hypothesis.
- `X64.toEv_noDeadChoice` and the instance `Lower.X64.aisa_execTotal`: every tree of the aliased
  ISA is total.
- Lifting `Lower/EventsX64.lean` (`Lower.X64.aisa c`, declarations from the thread state):
  `aexec_load`/`aexec_store` (one rewrite of `exec_load`/`exec_store`), `_strict` (the old shape
  at the normal address), `aexec_load_agrees` (uncoloured: the old tree), `aexec_load_coloured`,
  `aexec_load_noAlias` (a fault). **16-byte forms**: `aexec_cmpxchg16b`, `aexec_movdqa_load`,
  `aexec_movdqa_store` (one rewrite each), their `_strict` forms, and `aexec_cmpxchg16b_at`,
  `aexec_movdqa_load_at`, `aexec_movdqa_store_at`: at a coloured 16-aligned address whose normal
  address agrees (e.g. a declared 16-byte location), ONE 16-byte event at the normal location.
-/
import Kraken.Promising.AliasStrict
import Kraken.Promising.AliasMachine
import Kraken.Promising.Lower.EventsX64
import Kraken.Promising.SLR.EnvG.X64VecDeclsFault

namespace Kraken.Promising

/-- (W2) on an x64 thread state. -/
def X64.AliasInv (c : AliasCfg) (s : X64.State) : Prop := c.PrivUpper s.st.1.dmem

/-- Under W2 a coloured address is not private. -/
theorem X64.loadInt_none_of_coloured {c : AliasCfg} {s : X64.State} (h : X64.AliasInv c s) {a : BitVec 64}
    (hc : c.coloured a = true) {n : Nat} (hn : 0 < n) : Mem.loadInt s.st.1.dmem a n = none := by
  simp [Mem.loadInt, AliasCfg.loadBytes_none_of_coloured h hc hn]

/-- **x64, every effect tree**: under strict sized declarations `alias ∘ toEv ds` is "normalise
before resolve". -/
theorem X64.alias_toEv {c : AliasCfg} {ds : Decls} (hs : ds.StrictSized) (eff : Effects)
    (h : EvTree.AllGood c ds (X64.toEv {} eff)) :
    EvTree.alias c ds (X64.toEv ds eff) = EvTree.reresolveN c ds (X64.toEv {} eff) := by
  rw [← X64.toEv_underDecls]
  exact EvTree.alias_reresolve hs _ h

/-- x64, no declarations: no hypothesis. -/
theorem X64.alias_toEv_empty (c : AliasCfg) (eff : Effects) :
    EvTree.alias c {} (X64.toEv {} eff) = EvTree.reresolveN c {} (X64.toEv {} eff) :=
  X64.alias_toEv EvTree.strictSized_empty eff (EvTree.allGood_empty c _)

namespace X64

theorem loadPieces_noDeadChoice {σ : Type} {ds : Decls} {dmem : DataMem} :
    ∀ (n : Nat) {addr : BitVec 64} {k : List UInt8 → EvTree σ}, (∀ bs, (k bs).NoDeadChoice) →
      (loadPieces ds dmem addr n k).NoDeadChoice
  | 0, _, _, hk => hk []
  | n + 1, addr, k, hk => by
    simp only [loadPieces]
    split
    · exact loadPieces_noDeadChoice n fun _ => hk _
    · split
      · trivial
      · exact EvTree.NoDeadChoice.access fun _ _ => loadPieces_noDeadChoice n fun _ => hk _

theorem storePieces_noDeadChoice {σ : Type} {ds : Decls} :
    ∀ (n : Nat) {addr : BitVec 64} {bs : List UInt8} {dmem : DataMem} {k : DataMem → EvTree σ},
      (∀ dmem, (k dmem).NoDeadChoice) → (storePieces ds addr n bs dmem k).NoDeadChoice
  | 0, _, _, _, _, hk => hk _
  | n + 1, addr, bs, dmem, k, hk => by
    simp only [storePieces]
    split
    · exact storePieces_noDeadChoice n hk
    · split
      · trivial
      · exact EvTree.NoDeadChoice.access fun _ _ => storePieces_noDeadChoice n hk

/-- **The x64 adapter builds no dead choice.** -/
theorem toEv_noDeadChoice (ds : Decls) (e : Effects) : (toEv ds e).NoDeadChoice := by
  induction e with
  | done => trivial
  | unimplemented => trivial
  | syscall => trivial
  | gp_unaligned => trivial
  | nonmem_load _ _ _ _ ih => exact EvTree.NoDeadChoice.accessChecked fun _ _ => ih _ _
  | nonmem_store _ _ _ _ ih => exact EvTree.NoDeadChoice.accessChecked fun _ _ => ih _
  | undefined ret ih =>
    rename_i α inst
    cases inst with
    | bool => exact ⟨by decide, fun _ => ih _⟩
    | bitvec => trivial
    | avx_bitvec => trivial
    | statusFlags => trivial
  | require_read_access _ _ _ ih => exact ih _
  | require_write_access _ _ _ ih => exact ih _
  | require_exec_access _ _ ih => exact ih _
  | sync_load _ _ _ _ _ _ ih => exact EvTree.NoDeadChoice.accessChecked fun _ _ => ih _ _
  | sync_store _ _ _ _ _ _ ih => exact EvTree.NoDeadChoice.accessChecked fun _ _ => ih _ _
  | rmw _ _ _ _ _ _ ih => exact EvTree.NoDeadChoice.accessChecked fun _ _ => ih _ _
  | fence _ _ ih => exact fun _ => ih _
  | require_read_access_avx _ _ _ _ ih => exact ih _
  | require_write_access_avx _ _ _ _ ih => exact ih _
  | nonmem_load_avx _ _ _ _ _ ih =>
    simp only [toEv]
    split
    · exact EvTree.NoDeadChoice.access fun _ _ => ih _ _
    · exact loadPieces_noDeadChoice _ fun _ => ih _ _
  | nonmem_store_avx _ _ _ _ _ ih =>
    simp only [toEv]
    split
    · exact EvTree.NoDeadChoice.access fun _ _ => ih _
    · exact storePieces_noDeadChoice _ fun _ => ih _
  | rmw16 _ _ _ _ _ ih => exact EvTree.NoDeadChoice.access fun _ _ => ih _ _

end X64

end Kraken.Promising

namespace Kraken.Promising.Lower.X64

open Kraken Kraken.Promising Kraken.Promising.X64

/-- The aliased x64 ISA (declarations from the thread state). -/
abbrev aisa (c : AliasCfg) : ISA := isa.aliasedG c fun s : State => s.decls

/-- **Every tree of the aliased x64 ISA is total.** -/
instance aisa_execTotal (c : AliasCfg) : (aisa c).ExecTotal :=
  ISA.aliasedG_execTotal_of fun s t h => by
    refine ⟨ISA.NoDev.noDev s t h, ?_⟩
    simp only [isa, exec] at h
    split at h
    · cases h
    · cases h; exact EvTree.NoDeadChoice.map _ (toEv_noDeadChoice _ _)

variable {st : State} {sz : Nat} {c : AliasCfg}

/-! ### 8-byte loads and stores -/

/-- **`exec_load`, aliased: one rewrite.** -/
theorem aexec_load {r : Reg .W64} {m : AddrExpr} (hc : CellAt st (op64 (.mov (.reg r) (.mem m))) sz)
    {a : BitVec 64} (ha : eaddr st sz m = a) (hdm : Mem.loadInt st.st.1.dmem a 8 = none) (hal : EvTree.naturallyAligned 8 a = true) :
    (aisa c).exec st = some (EvTree.aliasG c st.decls (.access st.decls a 8 fun l => .load .plain false l fun v =>
      .done (after st sz { st.st.1 with regs := st.st.1.regs.set r (v.setWidth 64) }))) :=
  ISA.aliasedG_exec_of (exec_load hc ha hdm hal)

/-- `mov r64, [m]`, strict sized declarations: `exec_load`'s shape at the normal address. -/
theorem aexec_load_strict {r : Reg .W64} {m : AddrExpr} (hc : CellAt st (op64 (.mov (.reg r) (.mem m))) sz)
    {a : BitVec 64} (ha : eaddr st sz m = a) (hdm : Mem.loadInt st.st.1.dmem a 8 = none) (hal : EvTree.naturallyAligned 8 a = true)
    (hs : st.decls.StrictSized) (hg : EvTree.AliasGoodG c st.decls a 8) :
    (aisa c).exec st = some (.access st.decls (c.norm a) 8 fun l => .load .plain false l fun v =>
      .done (after st sz { st.st.1 with regs := st.st.1.regs.set r (v.setWidth 64) })) := by
  rw [aexec_load hc ha hdm hal, EvTree.aliasG_access_load hs hg]
  rfl

/-- **`exec_store`, aliased: one rewrite.** -/
theorem aexec_store {r : Reg .W64} {m : AddrExpr} (hc : CellAt st (op64 (.mov (.mem m) (.reg r))) sz)
    {a : BitVec 64} (ha : eaddr st sz m = a) (hdm : Mem.loadInt st.st.1.dmem a 8 = none) (hal : EvTree.naturallyAligned 8 a = true) :
    (aisa c).exec st = some (EvTree.aliasG c st.decls (.access st.decls a 8 fun l => .store .plain false l
      ((st.st.1.regs.get r).setWidth 128) fun _ => .done (after st sz st.st.1))) :=
  ISA.aliasedG_exec_of (exec_store hc ha hdm hal)

/-- `mov [m], r64`, strict sized declarations: `exec_store`'s shape at the normal address. -/
theorem aexec_store_strict {r : Reg .W64} {m : AddrExpr} (hc : CellAt st (op64 (.mov (.mem m) (.reg r))) sz)
    {a : BitVec 64} (ha : eaddr st sz m = a) (hdm : Mem.loadInt st.st.1.dmem a 8 = none) (hal : EvTree.naturallyAligned 8 a = true)
    (hs : st.decls.StrictSized) (hg : EvTree.AliasGoodG c st.decls a 8) :
    (aisa c).exec st = some (.access st.decls (c.norm a) 8 fun l => .store .plain false l
      ((st.st.1.regs.get r).setWidth 128) fun _ => .done (after st sz st.st.1)) := by
  rw [aexec_store hc ha hdm hal, EvTree.aliasG_access_store hs hg]
  rfl

/-- `mov r64, [m]` at an uncoloured agreeing address: `exec_load_agrees`'s tree, unchanged. -/
theorem aexec_load_agrees {r : Reg .W64} {m : AddrExpr} (hc : CellAt st (op64 (.mov (.reg r) (.mem m))) sz)
    {a : BitVec 64} (ha : eaddr st sz m = a) (hdm : Mem.loadInt st.st.1.dmem a 8 = none) (hal : EvTree.naturallyAligned 8 a = true)
    (hag : st.decls.AgreesAt a 8) (hnc : c.coloured a = false) :
    (aisa c).exec st = some (.load .plain false ⟨a, 8⟩ fun v =>
      .done (after st sz { st.st.1 with regs := st.st.1.regs.set r (v.setWidth 64) })) := by
  refine (ISA.aliasedG_exec_of (exec_load_agrees hc ha hdm hal hag)).trans ?_
  rw [EvTree.aliasG_load_of_not_coloured (l := ⟨a, 8⟩) hnc]
  rfl

/-- `mov r64, [m]` at a coloured address outside `noAlias` whose normal address agrees: the
load of the normal footprint. -/
theorem aexec_load_coloured {r : Reg .W64} {m : AddrExpr} (hc : CellAt st (op64 (.mov (.reg r) (.mem m))) sz)
    {a : BitVec 64} (ha : eaddr st sz m = a) (hdm : Mem.loadInt st.st.1.dmem a 8 = none) (hal : EvTree.naturallyAligned 8 a = true)
    (hag : st.decls.AgreesAt a 8) (hcol : c.coloured a = true) (hn : c.hitsNoAlias (c.norm a) 8 = false)
    (hagN : st.decls.AgreesAt (c.norm a) 8) :
    (aisa c).exec st = some (.load .plain false ⟨c.norm a, 8⟩ fun v =>
      .done (after st sz { st.st.1 with regs := st.st.1.regs.set r (v.setWidth 64) })) := by
  refine (ISA.aliasedG_exec_of (exec_load_agrees hc ha hdm hal hag)).trans ?_
  simp only [EvTree.aliasG, EvTree.aliasAtG_of_coloured (l := ⟨a, 8⟩) hcol hn]
  rw [access_agrees hagN]
  rfl

/-- `mov r64, [m]` at a coloured address that normalises into `noAlias`: a fault. -/
theorem aexec_load_noAlias {r : Reg .W64} {m : AddrExpr} (hc : CellAt st (op64 (.mov (.reg r) (.mem m))) sz)
    {a : BitVec 64} (ha : eaddr st sz m = a) (hdm : Mem.loadInt st.st.1.dmem a 8 = none) (hal : EvTree.naturallyAligned 8 a = true)
    (hag : st.decls.AgreesAt a 8) (hcol : c.coloured a = true) (hn : c.hitsNoAlias (c.norm a) 8 = true) :
    (aisa c).exec st = some (.fault EvTree.aliasFaultMsg) := by
  refine (ISA.aliasedG_exec_of (exec_load_agrees hc ha hdm hal hag)).trans ?_
  simp only [EvTree.aliasG, EvTree.aliasAtG_fault (l := ⟨a, 8⟩) hcol hn]
  rfl

/-! ### 16-byte forms -/

/-- **`exec_cmpxchg16b`, aliased: one rewrite.** -/
theorem aexec_cmpxchg16b {m : AddrExpr} (hc : CellAt st (.instr (.avx .W64 .W128 (.cmpxchg16b true m))) sz)
    {a : BitVec 64} (ha : eaddr st sz m = a) (h16 : isAligned 16 a = true)
    (hdm : Mem.loadInt st.st.1.dmem a 16 = none) :
    (aisa c).exec st = some (EvTree.aliasG c st.decls (.access st.decls a 16 fun l =>
      .rmw .acqRel false l (cmpx16Op (acc16 st.st.1) (new16 st.st.1)) fun v =>
      .done (after st sz (cmpx16Post st.st.1 v)))) :=
  ISA.aliasedG_exec_of (exec_cmpxchg16b hc ha h16 hdm)

/-- `lock cmpxchg16b [m]`, strict sized declarations: one 16-byte RMW access at the normal
address. -/
theorem aexec_cmpxchg16b_strict {m : AddrExpr} (hc : CellAt st (.instr (.avx .W64 .W128 (.cmpxchg16b true m))) sz)
    {a : BitVec 64} (ha : eaddr st sz m = a) (h16 : isAligned 16 a = true)
    (hdm : Mem.loadInt st.st.1.dmem a 16 = none) (hs : st.decls.StrictSized)
    (hg : EvTree.AliasGoodG c st.decls a 16) :
    (aisa c).exec st = some (.access st.decls (c.norm a) 16 fun l =>
      .rmw .acqRel false l (cmpx16Op (acc16 st.st.1) (new16 st.st.1)) fun v =>
      .done (after st sz (cmpx16Post st.st.1 v))) := by
  rw [aexec_cmpxchg16b hc ha h16 hdm, EvTree.aliasG_access_rmw hs hg]
  rfl

/-- **`lock cmpxchg16b [m]` at a coloured address** whose normal address agrees (e.g. a
declared 16-byte location): ONE locked 16-byte RMW at the normal location. -/
theorem aexec_cmpxchg16b_at {m : AddrExpr} (hc : CellAt st (.instr (.avx .W64 .W128 (.cmpxchg16b true m))) sz)
    {a : BitVec 64} (ha : eaddr st sz m = a) (h16 : isAligned 16 a = true)
    (hdm : Mem.loadInt st.st.1.dmem a 16 = none) (hs : st.decls.StrictSized)
    (hg : EvTree.AliasGoodG c st.decls a 16) (hagN : st.decls.AgreesAt (c.norm a) 16) :
    (aisa c).exec st = some (.rmw .acqRel false ⟨c.norm a, 16⟩ (cmpx16Op (acc16 st.st.1) (new16 st.st.1)) fun v =>
      .done (after st sz (cmpx16Post st.st.1 v))) := by
  rw [aexec_cmpxchg16b_strict hc ha h16 hdm hs hg, access_agrees hagN]

/-- **`exec_movdqa_load`, aliased: one rewrite.** -/
theorem aexec_movdqa_load {x : AvxReg .W128} {m : AddrExpr}
    (hc : CellAt st (.instr (.avx .W64 .W128 (.movdqa (.avx x) (.mem m)))) sz)
    {a : BitVec 64} (ha : eaddr st sz m = a) (h16 : isAligned 16 a = true)
    (hdm : Mem.loadInt st.st.1.dmem a 16 = none) :
    (aisa c).exec st = some (EvTree.aliasG c st.decls (.access st.decls a 16 fun l => .load .plain false l fun v =>
      .done (after st sz { st.st.1 with zmms := st.st.1.zmms.setLegacy x v }))) :=
  ISA.aliasedG_exec_of (exec_movdqa_load hc ha h16 hdm)

theorem aexec_movdqa_load_strict {x : AvxReg .W128} {m : AddrExpr}
    (hc : CellAt st (.instr (.avx .W64 .W128 (.movdqa (.avx x) (.mem m)))) sz)
    {a : BitVec 64} (ha : eaddr st sz m = a) (h16 : isAligned 16 a = true)
    (hdm : Mem.loadInt st.st.1.dmem a 16 = none) (hs : st.decls.StrictSized)
    (hg : EvTree.AliasGoodG c st.decls a 16) :
    (aisa c).exec st = some (.access st.decls (c.norm a) 16 fun l => .load .plain false l fun v =>
      .done (after st sz { st.st.1 with zmms := st.st.1.zmms.setLegacy x v })) := by
  rw [aexec_movdqa_load hc ha h16 hdm, EvTree.aliasG_access_load hs hg]
  rfl

/-- **Aligned `movdqa xmm, [m]` at a coloured address** whose normal address agrees: ONE
16-byte load at the normal location. -/
theorem aexec_movdqa_load_at {x : AvxReg .W128} {m : AddrExpr}
    (hc : CellAt st (.instr (.avx .W64 .W128 (.movdqa (.avx x) (.mem m)))) sz)
    {a : BitVec 64} (ha : eaddr st sz m = a) (h16 : isAligned 16 a = true)
    (hdm : Mem.loadInt st.st.1.dmem a 16 = none) (hs : st.decls.StrictSized)
    (hg : EvTree.AliasGoodG c st.decls a 16) (hagN : st.decls.AgreesAt (c.norm a) 16) :
    (aisa c).exec st = some (.load .plain false ⟨c.norm a, 16⟩ fun v =>
      .done (after st sz { st.st.1 with zmms := st.st.1.zmms.setLegacy x v })) := by
  rw [aexec_movdqa_load_strict hc ha h16 hdm hs hg, access_agrees hagN]

/-- **`exec_movdqa_store`, aliased: one rewrite.** -/
theorem aexec_movdqa_store {x : AvxReg .W128} {m : AddrExpr}
    (hc : CellAt st (.instr (.avx .W64 .W128 (.movdqa (.mem m) (.avx x)))) sz)
    {a : BitVec 64} (ha : eaddr st sz m = a) (h16 : isAligned 16 a = true)
    (hdm : Mem.loadInt st.st.1.dmem a 16 = none) :
    (aisa c).exec st = some (EvTree.aliasG c st.decls (.access st.decls a 16 fun l =>
      .store .plain false l (st.st.1.zmms.get x) fun _ => .done (after st sz st.st.1))) :=
  ISA.aliasedG_exec_of (exec_movdqa_store hc ha h16 hdm)

theorem aexec_movdqa_store_strict {x : AvxReg .W128} {m : AddrExpr}
    (hc : CellAt st (.instr (.avx .W64 .W128 (.movdqa (.mem m) (.avx x)))) sz)
    {a : BitVec 64} (ha : eaddr st sz m = a) (h16 : isAligned 16 a = true)
    (hdm : Mem.loadInt st.st.1.dmem a 16 = none) (hs : st.decls.StrictSized)
    (hg : EvTree.AliasGoodG c st.decls a 16) :
    (aisa c).exec st = some (.access st.decls (c.norm a) 16 fun l =>
      .store .plain false l (st.st.1.zmms.get x) fun _ => .done (after st sz st.st.1)) := by
  rw [aexec_movdqa_store hc ha h16 hdm, EvTree.aliasG_access_store hs hg]
  rfl

/-- **Aligned `movdqa [m], xmm` at a coloured address** whose normal address agrees: ONE
16-byte store at the normal location. -/
theorem aexec_movdqa_store_at {x : AvxReg .W128} {m : AddrExpr}
    (hc : CellAt st (.instr (.avx .W64 .W128 (.movdqa (.mem m) (.avx x)))) sz)
    {a : BitVec 64} (ha : eaddr st sz m = a) (h16 : isAligned 16 a = true)
    (hdm : Mem.loadInt st.st.1.dmem a 16 = none) (hs : st.decls.StrictSized)
    (hg : EvTree.AliasGoodG c st.decls a 16) (hagN : st.decls.AgreesAt (c.norm a) 16) :
    (aisa c).exec st = some (.store .plain false ⟨c.norm a, 16⟩ (st.st.1.zmms.get x) fun _ =>
      .done (after st sz st.st.1)) := by
  rw [aexec_movdqa_store_strict hc ha h16 hdm hs hg, access_agrees hagN]

end Kraken.Promising.Lower.X64
