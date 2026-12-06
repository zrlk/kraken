/-
**Address aliases (`Kraken/Promising/Alias.lean`) and the machine.**

- Preservation: `EvTree.RmwLive.aliasG`, `EvTree.DevPlaced.aliasG` (given that no normal
  address lies in the device predicate: `NormOut`), `EvTree.Total.aliasAtG`, and
  `EvTree.total_of_noDeadChoice` (a tree with no device access and no dead choice is total),
  which `ISA.aliasedG_execTotal_of` turns into an `ISA.ExecTotal` instance.
- **Events at normal addresses, at every reachable configuration**
  (`untagged_uncoloured_reachableK`): if the ISA places its CPU accesses outside and its device
  accesses inside `inW` (`ISA.DevPlacedBy`), no normal address is in `inW`, and the start memory
  is separated, then in every configuration reachable by the aliased ISA every CPU-written
  (untagged) message is at an uncoloured address. Through the existing `devSep_reachableK`
  with the predicate `inW ∨ coloured` (`ISA.aliasedG_devPlacedBy`).
-/
import Kraken.Promising.Alias
import Kraken.Promising.DevPlace
import Kraken.Promising.LiveOkSteps
import Kraken.Promising.SLR.EnvG.Live

namespace Kraken.Promising

namespace EvTree

/-! ### `RmwLive` -/

theorem RmwLive.access {σ : Type} {ds : Decls} {a : BitVec 64} {n : Nat} {k : Loc → EvTree σ}
    (h : ∀ l, (k l).RmwLive) : (EvTree.access ds a n k).RmwLive := by
  unfold EvTree.access; split
  · exact h _
  · trivial

theorem RmwLive.aliasAtG {σ : Type} {cf : AliasCfg} {ds : Decls} {l : Loc} {k : Loc → EvTree σ}
    (h : ∀ l', (k l').RmwLive) : (aliasAtG cf ds l k).RmwLive := by
  unfold EvTree.aliasAtG
  split
  · split
    · trivial
    · exact RmwLive.access h
  · exact h l

/-- `aliasG` keeps every RMW's `noRet`. -/
theorem RmwLive.aliasG {σ : Type} {cf : AliasCfg} {ds : Decls} :
    ∀ {t : EvTree σ}, t.RmwLive → (aliasG cf ds t).RmwLive
  | .done _, _ => trivial
  | .fault _, _ => trivial
  | .choose _ _, h => fun i => RmwLive.aliasG (h i)
  | .load _ _ _ _, h => RmwLive.aliasAtG fun _ v => RmwLive.aliasG (h v)
  | .store _ _ _ _ _, h => RmwLive.aliasAtG fun _ b => RmwLive.aliasG (h b)
  | .rmw _ _ _ _ _, h => RmwLive.aliasAtG fun _ => ⟨h.1, fun v => RmwLive.aliasG (h.2 v)⟩
  | .fence _ _, h => fun u => RmwLive.aliasG (h u)
  | .devRead _ _ _ _ _, h => fun v => RmwLive.aliasG (h v)
  | .devWrite _ _ _ _ _, h => fun u => RmwLive.aliasG (h u)

/-! ### `DevPlaced` -/

/-- No location at the normal address of a coloured address is in `inW` (true of the device
windows under the upper-half placement, for footprints that do not reach the upper half). -/
def NormOut (cf : AliasCfg) (inW : Loc → Prop) : Prop :=
  ∀ l : Loc, cf.coloured l.addr = true → ∀ l' : Loc, l'.addr = cf.norm l.addr → ¬ inW l'

theorem DevPlaced.aliasAtG {σ : Type} {cf : AliasCfg} {ds : Decls} {inW : Loc → Prop} {l : Loc}
    {k : Loc → EvTree σ} (hN : NormOut cf inW) (hl : ¬ inW l) (h : ∀ l', ¬ inW l' → (k l').DevPlaced inW) :
    (aliasAtG cf ds l k).DevPlaced inW := by
  unfold EvTree.aliasAtG
  split
  · next hc =>
    split
    · trivial
    · unfold EvTree.access
      split
      · next l' hr => exact h l' (hN l hc l' (Decls.addr_of_resolve_ok hr))
      · trivial
  · exact h l hl

/-- **`aliasG` keeps `DevPlaced`** when no normal address is in `inW`. -/
theorem DevPlaced.aliasG {σ : Type} {cf : AliasCfg} {ds : Decls} {inW : Loc → Prop} (hN : NormOut cf inW) :
    ∀ {t : EvTree σ}, t.DevPlaced inW → (aliasG cf ds t).DevPlaced inW
  | .done _, _ => trivial
  | .fault _, _ => trivial
  | .choose _ _, h => fun i => DevPlaced.aliasG hN (h i)
  | .load _ _ _ _, h => DevPlaced.aliasAtG hN h.1 fun _ hl => ⟨hl, fun v => DevPlaced.aliasG hN (h.2 v)⟩
  | .store _ _ _ _ _, h => DevPlaced.aliasAtG hN h.1 fun _ hl => ⟨hl, fun b => DevPlaced.aliasG hN (h.2 b)⟩
  | .rmw _ _ _ _ _, h => DevPlaced.aliasAtG hN h.1 fun _ hl => ⟨hl, fun v => DevPlaced.aliasG hN (h.2 v)⟩
  | .fence _ _, h => fun u => DevPlaced.aliasG hN (h u)
  | .devRead _ _ _ _ _, h => ⟨h.1, fun v => DevPlaced.aliasG hN (h.2 v)⟩
  | .devWrite _ _ _ _ _, h => ⟨h.1, fun u => DevPlaced.aliasG hN (h.2 u)⟩

/-- A placed tree at uncoloured addresses is placed by `inW ∨ coloured`. -/
theorem DevPlaced.or_coloured {σ : Type} {cf : AliasCfg} {inW : Loc → Prop} :
    ∀ {t : EvTree σ}, t.DevPlaced inW → t.Normal cf → t.DevPlaced (fun l => inW l ∨ cf.coloured l.addr = true)
  | .done _, _, _ => trivial
  | .fault _, _, _ => trivial
  | .choose _ _, h, hn => fun i => DevPlaced.or_coloured (h i) (hn i)
  | .load _ _ _ _, h, hn => ⟨fun h' => h'.elim h.1 (by simp [hn.1]), fun v => DevPlaced.or_coloured (h.2 v) (hn.2 v)⟩
  | .store _ _ _ _ _, h, hn => ⟨fun h' => h'.elim h.1 (by simp [hn.1]), fun b => DevPlaced.or_coloured (h.2 b) (hn.2 b)⟩
  | .rmw _ _ _ _ _, h, hn => ⟨fun h' => h'.elim h.1 (by simp [hn.1]), fun v => DevPlaced.or_coloured (h.2 v) (hn.2 v)⟩
  | .fence _ _, h, hn => fun u => DevPlaced.or_coloured (h u) (hn u)
  | .devRead _ _ _ _ _, h, hn => ⟨Or.inl h.1, fun v => DevPlaced.or_coloured (h.2 v) (hn v)⟩
  | .devWrite _ _ _ _ _, h, hn => ⟨Or.inl h.1, fun u => DevPlaced.or_coloured (h.2 u) (hn u)⟩

/-- A tree with no device access is placed by the empty predicate. -/
theorem DevPlaced.of_noDev {σ : Type} : ∀ {t : EvTree σ}, t.NoDev → t.DevPlaced (fun _ => False)
  | .done _, _ => trivial
  | .fault _, _ => trivial
  | .choose _ _, h => fun i => DevPlaced.of_noDev (h i)
  | .load _ _ _ _, h => ⟨id, fun v => DevPlaced.of_noDev (h v)⟩
  | .store _ _ _ _ _, h => ⟨id, fun b => DevPlaced.of_noDev (h b)⟩
  | .rmw _ _ _ _ _, h => ⟨id, fun v => DevPlaced.of_noDev (h v)⟩
  | .fence _ _, h => fun u => DevPlaced.of_noDev (h u)
  | .devRead .., h => h.elim
  | .devWrite .., h => h.elim

/-! ### `Total` -/

section Total

variable {A : Arch} {tid : Nat} {iv : InstrViews}

theorem Total.aliasAtG {σ : Type} {cf : AliasCfg} {ds : Decls} {l : Loc} {k : Loc → EvTree σ}
    (h : ∀ l', (k l').Total A tid iv) : (aliasAtG cf ds l k).Total A tid iv := by
  unfold EvTree.aliasAtG
  split
  · split
    · exact .fault _
    · exact .access h
  · exact h l

/-- **A tree with no device access and no dead choice is total.** -/
theorem total_of_noDeadChoice {σ : Type} : ∀ {t : EvTree σ}, t.NoDev → t.NoDeadChoice → t.Total A tid iv
  | .done _, _, _ => .done _
  | .fault _, _, _ => .fault _
  | .choose _ _, hd, hc => .choose hc.1 fun i => total_of_noDeadChoice (hd i) (hc.2 i)
  | .load _ _ _ _, hd, hc => .load fun v => total_of_noDeadChoice (hd v) (hc v)
  | .store _ _ _ _ _, hd, hc => .store fun b => total_of_noDeadChoice (hd b) (hc b)
  | .rmw _ _ _ _ _, hd, hc => .rmw fun v => total_of_noDeadChoice (hd v) (hc v)
  | .fence _ _, hd, hc => .fence (total_of_noDeadChoice (hd ()) (hc ()))
  | .devRead .., hd, _ => hd.elim
  | .devWrite .., hd, _ => hd.elim

end Total

end EvTree

/-! ## The aliased ISA -/

section ISA

variable {I : ISA} {cf : AliasCfg} {dsOf : I.State → Decls}

/-- Every aliased tree is total if every tree of `I` has no device access and no dead
choice. -/
theorem ISA.aliasedG_execTotal_of (h : ∀ s t, I.exec s = some t → t.NoDev ∧ t.NoDeadChoice) :
    (I.aliasedG cf dsOf).ExecTotal where
  total _ _ _ s t ht := by
    obtain ⟨t₀, h0, rfl⟩ := ISA.aliasedG_exec_inv ht
    obtain ⟨hd, hc⟩ := h s t₀ h0
    exact EvTree.total_of_noDeadChoice hd.aliasG hc.aliasG

/-- **The aliased ISA is placed by `inW ∨ coloured`.** -/
theorem ISA.aliasedG_devPlacedBy {inW : Loc → Prop} (hI : I.DevPlacedBy inW) (hN : EvTree.NormOut cf inW) :
    (I.aliasedG cf dsOf).DevPlacedBy (fun l => inW l ∨ cf.coloured l.addr = true) := by
  intro s t ht
  obtain ⟨t₀, h0, rfl⟩ := ISA.aliasedG_exec_inv ht
  exact (EvTree.DevPlaced.aliasG hN (hI s t₀ h0)).or_coloured (EvTree.normal_aliasG cf _ t₀)

/-- **Events at normal addresses, at every reachable configuration**: every CPU-written
(untagged) message of a configuration reachable by the aliased ISA is at an uncoloured
address. -/
theorem untagged_uncoloured_reachableK {inW : Loc → Prop} (hI : I.DevPlacedBy inW)
    (hN : EvTree.NormOut cf inW) {A : Arch} {c0 c : Config (I.aliasedG cf dsOf)}
    (h0 : DevSep (fun l => inW l ∨ cf.coloured l.addr = true) c0.mem) (h : Live.Bridge.ReachableK A c0 c) :
    ∀ w ∈ c.mem.msgs.toList, w.dev = none → cf.coloured w.loc.addr = false := by
  intro w hw hd
  have hs := devSep_reachableK (ISA.aliasedG_devPlacedBy hI hN) h0 h
  have := hs.untagged w hw hd
  simpa using fun hc => this (Or.inr hc)

/-- For an ISA with no device access: every message of a reachable configuration is at an
uncoloured address, if the start memory's messages and initialised locations are. -/
theorem msgs_uncoloured_reachableK [hD : I.NoDev] {A : Arch} {c0 c : Config (I.aliasedG cf dsOf)}
    (h0 : DevSep (fun l => False ∨ cf.coloured l.addr = true) c0.mem) (h : Live.Bridge.ReachableK A c0 c) :
    ∀ w ∈ c.mem.msgs.toList, w.dev = none → cf.coloured w.loc.addr = false :=
  untagged_uncoloured_reachableK (inW := fun _ => False)
    (fun s t ht => EvTree.DevPlaced.of_noDev (hD.noDev s t ht)) (fun _ _ _ _ h => h) h0 h

end ISA

end Kraken.Promising
