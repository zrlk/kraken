/-
Device placement for AArch64: every tree `toEvD dw ds` builds is `DevPlaced` by
the windows, so (with `DevWin.WF`) a plain load never returns a device arrival at
any reachable configuration of `isaD dw` (`isaD_devSep_reachableK`).

The lemmas on trees take `DevWin.NoLow dw` (no window in the first 64 bytes,
`DevWin.WF.noLow`); the theorem on reachable configurations takes `DevWin.WF`.
-/
import Kraken.Promising.DevPlace
import Kraken.Promising.AArch64

namespace Kraken.Promising.AArch64

open Kraken Kraken.Promising

variable {dw : List DevWin}

private theorem bytes_pos (w : MemWidth) : 1 ≤ w.bytes := by cases w <;> decide

private theorem bytes_le (w : MemWidth) : w.bytes ≤ 8 := by cases w <;> decide

/-- A half of a CAS pair (`caspTree`) is placed when the pair's footprint is
outside every window. -/
theorem caspTree_devPlaced {σ : Type} (hlow : DevWin.NoLow dw) {ds : Decls} {k : RmwKind} {addr : BitVec 64}
    {w : MemWidth} (ho : DevWin.Out dw addr (2 * w.bytes)) (cmp1 cmp2 new1 new2 : w.type)
    {ret : w.type → w.type → EvTree σ} (h : ∀ a b, (ret a b).DevPlaced (DevWin.inWin dw)) :
    (caspTree ds k addr cmp1 cmp2 new1 new2 ret).DevPlaced (DevWin.inWin dw) := by
  have hb := bytes_le w
  have h1 := bytes_pos w
  have hlo : DevWin.Out dw addr w.bytes := ho.le hlow (by omega) (by omega) h1
  have hhi : DevWin.Out dw (addr + w.bytesv) w.bytes := ho.at hlow (j := w.bytes) (by omega) (by omega) h1
  unfold caspTree
  split
  · trivial
  refine EvTree.choose_placed fun succ => EvTree.choose_placed fun rev => ?_
  dsimp only
  have hg : ∀ (b : Bool) (t : EvTree σ), t.DevPlaced (DevWin.inWin dw) →
      (if b then t else EvTree.choose 0 nofun).DevPlaced (DevWin.inWin dw) := fun b t ht => by
    cases b
    · exact EvTree.choose_placed fun i => i.elim0
    · exact ht
  split
  · exact EvTree.accessChecked_devPlaced hlo fun _ hl => EvTree.rmw_placed hl fun _ =>
      EvTree.accessChecked_devPlaced hhi fun _ hl' => EvTree.rmw_placed hl' fun _ => hg _ _ (h _ _)
  · exact EvTree.accessChecked_devPlaced hhi fun _ hl => EvTree.rmw_placed hl fun _ =>
      EvTree.accessChecked_devPlaced hlo fun _ hl' => EvTree.rmw_placed hl' fun _ => hg _ _ (h _ _)

private theorem devLoad_placed {σ : Type} {w : DevWin} (hw : w ∈ dw) {k : LoadKind} {addr : BitVec 64}
    {n : Nat} (hc : w.contains addr n = true) (hn : 1 ≤ n) {ret : Val → EvTree σ}
    (h : ∀ v, (ret v).DevPlaced (DevWin.inWin dw)) : (devLoad w k addr n ret).DevPlaced (DevWin.inWin dw) := by
  unfold devLoad; split
  · trivial
  · split
    · trivial
    · exact EvTree.devRead_placed hw hc hn h

private theorem devStore_placed {σ : Type} {w : DevWin} (hw : w ∈ dw) {k : StoreKind} {addr : BitVec 64}
    {n : Nat} (hc : w.contains addr n = true) (hn : 1 ≤ n) {v : Val} {ret : EvTree σ}
    (h : ret.DevPlaced (DevWin.inWin dw)) : (devStore w k addr n v ret).DevPlaced (DevWin.inWin dw) := by
  unfold devStore; split
  · trivial
  · split
    · trivial
    · exact EvTree.devWrite_placed hw hc hn fun _ => h

/-- **Every tree `toEvD dw ds` builds is placed by the windows.** -/
theorem toEvD_devPlaced (hlow : DevWin.NoLow dw) (ds : Decls) (e : Effects) :
    (toEvD dw ds e).DevPlaced (DevWin.inWin dw) := by
  induction e with
  | done => trivial
  | unimplemented => trivial
  | syscall => trivial
  | unaligned_sp => trivial
  | nonmem_load dmem addr w ret ih =>
    exact EvTree.devAccess_devPlaced
      (fun ho => EvTree.accessChecked_devPlaced ho fun _ hl => EvTree.load_placed hl fun _ => ih _ _)
      (fun dv hw hc => devLoad_placed hw hc (bytes_pos w) fun _ => ih _ _)
  | nonmem_store dmem addr v ret ih =>
    exact EvTree.devAccess_devPlaced
      (fun ho => EvTree.accessChecked_devPlaced ho fun _ hl => EvTree.store_placed hl fun _ => ih _)
      (fun dv hw hc => devStore_placed hw hc (bytes_pos _) (ih _))
  | sync_load k xcl dmem addr w ret ih =>
    refine EvTree.devAccess_devPlaced
      (fun ho => EvTree.accessChecked_devPlaced ho fun _ hl => EvTree.load_placed hl fun _ => ih _ _)
      (fun dv hw hc => ?_)
    split
    · trivial
    · exact devLoad_placed hw hc (bytes_pos w) fun _ => ih _ _
  | sync_store k xcl dmem addr v ret ih =>
    refine EvTree.devAccess_devPlaced
      (fun ho => EvTree.accessChecked_devPlaced ho fun _ hl => EvTree.store_placed hl fun _ => ih _ _)
      (fun dv hw hc => ?_)
    split
    · trivial
    · exact devStore_placed hw hc (bytes_pos _) (ih _ _)
  | rmw k noRet dmem addr w op ret ih =>
    exact EvTree.devAccess_devPlaced
      (fun ho => EvTree.accessChecked_devPlaced ho fun _ hl => EvTree.rmw_placed hl fun _ => ih _ _)
      (fun _ _ _ => trivial)
  | fence k ok ih => exact EvTree.fence_placed fun _ => ih _
  | undefined ret ih =>
    rename_i inst
    cases inst <;> simp only [toEvD] <;> first | trivial | exact EvTree.choose_placed fun _ => ih _
  | require_read_access _ _ ok ih => exact ih ()
  | require_write_access _ _ ok ih => exact ih ()
  | require_exec_access _ ok ih => exact ih ()
  | sync_load_pair k xcl dmem addr w ret ih =>
    refine EvTree.devAccess_devPlaced (fun ho => ?_) (fun _ _ _ => trivial)
    have hb := bytes_le w
    have h1 := bytes_pos w
    split
    · exact EvTree.accessChecked_devPlaced ho fun _ hl => EvTree.load_placed hl fun _ => ih _ _ _
    split
    · trivial
    · exact EvTree.accessChecked_devPlaced (ho.le hlow (by omega) (by omega) h1) fun _ hl =>
        EvTree.load_placed hl fun _ =>
          EvTree.accessChecked_devPlaced (ho.at hlow (j := w.bytes) (by omega) (by omega) h1) fun _ hl' =>
            EvTree.load_placed hl' fun _ => ih _ _ _
  | sync_store_pair k xcl dmem addr v1 v2 ret ih =>
    rename_i w
    refine EvTree.devAccess_devPlaced (fun ho => ?_) (fun _ _ _ => trivial)
    have hb := bytes_le w
    have h1 := bytes_pos w
    split
    · exact EvTree.accessChecked_devPlaced ho fun _ hl => EvTree.store_placed hl fun _ => ih _ _
    split
    · trivial
    · refine EvTree.accessChecked_devPlaced (ho.le hlow (by omega) (by omega) h1) fun _ hl =>
        EvTree.store_placed hl fun ok => ?_
      split
      · exact EvTree.accessChecked_devPlaced (ho.at hlow (j := w.bytes) (by omega) (by omega) h1) fun _ hl' =>
          EvTree.store_placed hl' fun _ => ih _ _
      · exact ih _ _
  | rmw_pair k dmem addr cmp1 cmp2 new1 new2 ret ih =>
    exact EvTree.devAccess_devPlaced (fun ho => caspTree_devPlaced hlow ho _ _ _ _ fun _ _ => ih _ _ _)
      (fun _ _ _ => trivial)

/-- `isaD dw`'s trees are placed by the windows. -/
theorem isaD_devPlacedBy (hlow : DevWin.NoLow dw) : (isaD dw).DevPlacedBy (DevWin.inWin dw) := by
  intro s tree h
  simp only [isaD, execD] at h
  split at h
  · cases h
  · cases h; exact EvTree.DevPlaced.map _ (toEvD_devPlaced hlow _ _)

/-- **AArch64 with device windows: a plain load never returns a device arrival,
at any reachable configuration** (from an initial configuration under
`DevWin.WF`): every tagged message is in a window, every untagged one and every
initialised location outside. -/
theorem isaD_devSep_reachableK {ds : Decls} {init : List (Loc × Val)}
    (hwf : DevWin.WF dw ds init) {A : Arch} {states : List State} {c : Config (isaD dw)}
    (h : Live.Bridge.ReachableK A (Config.init states init) c) : DevSep (DevWin.inWin dw) c.mem :=
  DevWin.devSep_reachableK (isaD_devPlacedBy hwf.noLow') hwf h

end Kraken.Promising.AArch64

-- Axiom pins.
/-- info: 'Kraken.Promising.AArch64.toEvD_devPlaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs in #print axioms Kraken.Promising.AArch64.toEvD_devPlaced
/-- info: 'Kraken.Promising.AArch64.isaD_devSep_reachableK' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs in #print axioms Kraken.Promising.AArch64.isaD_devSep_reachableK
