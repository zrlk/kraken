/-
Device placement for x86-64: every tree `toEvD dw ds` builds is `DevPlaced` by
the windows, so (with `DevWin.WF`) a plain load never returns a device arrival at
any reachable configuration of `isaD dw` (`isaD_devSep_reachableK`).

The lemmas on trees take `DevWin.NoLow dw` (no window in the first 64 bytes,
`DevWin.WF.noLow`); the theorem on reachable configurations takes `DevWin.WF`.
-/
import Kraken.Promising.DevPlace
import Kraken.Promising.X64

namespace Kraken.Promising.X64

open Kraken Kraken.Promising

variable {dw : List DevWin}

private theorem bytes_pos (w : Width) : 1 ≤ w.bytes := by cases w <;> decide

private theorem avx_bytes (w : AvxWidth) : 16 ≤ w.bytes ∧ w.bytes ≤ 64 ∧ 8 * (w.bytes / 8) = w.bytes := by
  cases w <;> decide

/-- The vector pieces of a load at `addr` (`n` pieces) are placed when the
`8 n` bytes at `addr` are outside every window. -/
theorem loadPieces_devPlaced {σ : Type} {ds : Decls} {dmem : DataMem} :
    ∀ (n : Nat) (addr : BitVec 64) {k : List UInt8 → EvTree σ}, DevWin.OutWithin dw addr (8 * n) →
      (∀ bs, (k bs).DevPlaced (DevWin.inWin dw)) → (loadPieces ds dmem addr n k).DevPlaced (DevWin.inWin dw)
  | 0, _, _, _, hk => hk _
  | n + 1, addr, k, ho, hk => by
    have hrest : ∀ bs, (loadPieces ds dmem (addr + 8) n fun bs' => k (bs ++ bs')).DevPlaced (DevWin.inWin dw) :=
      fun bs => loadPieces_devPlaced n (addr + 8)
        ((show 8 * n = 8 * (n + 1) - 8 by omega) ▸ ho.shift (j := 8) (by rw [BitVec.toNat_add]; rfl))
        fun _ => hk _
    unfold loadPieces
    split
    · exact hrest _
    · split
      · trivial
      · exact EvTree.access_devPlaced (ho.out (by omega) (by omega)) fun _ hl => EvTree.load_placed hl fun _ => hrest _

/-- The vector pieces of a store at `addr` (`n` pieces) are placed when the
`8 n` bytes at `addr` are outside every window. -/
theorem storePieces_devPlaced {σ : Type} {ds : Decls} :
    ∀ (n : Nat) (addr : BitVec 64) (bs : List UInt8) (dmem : DataMem) {k : DataMem → EvTree σ},
      DevWin.OutWithin dw addr (8 * n) → (∀ d, (k d).DevPlaced (DevWin.inWin dw)) →
      (storePieces ds addr n bs dmem k).DevPlaced (DevWin.inWin dw)
  | 0, _, _, _, _, _, hk => hk _
  | n + 1, addr, bs, dmem, k, ho, hk => by
    have ho' : DevWin.OutWithin dw (addr + 8) (8 * n) := by
      exact (show 8 * n = 8 * (n + 1) - 8 by omega) ▸ ho.shift (j := 8) (by rw [BitVec.toNat_add]; rfl)
    unfold storePieces
    split
    · exact storePieces_devPlaced n _ _ _ ho' hk
    · split
      · trivial
      · exact EvTree.access_devPlaced (ho.out (by omega) (by omega)) fun _ hl =>
          EvTree.store_placed hl fun _ => storePieces_devPlaced n _ _ _ ho' hk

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
  | gp_unaligned => trivial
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
  | rmw k dmem addr w op ret ih =>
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
  | require_read_access_avx _ _ _ ok ih => exact ih ()
  | require_write_access_avx _ _ _ ok ih => exact ih ()
  | nonmem_load_avx atomic dmem addr w ret ih =>
    obtain ⟨h16, h64, h8⟩ := avx_bytes w
    refine EvTree.devAccess_devPlaced (fun ho => ?_) (fun _ _ _ => trivial)
    split
    · exact EvTree.access_devPlaced (ho.le hlow h64 h16 (by omega)) fun _ hl =>
        EvTree.load_placed hl fun _ => ih _ _
    · exact loadPieces_devPlaced _ _ (by rw [h8]; exact DevWin.OutWithin.of_out hlow h64 ho) fun _ => ih _ _
  | nonmem_store_avx atomic dmem addr v ret ih =>
    rename_i w
    obtain ⟨h16, h64, h8⟩ := avx_bytes w
    refine EvTree.devAccess_devPlaced (fun ho => ?_) (fun _ _ _ => trivial)
    split
    · exact EvTree.access_devPlaced (ho.le hlow h64 h16 (by omega)) fun _ hl =>
        EvTree.store_placed hl fun _ => ih _
    · exact storePieces_devPlaced _ _ _ _ (by rw [h8]; exact DevWin.OutWithin.of_out hlow h64 ho) fun _ => ih _
  | rmw16 k dmem addr op ret ih =>
    exact EvTree.devAccess_devPlaced
      (fun ho => EvTree.access_devPlaced ho fun _ hl => EvTree.rmw_placed hl fun _ => ih _ _)
      (fun _ _ _ => trivial)

/-- `isaD dw`'s trees are placed by the windows. -/
theorem isaD_devPlacedBy (hlow : DevWin.NoLow dw) : (isaD dw).DevPlacedBy (DevWin.inWin dw) := by
  intro s tree h
  simp only [isaD, execD] at h
  split at h
  · cases h
  · cases h; exact EvTree.DevPlaced.map _ (toEvD_devPlaced hlow _ _)

/-- **x86-64 with device windows: a plain load never returns a device arrival,
at any reachable configuration** (from an initial configuration under
`DevWin.WF`). -/
theorem isaD_devSep_reachableK {ds : Decls} {init : List (Loc × Val)}
    (hwf : DevWin.WF dw ds init) {A : Arch} {states : List State} {c : Config (isaD dw)}
    (h : Live.Bridge.ReachableK A (Config.init states init) c) : DevSep (DevWin.inWin dw) c.mem :=
  DevWin.devSep_reachableK (isaD_devPlacedBy hwf.noLow') hwf h

end Kraken.Promising.X64

-- Axiom pins.
/-- info: 'Kraken.Promising.X64.toEvD_devPlaced' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs in #print axioms Kraken.Promising.X64.toEvD_devPlaced
/-- info: 'Kraken.Promising.X64.isaD_devSep_reachableK' depends on axioms: [propext, Classical.choice, Quot.sound] -/ #guard_msgs in #print axioms Kraken.Promising.X64.isaD_devSep_reachableK
