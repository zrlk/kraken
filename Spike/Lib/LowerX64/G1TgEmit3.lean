/-
**The shape of scc's x86-64 code cells, with user names** (x86-64): the
twin of `Spike/Lib/LowerX64/G1TgEmit.lean` with neither user labels (`WcL`)
nor user names (`UsrN`, the emitter's function names `wc_…`) in the header
and the tail (`NUW`): the header's and the tail's names are reserved
(`scc_…`, the trampolines', `.L…` labels), so no part but a user
function's places a user name.

- `NUW`, `labNU`: a label neither a user label nor a user name;
- `emitHead_nu`, `emitTail_nu`, `emitTail_head3`;
- `emitItemsMaps_parts3`, `lowerAll_parts3`.
-/
import Spike.Lib.LowerX64.G1TgEmit
import Spike.Lib.LowerX64.G1TgSeg3

namespace Spike.Lib.LowerX64

open Kraken
open Scc.Emit.X64

/-- **Neither a user label nor a user name.** -/
def NUW (L : Label) : Prop := ¬ WcL L ∧ ¬ UsrN L

instance : DecidablePred NUW := fun L =>
  inferInstanceAs (Decidable (¬ WcL L ∧ ¬ L.toList.take 3 = "wc_".toList))

instance : DecidablePred UsrN := fun L => inferInstanceAs (Decidable (L.toList.take 3 = "wc_".toList))

/-! ## Items with no user label -/

/-- **An item with no user label**: no label, or a label off `WcL`. -/
def labNU : Item → Bool
  | .d (.label l) => !decide (WcL l) && !decide (UsrN l)
  | _ => true

/-- A label off `WcL` has `labNU`. -/
theorem labNU_label {l : String} (h : NUW l) : labNU (.d (.label l)) = true := by
  simp [labNU, h.1, h.2]

/-- The labels of `labNU` items are off `WcL`. -/
theorem nuw_of_labNU {items : List Item} (h : ∀ it ∈ items, labNU it = true) :
    ∀ L, Directive.label L ∈ dOf items → NUW L := by
  intro L hL
  obtain ⟨it, hit, e⟩ := List.mem_filterMap.mp hL
  cases it with
  | d x =>
    simp only [Option.some.injEq] at e
    subst e
    simpa [labNU, NUW] using h _ hit
  | _ => cases e

theorem freshL_nu (fn : String) : PreP labNU (freshL fn) :=
  PreP.of_out fun s a s' h => by cases h; rfl
theorem recordMap_nu (l : String) (st hp : List Int) : PreP labNU (recordMap l st hp) :=
  PreP.of_out fun s a s' h => by cases h; rfl
theorem slotOff_nu (fr : Frame) (r : Scc.IR.Reg) : PreP labNU (fr.slotOff r) := by
  unfold Frame.slotOff
  split
  · exact PreP.pure' _
  · exact PreP.throw' _
theorem slot_nu (fr : Frame) (r : Scc.IR.Reg) : PreP labNU (fr.slot r) := by
  unfold Frame.slot
  exact PreP.bind' (slotOff_nu fr r) fun _ => PreP.pure' _

/-- One step of a `PreP labNU` proof of the header or the tail. -/
macro "nu_step" : tactic => `(tactic| first
  | (with_reducible exact PreP.pure' _) | (with_reducible exact PreP.throw' _)
  | (with_reducible exact PreP.item' rfl) | (with_reducible exact PreP.item' (by decide))
  | (with_reducible exact PreP.get')
  | (with_reducible exact freshL_nu _) | (with_reducible exact recordMap_nu _ _ _)
  | (with_reducible exact slotOff_nu _ _) | (with_reducible exact slot_nu _ _)
  | (unfold ins) | (unfold lbl) | (unfold dir) | (unfold sysc) | (unfold ud2) | (unfold movFs)
  | (unfold movRR) | (unfold movl) | (unfold zero32) | (unfold callSym) | (unfold jmpTo)
  | (with_reducible apply PreP.bind') | (with_reducible apply PreP.forIn') | (with_reducible apply PreP.mapM')
  | (intro _) | (split))

/-- The trampolines' symbols are off `WcL`. -/
theorem kabiSlots_nu : ∀ b ∈ Scc.IR.Tcb.kabiSlots, NUW b.1 := by decide

/-- **The header holds no user label.** -/
theorem emitHead_nu (p : Scc.IR.Program) : PreP labNU (emitHead p) := by
  simp only [emitHead, emitKabi]
  repeat (first
    | (refine PreP.forIn_mem _ _ (fun b hb _ => ?_) _
       repeat (first | (with_reducible exact PreP.item' (labNU_label (kabiSlots_nu b hb))) | nu_step))
    | nu_step)

/-- A data item's code holds no user label where its name is none. -/
theorem emitData_nu {d : Scc.IR.Data} (hd : NUW d.name) : PreP labNU (emitData d) := by
  unfold emitData
  split
  all_goals repeat (first | (with_reducible exact PreP.item' (labNU_label hd)) | nu_step)

/-- **The tail holds no user label** where the program's data names are
none. -/
theorem emitTail_nu {p : Scc.IR.Program} (hd : ∀ d ∈ p.data, NUW d.name) : PreP labNU (emitTail p) := by
  unfold emitTail
  dsimp only
  repeat (first
    | (refine PreP.forIn_mem _ _ (fun d hdm _ => PreP.bind' (emitData_nu (hd d hdm)) fun _ => PreP.pure' _) _)
    | (unfold emitMaps) | (unfold emitMorestack) | nu_step)

/-! ## The tail's first items -/

/-- **The tail's items start with `.text` items whose only directive is a
label off `WcL`.** -/
theorem emitTail_head3 {p : Scc.IR.Program} {s s' : S} (h : emitTail p s = .ok ((), s')) :
    ∃ T0 L c, (∀ it ∈ T0, textN it = true) ∧ dOf T0 = [.label L] ∧ NUW L ∧
      s'.out = c ++ T0.reverse ++ s.out := by
  unfold emitTail at h
  cases hg : p.growth with
  | some g =>
    simp only [hg] at h
    obtain ⟨u, s1, h1, h2⟩ := bind_inv_E h
    obtain ⟨c2, hc2⟩ := ((by (try dsimp only); repeat (first | (unfold emitData) | (unfold emitMaps) | pre_step)) :
      Pre _).out _ _ _ h2
    simp only [emitMorestack] at h1
    obtain ⟨_, t1, e1, h1⟩ := bind_inv_E h1
    obtain ⟨_, t2, e2, h1⟩ := bind_inv_E h1
    obtain ⟨_, t3, e3, h1⟩ := bind_inv_E h1
    cases e1; cases e2; cases e3
    obtain ⟨c1, hc1⟩ := ((by repeat pre_step) : Pre _).out _ _ _ h1
    refine ⟨[.blank, .dir s!".type {Scc.IR.StackMap.morestackSym}, @function",
      .d (.label Scc.IR.StackMap.morestackSym)], _, c2 ++ c1, by decide, rfl, by decide, ?_⟩
    rw [hc2, hc1]
    simp
  | none =>
    simp only [hg] at h
    obtain ⟨_, t1, e1, h2⟩ := bind_inv_E h
    cases e1
    obtain ⟨c3, hc3⟩ := ((by (try dsimp only); repeat (first | (unfold emitData) | (unfold emitMaps) | pre_step)) :
      Pre _).out _ _ _ h2
    refine ⟨[.d (.label Scc.IR.StackMap.textEndSym)], _, c3, by decide, rfl, by decide, ?_⟩
    rw [hc3]
    simp

/-! ## The parts of the output -/

/-- **`emitItemsMaps`'s items**: `.text` header items with no user label,
the functions' items, the tail's first `.text` items whose one directive is
a label off `WcL`, then items with no user label (the program's data names
off `WcL`). -/
theorem emitItemsMaps_parts3 {ir : Scc.IR.Program} {items : List Item} {sps : List Map}
    (h : emitItemsMaps ir = .ok (items, sps)) (hd : ∀ d ∈ ir.data, NUW d.name) :
    ∃ areas rs H T0 L T1, emitFuncs ir areas ir.funcs 0 = .ok rs ∧ (∀ it ∈ H, textN it = true) ∧
      (∀ it ∈ H, labNU it = true) ∧ (∀ it ∈ T0, textN it = true) ∧ dOf T0 = [.label L] ∧ NUW L ∧
      (∀ it ∈ T1, labNU it = true) ∧ items = H ++ rs.flatMap (·.1) ++ T0 ++ T1 := by
  obtain ⟨areas, -, h⟩ := except_bind_ok h
  obtain ⟨rs, hrs, h⟩ := except_bind_ok h
  obtain ⟨⟨⟨⟩, hs⟩, hh, h⟩ := except_bind_ok h
  obtain ⟨⟨⟨⟩, ts⟩, ht, h⟩ := except_bind_ok h
  cases h
  obtain ⟨c, hc, hp⟩ := (emitHead_prep ir).out _ _ _ hh
  obtain ⟨cn, hcn, hpn⟩ := (emitHead_nu ir).out _ _ _ hh
  obtain ⟨T0, L, c1, hT0, hdT0, hL, hc1⟩ := emitTail_head3 ht
  obtain ⟨c2, hc2, hp2⟩ := (emitTail_nu hd).out _ _ _ ht
  simp only [List.append_nil] at hc hcn hc1 hc2
  refine ⟨areas, rs, hs.out.reverse, T0, L, c1.reverse, hrs, fun it hi => hp it ?_, fun it hi => hpn it ?_,
    hT0, hdT0, hL, fun it hi => hp2 it ?_, ?_⟩
  · rw [hc] at hi; exact List.mem_reverse.mp hi
  · rw [hcn] at hi; exact List.mem_reverse.mp hi
  · rw [← hc2, hc1]; exact List.mem_append_left _ (List.mem_reverse.mp hi)
  · rw [hc1]
    simp

/-- **The cells of scc's x86-64 output, as the check reads them** (where
there are any, the program's data names off `WcL`): the header's
directives, with no user label, the functions' (`emitFuncs`'s items, in
order), then a tail starting with a label, with no user label. -/
theorem lowerAll_parts3 {cfg : Scc.Config} {p : CoreTerm.Prog} {sizes : List Nat}
    (hne : Scc.Cert.PlaceOK.X64.cellsOfEmitted (Scc.Lower.X64.lowerAll cfg p) sizes ≠ [])
    (hd : ∀ d ∈ (Scc.Lower.X64.lowerAll cfg p).low.ir.data, NUW d.name) :
    ∃ areas rs H Tl, emitFuncs (Scc.Lower.X64.lowerAll cfg p).low.ir areas
        (Scc.Lower.X64.lowerAll cfg p).low.ir.funcs 0 = .ok rs ∧
      (Scc.Cert.PlaceOK.X64.cellsOfEmitted (Scc.Lower.X64.lowerAll cfg p) sizes).map (·.1) =
        H ++ (rs.map (fun (r : List Item × List Map) => dOf r.1) ++ [Tl]).flatten ∧
      (∀ L, Directive.label L ∈ H → NUW L) ∧ (∀ L, Directive.label L ∈ Tl → NUW L) ∧
      ∃ L, Tl.head? = some (.label L) := by
  cases hl : Scc.Lower.X64.lowerAll? cfg p with
  | error e =>
    have : Scc.Lower.X64.lowerAll cfg p = default := by unfold Scc.Lower.X64.lowerAll; rw [hl]
    rw [this] at hne
    exact absurd rfl hne
  | ok e =>
    have he : Scc.Lower.X64.lowerAll cfg p = e := by unfold Scc.Lower.X64.lowerAll; rw [hl]
    rw [he] at hne hd ⊢
    obtain ⟨l, -, hl⟩ := except_bind_ok hl
    obtain ⟨⟨items, sps⟩, hE, hl⟩ := except_bind_ok hl
    cases hl
    obtain ⟨areas, rs, H, T0, L, T1, hf, hH, hHn, hT0, hdT0, hL, hT1, hi⟩ := emitItemsMaps_parts3 hE hd
    refine ⟨areas, rs, ?_⟩
    unfold Scc.Cert.PlaceOK.X64.cellsOfEmitted at hne ⊢
    dsimp only at hne ⊢
    cases hp : Scc.Lower.X64.textDirectives items with
    | none => rw [hp] at hne; exact absurd rfl hne
    | some prog =>
      cases hs : Kraken.Promising.X64.sizedCells prog sizes with
      | none => rw [hp] at hne; simp [hs] at hne
      | some cells =>
        simp only [Option.bind_some, hs, Option.getD_some]
        rw [Kraken.Promising.X64.sizedCells_fst hs]
        rw [hi, show H ++ rs.flatMap (·.1) ++ T0 ++ T1 = H ++ (rs.flatMap (·.1) ++ T0) ++ T1 by
          simp only [List.append_assoc]] at hp
        have hB : ∀ it ∈ rs.flatMap (·.1) ++ T0, textN it = true := fun it hit => by
          rcases List.mem_append.mp hit with hit | hit
          · obtain ⟨r, hr, hit⟩ := List.mem_flatMap.mp hit
            obtain ⟨i, hi', rfl⟩ := List.mem_iff_getElem.mp hr
            obtain ⟨hlen, hall⟩ := emitFuncs_labels hf
            exact (hall i (hlen ▸ hi')).1 it hit
          · exact hT0 it hit
        obtain ⟨Z, hZ, hZl⟩ := textDirectives_append_labs hH hB hp
        refine ⟨dOf H, .label L :: Z, hf, ?_, nuw_of_labNU hHn, ?_, ⟨L, rfl⟩⟩
        · have e1 : dOf (rs.flatMap (·.1) ++ T0) =
              (rs.map fun (r : List Item × List Map) => dOf r.1).flatten ++ [.label L] := by
            rw [show dOf (rs.flatMap (·.1) ++ T0) = dOf (rs.flatMap (·.1)) ++ dOf T0 from
              List.filterMap_append, hdT0]
            congr 1
            simp only [dOf, List.filterMap_flatMap]
            rfl
          rw [hZ, e1]
          simp
        · intro L' hL'
          rcases List.mem_cons.mp hL' with e | hL'
          · cases e; exact hL
          · exact nuw_of_labNU hT1 L' (List.mem_filterMap.mpr ⟨_, hZl L' hL', rfl⟩)

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.lowerAll_parts3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.lowerAll_parts3
