/-
**The branch-target check after the granule pass** (x86-64, untrusted):
the check `tgOkB` holds of the post-pass cells of every `Accepted3a`
program, from the pass check (`Scc.Cert.Granule.X64.check`).

The pass inserts own cells only where the flow state is `true`
(`Expands`): after a terminator, never right after a label. Own cells are
empty data cells (no jump target) and `.Lgw` labels, never a `.Lwc_` label.
So the invariant `TgInv3` of scc's instruction list carries to the
post-pass list (`tgInv3_expands`): a checked label is followed by the same
non-label, its run loses no jump, and each target label keeps its
occurrences, each followed by the same non-label.

- `wcL_not_own`, `next_label`, `own_of_dirTgt`: cell facts;
- `expands_run`: the run after a kept label (with `expands_at`,
  `expands_false_head`, `Spike/Lib/GranuleExpandsAt.lean`);
- `tgInv3_expands`: `TgInv3` through `Expands`;
- `tgInv3_accepted3a`: `TgInv3` of scc's cells (`tgOkB_accepted3a`'s body);
- `tgInv3_prog_accepted3a`: `TgInv3` of scc's instruction list;
- `tgOkB_post3`: the check on the post-pass cells.
-/
import Spike.Lib.LowerX64.G1TgOk3
import Spike.Lib.LowerX64.PostEm
import Spike.Lib.GranuleExpandsAt

namespace Spike.Lib.LowerX64

open Kraken
open Scc.Emit.X64
open CoreLang CoreTerm
open Spike.Lib.LowerNode (Pairwise2 LowC2 compiled2 funcs2)
open Scc.Lower (plainNames Accepted3a)
open Scc.Cert.Granule (Expands Cells)
open Scc.Cert.Granule.X64 (cellsX64 ownCell)
open Spike.Lib.X64.AllocG (abLabs)
open Spike.Lib.Granule (expands_at expands_false_head)

/-! ## Cells -/

/-- **A `.Lwc_` label is not one of the pass's own cells.** -/
theorem wcL_not_own {L : Label} (h : WcL L) : ownCell (.label L) = false := by
  simp only [ownCell]
  have hL : L = ".Lwc_" ++ String.ofList (L.toList.drop 5) := by
    apply String.ext
    rw [String.toList_append]
    simp only [String.toList_ofList]
    rw [← h, List.take_append_drop]
  rw [hL]
  unfold Scc.Cert.Maps.startsK
  rw [show (".Lwc_" ++ String.ofList (L.toList.drop 5)).toUTF8 =
      (".Lwc_" ++ String.ofList (L.toList.drop 5)).toByteArray from rfl,
    String.toByteArray_append, ByteArray.data_append, Array.toList_append]
  generalize (String.ofList (List.drop 5 L.toList)).toByteArray.data.toList = r
  have e1 : Scc.Emit.Granule.wordPrefix.toUTF8.data.toList = [46, 76, 103, 119] := by decide
  have e2 : ".Lwc_".toByteArray.data.toList = [46, 76, 119, 99, 95] := by decide
  rw [e1, e2]
  rfl

/-- **After a kept label the flow state is `false`.** -/
theorem next_label (pt : Bool) {l : Label} (h : ownCell (.label l) = false) :
    cellsX64.next pt (.label l) = false := by
  simp [Cells.next, cellsX64, h, Scc.Emit.Granule.insX64]

/-- **A directive with a jump target is not an own cell.** -/
theorem own_of_dirTgt {d : Directive} {T : Label} (h : dirTgt d = some T) : ownCell d = false := by
  cases d with
  | instr _ => rfl
  | label _ => simp [dirTgt] at h
  | byteArray _ => simp [dirTgt] at h

/-! ## `Expands` at a kept cell -/

/-- **The run of the expanded list has no kept cell the original's lacks.** -/
theorem expands_run {pt : Bool} {pi pf : List Directive} (h : Expands cellsX64 pt pi pf) :
    ∀ d ∈ pf.takeWhile nLab, ownCell d = false → d ∈ pi.takeWhile nLab := by
  induction h with
  | nil => intro d hd; simp at hd
  | keep _ c _ _ ih =>
    intro d hd hdo
    by_cases hn : nLab c = true
    · rw [List.takeWhile_cons_of_pos hn] at hd ⊢
      rcases List.mem_cons.mp hd with rfl | hd
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih d hd hdo)
    · rw [List.takeWhile_cons_of_neg hn] at hd
      simp at hd
  | ins _ o ho _ _ ih =>
    intro d hd hdo
    by_cases hn : nLab o = true
    · rw [List.takeWhile_cons_of_pos hn] at hd
      rcases List.mem_cons.mp hd with rfl | hd
      · exact absurd ho (by simp [cellsX64, hdo])
      · exact ih d hd hdo
    · rw [List.takeWhile_cons_of_neg hn] at hd
      simp at hd

/-! ## The invariant through the pass -/

/-- **`TgInv3` through `Expands`** (module docstring). -/
theorem tgInv3_expands {i f : List Directive} (h : Expands cellsX64 false i f) (hi : TgInv3 i) : TgInv3 f := by
  intro j L0 hj hw hab
  have hown : ownCell (.label L0) = false := wcL_not_own hw
  obtain ⟨j', pt', hj', hrest⟩ := expands_at h hj hown
  rw [next_label pt' hown] at hrest
  obtain ⟨⟨d, hd, hnd⟩, hrun⟩ := hi j' L0 hj' hw hab
  have hhead := expands_false_head hrest
  simp only [List.getElem?_drop, Nat.add_zero] at hhead
  refine ⟨⟨d, by rw [hhead]; exact hd, hnd⟩, ?_⟩
  intro d' hd' T hT
  obtain ⟨hab', hmem, hwf⟩ := hrun d' (expands_run hrest d' hd' (own_of_dirTgt hT)) T hT
  have hmemf : Directive.label T ∈ f := by
    rw [← h.filter_not_own] at hmem
    exact (List.mem_filter.mp hmem).1
  refine ⟨hab', hmemf, ?_⟩
  rcases hwf with hw' | hf
  · exact .inl hw'
  · right
    intro m hm
    have hTo : ownCell (.label T) = false := h.noOwn _ hmem
    obtain ⟨m', pt2, hm', hr2⟩ := expands_at h hm hTo
    rw [next_label pt2 hTo] at hr2
    have hh := expands_false_head hr2
    simp only [List.getElem?_drop, Nat.add_zero] at hh
    rw [hh]
    exact hf m' hm'

/-! ## The pre-pass invariant -/

/-- **`TgInv3` of scc's cells of every `Accepted3a` program** (the body of
`tgOkB_accepted3a`, before `tgOkB_of_tgInv3`). -/
theorem tgInv3_accepted3a {cfg : Scc.Config} {p : CoreTerm.Prog} {sizes : List Nat}
    (hp : Scc.Lower.Accepted3a p = true)
    (hne : Scc.Cert.PlaceOK.X64.cellsOfEmitted (Scc.Lower.X64.lowerAll cfg p) sizes ≠ []) :
    TgInv3 ((Scc.Cert.PlaceOK.X64.cellsOfEmitted (Scc.Lower.X64.lowerAll cfg p) sizes).map (·.1)) := by
  cases hl : Scc.Lower.X64.lowerAll? cfg p with
  | error err =>
    exfalso
    apply hne
    have : Scc.Lower.X64.lowerAll cfg p = default := by unfold Scc.Lower.X64.lowerAll; rw [hl]
    rw [this]
    rfl
  | ok e =>
    obtain ⟨ws, rt, hws, hrt, -, hir0, -⟩ :=
      Spike.Lib.LowerNode.lowerIR_accepted3a cfg hp (Scc.Lower.InvX64.lowerAll?_low_x64 hl)
    have hir : (Scc.Lower.X64.lowerAll cfg p).low.ir =
        Scc.Lower.Inv.progOf cfg.layout rt (funcs2 p ws) := by
      simp only [Scc.Lower.X64.lowerAll, hl]; exact hir0
    have hd : ∀ d ∈ (Scc.Lower.X64.lowerAll cfg p).low.ir.data, NUW d.name := by
      rw [hir]; exact runtimeData_noUW _
    obtain ⟨areas, rs, H, Tl, hf, hcells, hH, hTl, L, hL⟩ := lowerAll_parts3 hne hd
    rw [hir] at hf
    obtain ⟨rs1, rs2, n', rfl, h1, h2⟩ := emitFuncs_append (fs := rt) hf
    rw [hcells]
    let Ns : List Label := (plainNames p).map Scc.Lower.Names.user
    have hNsU : ∀ T ∈ Ns, UsrN T ∧ T ∉ Spike.Lib.X64.AllocG.abLabs := by
      intro T hT
      obtain ⟨g, -, rfl⟩ := List.mem_map.mp hT
      exact ⟨usrN_user g, usrN_not_abLabs (usrN_user g)⟩
    have hprog : H ++ ((rs1 ++ rs2).map (fun (r : List Item × List Map) => dOf r.1) ++ [Tl]).flatten =
        (H ++ (rs1.map fun (r : List Item × List Map) => dOf r.1).flatten) ++
          (rs2.map (fun (r : List Item × List Map) => dOf r.1) ++ [Tl]).flatten := by
      simp only [List.map_append, List.flatten_append, List.append_assoc]
    -- the user functions' segments
    have hU : ∀ r ∈ rs2, UserPart3 Ns (dOf r.1) := by
      intro r hr
      obtain ⟨f, hf2, m, k, hk⟩ := emitFuncs_mem h2 r hr
      obtain ⟨⟨g, hname⟩, hblk, hbr, hnt⟩ := funcs3_c2 hp hws hf2
      exact userPart3_of hk hname hblk Ns (userFunc_tgts3 hk g hname Ns hNsU hblk hbr hnt)
    refine tgInv3_of_parts (Ns := Ns) hprog ?_ ?_ ?_ ?_
    · -- the header and the runtime functions: no user label nor user name
      intro L' hL'
      rcases List.mem_append.mp hL' with hL' | hL'
      · exact hH L' hL'
      · obtain ⟨ds, hds, hL'⟩ := List.mem_flatten.mp hL'
        obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hds
        obtain ⟨f, hf1, m, k, hk⟩ := emitFuncs_mem h1 r hr
        exact rtFunc_noUW hrt hf1 hk L' hL'
    · -- each part
      intro Q hQ
      rcases List.mem_append.mp hQ with hQ | hQ
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hQ
        exact .inr (hU r hr)
      · rw [List.mem_singleton.mp hQ]
        exact .inl fun L' h => hTl L' h
    · -- each part starts with a label
      intro Q hQ d hd
      rcases List.mem_append.mp hQ with hQ | hQ
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hQ
        obtain ⟨name, P', hP, -⟩ := hU r hr
        rw [hP] at hd
        cases hd
        rfl
      · rw [List.mem_singleton.mp hQ, hL] at hd
        cases hd
        rfl
    · -- each tail target is a label of the program
      intro T hT
      obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hT
      obtain ⟨f, hf2, hname⟩ := user_mem_funcs2 hp hws hg
      obtain ⟨r, hr, hm⟩ := emitFuncs_mem_label h2 hf2
      rw [hname] at hm
      exact List.mem_append_right _ (List.mem_flatten.mpr ⟨dOf r.1,
        List.mem_append_left _ (List.mem_map.mpr ⟨r, List.mem_append_right _ hr, rfl⟩), hm⟩)

/-- Every instruction list has a size table fitting it. -/
theorem exists_sizedCells : ∀ (i : _root_.Program), ∃ t cs, Kraken.Promising.X64.sizedCells i t = some cs
  | [] => ⟨[], [], rfl⟩
  | .label l :: ds =>
    let ⟨t, cs, h⟩ := exists_sizedCells ds
    ⟨t, (.label l, 0) :: cs, by simp [Kraken.Promising.X64.sizedCells, h]⟩
  | .instr x :: ds =>
    let ⟨t, cs, h⟩ := exists_sizedCells ds
    ⟨0 :: t, (.instr x, 0) :: cs, by simp [Kraken.Promising.X64.sizedCells, h]⟩
  | .byteArray x :: ds =>
    let ⟨t, cs, h⟩ := exists_sizedCells ds
    ⟨0 :: t, (.byteArray x, 0) :: cs, by simp [Kraken.Promising.X64.sizedCells, h]⟩

/-- **`TgInv3` of scc's instruction list of every `Accepted3a` program.** -/
theorem tgInv3_prog_accepted3a {cfg : Scc.Config} {p : CoreTerm.Prog} {i : _root_.Program}
    (hp : Scc.Lower.Accepted3a p = true) (hi : (Scc.Lower.X64.lowerAll cfg p).prog = some i) : TgInv3 i := by
  cases i with
  | nil => intro j L0 hj; simp at hj
  | cons d ds =>
    obtain ⟨t, cs, hcs⟩ := exists_sizedCells (d :: ds)
    have hc : Scc.Cert.PlaceOK.X64.cellsOfEmitted (Scc.Lower.X64.lowerAll cfg p) t = cs := by
      simp only [Scc.Cert.PlaceOK.X64.cellsOfEmitted, hi, Option.bind_some, hcs, Option.getD_some]
    have hm := Kraken.Promising.X64.sizedCells_fst hcs
    have hne : cs ≠ [] := by rintro rfl; simp at hm
    have H := tgInv3_accepted3a (cfg := cfg) (sizes := t) hp (by rw [hc]; exact hne)
    rwa [hc, hm] at H

/-! ## The check after the pass -/

/-- **The branch-target check on the post-pass cells** of an `Accepted3a`
program, from the stages of the lowering and the emitter and the pass
check. -/
theorem tgOkB_post3 {cfg : Scc.Config} {p : CoreTerm.Prog} {ir : Scc.IR.Program} {setup : Bool}
    {items final tits : List Scc.Emit.X64.Item} {sps : List (String × List Int × List Int)}
    {tbl : List Kraken.DataImage.Item} (sizes : List Nat) (hp : Scc.Lower.Accepted3a p = true)
    (h1 : Scc.Cert.PlaceOK.X64.lowered1 cfg p = some (ir, setup))
    (h2 : Scc.Emit.X64.emitItemsMaps ir = .ok (items, sps))
    (h3 : Scc.Lower.X64.tablesOf ir items cfg.gcWit = .ok (tits, tbl))
    (hc : Scc.Cert.Granule.X64.check final items = true) :
    tgOkB (Scc.Cert.PlaceOK.X64.cellsOfEmitted (lowerAllW cfg p (Scc.Cert.Granule.X64.textCells final)) sizes)
      = true := by
  obtain ⟨fd, i, hf, hi, hE⟩ := Scc.Cert.Granule.X64.expands_of_check hc
  have hpi : (Scc.Lower.X64.lowerAll cfg p).prog = some i :=
    (Scc.Cert.Granule.X64.lowerAll_prog h1 h2 h3).trans hi
  have hinv := tgInv3_expands hE (tgInv3_prog_accepted3a hp hpi)
  obtain ⟨em, hem⟩ := lowerAll?_ok_of_stages h1 h2
  simp only [Scc.Cert.PlaceOK.X64.cellsOfEmitted, lowerAllW, progW_ok hem, hf, Option.bind_some]
  cases hs : Kraken.Promising.X64.sizedCells fd sizes with
  | none => rfl
  | some cs =>
    simp only [Option.getD_some]
    exact tgOkB_of_tgInv3 (by rw [Kraken.Promising.X64.sizedCells_fst hs]; exact hinv)

end Spike.Lib.LowerX64

/-- info: 'Spike.Lib.LowerX64.tgInv3_expands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.tgInv3_expands

/-- info: 'Spike.Lib.LowerX64.tgOkB_post3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.tgOkB_post3
