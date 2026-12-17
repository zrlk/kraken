/-
**The branch-target check with gaps after the granule pass** (AArch64,
untrusted; the twin of `Spike/Lib/LowerX64/G1TgPost3.lean`): `tgOkB2`
holds of the post-pass instruction list of every `Accepted3a` program, from
the pass check and the placement check on the post-pass output.

`tgOkB2_accepted3a` (`Spike/Lib/LowerA64/G1TgUser2.lean`) is the invariant
`TgInv2` of scc's list (from the emitter's structure) and the tail callees'
names passing `tgtOkB2` (from `placeOKAt`). The pass inserts own cells only
where the flow state is `true` (`Expands`): never right after a label, never
an instruction, and never a `_wc_` label. So `TgInv2` carries to the
post-pass list (`tgInv2_expands`), and the names' part comes from
`placeOKAt` on the post-pass output itself (`tgtOkB2_names_W`, the
`Spike.Lib.LowerA64.W` code facts).

- `wcL_not_own`, `next_label`, `own_of_dirTgt`, `expands_runA`: cell facts;
- `tgInv2_expands`: `TgInv2` through `Expands`;
- `tgInv2_accepted3a`: `TgInv2` of scc's list (`tgOkB2_accepted3a`'s emitter part);
- `tgtOkB2_names_W`: the tail callees' names at `lowerAllW`;
- `tgOkB2_post3`: the check on the post-pass list.
-/
import Spike.Lib.LowerA64.G1TgUser2
import Spike.Lib.LowerA64.PostEm
import Spike.Lib.GranuleExpandsAt
import Spike.Lib.R2W.A64.FnCode3Me

namespace Spike.Lib.LowerA64

open Kraken Kraken.Promising Kraken.Promising.AArch64
open Scc.Emit.A64
open Scc.Cert.Rt.A64 (isIns)
open Scc.Cert.Code1A64 (instsItems blockItems hasAddChk)
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64
open CoreLang CoreTerm
open Spike.Lib.LowerShape (InstC2 TermC2 BlockC2 ResC2 func2 lowerC2_resC2)
open Spike.Lib.LowerNode (Pairwise2 LowC2 compiled2 funcs2 TailOf)
open Spike.Lib.RtLabs (FnRt rtFuncs_names)
open Spike.Lib.A64.AllocG (abLabs)
open Scc.Lower (Cx3 body3)
open Scc.Cert.Granule (Expands Cells)
open Scc.Cert.Granule.A64 (cellsA64 ownCell)
open Spike.Lib.Granule (expands_at expands_false_head)

/-! ## Cells -/

/-- **A `_wc_` label is not one of the pass's own cells.** -/
theorem wcL_not_own {L : Label} (h : wcL L = true) : ownCell (.label L) = false := by
  cases ho : ownCell (.label L) with
  | false => rfl
  | true =>
    exfalso
    simp only [ownCell, Scc.Cert.Maps.startsK] at ho
    obtain ⟨t, ht⟩ := List.isPrefixOf_iff_prefix.mp ho
    have hb : (['.', 'L', 'g', 'w'] : List Char).utf8Encode ++ ⟨t.toArray⟩ = L.toList.utf8Encode := by
      rw [← String.toByteArray_ofList (l := L.toList), String.ofList_toList]
      apply ByteArray.ext
      rw [ByteArray.data_append]
      apply Array.toList_inj.mp
      rw [Array.toList_append]
      have e1 : (['.', 'L', 'g', 'w'] : List Char).utf8Encode.data.toList =
          Scc.Emit.Granule.wordPrefix.toUTF8.data.toList := by decide
      rw [e1]
      exact ht
    obtain ⟨r, hr⟩ := List.isPrefix_of_utf8Encode_append_eq_utf8Encode _ hb
    rw [wcL, ← hr] at h
    simp at h

/-- **After a kept label the flow state is `false`.** -/
theorem next_label (pt : Bool) {l : Label} (h : ownCell (.label l) = false) :
    cellsA64.next pt (.label l) = false := by
  simp [Cells.next, cellsA64, h, Scc.Emit.Granule.insA64]

/-- **A directive with a branch target is not an own cell.** -/
theorem own_of_dirTgt {d : Directive} {T : Label} (h : dirTgt d = some T) : ownCell d = false := by
  cases d with
  | instr _ => rfl
  | _ => simp [dirTgt] at h

/-- **The instructions after a cell of the expanded list are the original's.** -/
theorem expands_runA {pt : Bool} {pi pf : List Directive} (h : Expands cellsA64 pt pi pf) :
    ∀ d ∈ pf.takeWhile isIns, d ∈ pi.takeWhile isIns := by
  induction h with
  | nil => intro d hd; simp at hd
  | keep _ c _ _ ih =>
    intro d hd
    by_cases hn : isIns c = true
    · rw [List.takeWhile_cons_of_pos hn] at hd ⊢
      rcases List.mem_cons.mp hd with rfl | hd
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih d hd)
    · rw [List.takeWhile_cons_of_neg hn] at hd
      simp at hd
  | ins _ o ho _ _ ih =>
    intro d hd
    have hn : isIns o = false := by
      cases o with
      | instr _ => simp [cellsA64, ownCell] at ho
      | _ => rfl
    rw [List.takeWhile_cons_of_neg (by simp [hn])] at hd
    simp at hd

/-! ## The invariant through the pass -/

/-- **`TgInv2` through `Expands`** (module docstring). -/
theorem tgInv2_expands {Tg : Label → Prop} {i f : List Directive} (h : Expands cellsA64 false i f)
    (hi : TgInv2 Tg i) : TgInv2 Tg f := by
  intro j L0 hj hw hab
  have hown : ownCell (.label L0) = false := wcL_not_own hw
  obtain ⟨j', pt', hj', hrest⟩ := expands_at h hj hown
  rw [next_label pt' hown] at hrest
  obtain ⟨⟨d, hd, hnd⟩, hrun⟩ := hi j' L0 hj' hw hab
  have hhead := expands_false_head hrest
  simp only [List.getElem?_drop, Nat.add_zero] at hhead
  refine ⟨⟨d, by rw [hhead]; exact hd, hnd⟩, ?_⟩
  intro d' hd' T hT
  rcases hrun d' (expands_runA hrest d' hd') T hT with ⟨hw', hab', hmem⟩ | htg
  · refine .inl ⟨hw', hab', ?_⟩
    rw [← h.filter_not_own] at hmem
    exact (List.mem_filter.mp hmem).1
  · exact .inr htg

/-! ## The pre-pass invariant -/

/-- **`TgInv2` of scc's list of every `Accepted3a` program whose lowering
succeeds** (`tgOkB2_accepted3a`'s emitter part, before `tgOkB2_of_tgInv2`). -/
theorem tgInv2_accepted3a {cfg : Scc.Config} {p : CoreTerm.Prog} {e : Scc.Lower.A64.Emitted}
    (hp : Scc.Lower.Accepted3a p = true) (he : Scc.Lower.A64.lowerAll? cfg p = .ok e) :
    TgInv2 (· ∈ (Scc.Lower.plainNames p).map Scc.Lower.Names.user)
      (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))) := by
  have hle : Scc.Lower.A64.lowerAll cfg p = e := by simp [Scc.Lower.A64.lowerAll, he]
  have hle : Scc.Lower.A64.lowerAll cfg p = e := by simp [Scc.Lower.A64.lowerAll, he]
  obtain ⟨ws, rt, hws, hrt, hir⟩ := lowerAll_accepted3a_a64 cfg hp he
  rw [hle] at hir ⊢
  obtain ⟨items, sps, hem, hprog⟩ := lowerAll?_prog he
  rw [hir] at hem
  generalize hP : Scc.Lower.Inv.progOf cfg.layout rt (funcs2 p ws) = P at hem
  obtain ⟨areas, rs, -, hmap, hpost⟩ := emitItemsMaps_items hem
  have hg : P.growth = some { grow := Scc.Lower.Names.grow, release := Scc.Lower.Names.stackRelease } := by
    rw [← hP]; rfl
  have hh : P.host = .linux := by rw [← hP]; rfl
  have hfuncs : P.funcs = rt ++ funcs2 p ws := by rw [← hP]; rfl
  obtain ⟨ds, hds, hitems⟩ := emitPost_items hg hh hpost
  generalize hG : ({ grow := Scc.Lower.Names.grow, release := Scc.Lower.Names.stackRelease } : Scc.IR.Growth) = g
    at hitems hg
  have hrs : ∀ r ∈ rs, ∃ x ∈ P.funcs.zipIdx, emitFunc P.abortFn (some g) areas x.2 x.1 = .ok r := by
    intro r hr
    obtain ⟨x, hx, hfx⟩ := mapM_ok_mem hmap r hr
    exact ⟨x, hx, by rw [← hg]; exact hfx⟩
  have hrtlen := rtFuncs_len hrt
  -- every function: a runtime function (no user label) or a user function (a `UserPart`)
  have hfn : ∀ r ∈ rs, (∀ it ∈ r.1, textN it = true) ∧
      PartOk2 (· ∈ (Scc.Lower.plainNames p).map Scc.Lower.Names.user) (directives r.1) ∧
      ∃ L P', directives r.1 = .label L :: P' := by
    intro r hr
    obtain ⟨⟨f, fi⟩, hx, hfx⟩ := hrs r hr
    obtain ⟨r1, r2⟩ := r
    refine ⟨emitFunc_textN hfx, ?_, ?_⟩
    · rw [List.mem_zipIdx_iff_getElem?, hfuncs] at hx
      simp only at hx
      by_cases hfi : fi < rt.length
      · rw [List.getElem?_append_left hfi] at hx
        exact .inl (rtFunc_noWc (rtFuncs_names hrt f (List.mem_of_getElem? hx)) hfx)
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hfi)] at hx
        obtain ⟨⟨n, hn⟩, hcs, hb, hnt⟩ := funcs3_c2A hp hws hx
        refine .inr (userFunc_part2 hcs hb hnt (by rw [hn]; exact wcL_user n) (fun s => ⟨?_, ?_⟩) hfx)
        · exact wcL_local (fnCtx P.abortFn (some g) areas fi f) (n := n) hn s
        · exact local_not_abLabs (cx := fnCtx P.abortFn (some g) areas fi f) (by simp only [fnCtx]; omega) s
    · obtain ⟨P', hP'⟩ := emitFunc_directives hfx
      exact ⟨_, P', hP'⟩
  -- the output's instruction list
  have htext : Out.prog (Out.ofEmitted e) =
      directives (linuxHead P) ++ ((rs.map fun r => directives r.1).flatten ++
        (directives (morestack g) ++ [.label Scc.IR.StackMap.textEndSym])) := by
    show e.prog = _
    rw [hprog, hitems, textDirectives_split ?_ hds]
    · rw [directives_append', directives_append', directives_append', directives_flatMap]
      simp only [List.append_assoc]
      rfl
    · intro it hit
      simp only [List.mem_append, List.mem_cons, List.mem_nil_iff, or_false] at hit
      rcases hit with ((hit | hit) | hit) | rfl
      · exact linuxHead_textN P it hit
      · obtain ⟨r, hr, hit⟩ := List.mem_flatMap.mp hit
        exact (hfn r hr).1 it hit
      · exact morestack_textN g it hit
      · rfl
  rw [htext]
  refine tgInv2_of_parts _ (directives (linuxHead P))
    ((rs.map fun r => directives r.1) ++ [directives (morestack g) ++ [.label Scc.IR.StackMap.textEndSym]])
    (by simp) ?_ ?_ ?_
  · -- the header
    intro i hi L0 hL0 hw hab
    rw [List.getElem?_append_left hi, directives_linuxHead] at hL0
    rw [directives_linuxHead, List.length_cons, List.length_cons, List.length_singleton] at hi
    match i, hi, hL0 with
    | 0, _, hL0 =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Directive.label.injEq] at hL0
      subst hL0
      exact absurd hw (by decide)
    | 1, _, hL0 =>
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq, Directive.label.injEq] at hL0
      subst hL0
      exact absurd hw (by decide)
    | 2, _, hL0 =>
      simp at hL0
  · -- each part
    intro Q hQ
    rw [List.mem_append, List.mem_map, List.mem_singleton] at hQ
    rcases hQ with ⟨r, hr, rfl⟩ | rfl
    · exact (hfn r hr).2.1
    · refine .inl fun L hL => ?_
      rw [List.mem_append, List.mem_singleton, Directive.label.injEq] at hL
      rcases hL with hL | rfl
      · rcases morestack_labels g hL with rfl | rfl <;> decide
      · decide
  · -- each part starts with a label
    intro Q hQ d hd
    rw [List.mem_append, List.mem_map, List.mem_singleton] at hQ
    rcases hQ with ⟨r, hr, rfl⟩ | rfl
    · obtain ⟨L, P', hP'⟩ := (hfn r hr).2.2
      rw [hP'] at hd
      cases hd; rfl
    · have : (directives (morestack g) ++ [Directive.label Scc.IR.StackMap.textEndSym]).head? =
          some (.label Scc.IR.StackMap.morestackSym) := rfl
      rw [this] at hd
      cases hd; rfl

/-! ## The tail callees' names at the post-pass output -/

/-- **The tail callees' names pass `tgtOkB2`** on an output `lowerAllW`
passing `placeOKAt` (`tgOkB2_accepted3a`'s first part, at the `W` code
facts). -/
theorem tgtOkB2_names_W {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
    {p : CoreTerm.Prog} {pr : _root_.Program} (hp : Scc.Lower.Accepted3a p = true)
    (h : placeOKAt pcfg Λ (Out.ofEmitted (lowerAllW cfg p pr)) = true) :
    ∀ T, T ∈ (Scc.Lower.plainNames p).map Scc.Lower.Names.user →
      tgtOkB2 (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (lowerAllW cfg p pr))) T = true := by
  intro T hT
  obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hT
  obtain ⟨j, d, hd, rfl⟩ := plain_compiled3 hp hg
  have hfi := (W.fnCode3OfPMe_spec hp h Λ j d hd).2.2.1
  have hin := (W.fnCode3OfPMe hp h Λ j d hd).hpro
  rw [(W.fnCode3OfPMe hp h Λ j d hd).hfn] at hin
  exact tgtOkB2_of_prologueIn hin (local_not_abLabs hfi "stack_check") (user_not_abLabs d.name)

/-! ## The check after the pass -/

/-- **The branch-target check with gaps on the post-pass list** of an
`Accepted3a` program, from the stages of the lowering and the emitter, the
pass check, and the placement check on the post-pass output. -/
theorem tgOkB2_post3 {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
    {p : CoreTerm.Prog} {ir : Scc.IR.Program} {setup : Bool}
    {items final tits : List Scc.Emit.A64.Item} {sps : List Scc.Emit.A64.Safepoint}
    {tbl : List Kraken.DataImage.Item} (hp : Scc.Lower.Accepted3a p = true)
    (h1 : Scc.Cert.PlaceOK.A64.lowered1 cfg p = some (ir, setup))
    (h2 : Scc.Emit.A64.emitItemsMaps ir = .ok (items, sps))
    (h3 : Scc.Lower.A64.tablesOf ir items cfg.gcWit = .ok (tits, tbl))
    (hc : Scc.Cert.Granule.A64.check final items = true)
    (h : placeOKAt pcfg Λ (Out.ofEmitted (lowerAllW cfg p (Scc.Cert.Granule.A64.textCells final))) = true) :
    tgOkB2 (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (lowerAllW cfg p (Scc.Cert.Granule.A64.textCells final))))
      = true := by
  obtain ⟨em, hem⟩ := lowerAll?_ok_of_stages h1 h2
  have hE := Scc.Cert.Granule.A64.expands_of_check' hc
  rw [← Scc.Cert.Granule.A64.lowerAll_prog h1 h2 h3] at hE
  have hinv := tgInv2_expands hE (tgInv2_accepted3a hp hem)
  refine tgOkB2_of_tgInv2 ?_ (tgtOkB2_names_W hp h)
  show TgInv2 _ (progW cfg p (Scc.Cert.Granule.A64.textCells final))
  rw [progW_ok hem]
  exact hinv

end Spike.Lib.LowerA64

/-- info: 'Spike.Lib.LowerA64.tgInv2_expands' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.tgInv2_expands

/-- info: 'Spike.Lib.LowerA64.tgOkB2_post3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.tgOkB2_post3
