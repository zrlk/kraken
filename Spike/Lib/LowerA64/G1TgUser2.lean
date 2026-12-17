/-
**The branch-target check with gaps on every `Accepted3a` program's
output** (AArch64): scc's code for each user function of an `Accepted3a`
program is a `UserPart2` whose extra targets are its tail callees' names
(`userFunc_part2`, from `term_c3`'s tail case: the arguments' moves, the
frame's release, `b wc_g`); each such name passes `tgtOkB2` from its
compiled block's prologue under the placement check (`tgtOkB2_of_prologueIn`
at `fnCode3OfPMe`), so the output passes `tgOkB2` (`tgOkB2_accepted3a`).

- `term_c3`, `blockItems_c3`, `body_c3`: `G1TgBlock`'s with tail calls;
- `userFunc_part2`: `userFunc_part` with tail calls;
- `tails_of_tailOf3A`, `plain_compiled3`, `funcs3_c2A`, `user_not_abLabs`;
- `tgOkB2_accepted3a`: the check with gaps on the output of every
  `Accepted3a` program passing the placement check.
-/
import Spike.Lib.LowerA64.G1TgOk
import Spike.Lib.LowerA64.G1TgSeg2
import Spike.Lib.LowerA64.FnCode3Me
import Spike.Lib.LowerA64.CorrectC
import Spike.Lib.LowerShapeC2Tails
import Spike.Lib.Src.G1Facts3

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

/-- **A terminator of `lowerC2`'s shape with tail calls**: its code is a
piece ending with an instruction, its direct branches (an `if`'s) to block
labels, a tail call's `b` to its callee's name (`htl`). -/
theorem term_c3 {c : FnCtx} {k : Nat} {t : Scc.IR.Term} (ht : TermC2 t) {Tg : Label → Prop}
    (htl : ∀ g ws, t = .tail g ws → Tg g)
    {code : List Item} (h : c.term k t = .ok code) (hbl : ∀ l L, c.blockLabel l = .ok L → Tg L) :
    PieceD Tg (directives code) ∧ ∀ d, (directives code).getLast? = some d → isIns d = true := by
  cases ht with
  | ret vs => exact term_c2 (.ret vs) (fun _ _ e => by cases e) h hbl
  | br p q tl fl => exact term_c2 (.br p q tl fl) (fun _ _ e => by cases e) h hbl
  | tail g ws hw =>
    have hT := htl _ _ rfl
    simp only [FnCtx.term] at h
    by_cases hlab : labelOk (Scc.Lower.Names.user g) = true
    · by_cases hsw : Scc.IR.StackMap.stackWords argRegs.length ws.length > c.inArea
      · simp [hlab, hsw, bind, Except.bind] at h
      · simp only [hlab, hsw, ite_false, ite_true, bind, Except.bind, pure, Except.pure] at h
        cases h1 : c.callArgs ws c.frame with
        | error e => rw [h1] at h; cases h
        | ok l1 =>
          rw [h1] at h
          simp only [Except.ok.injEq] at h
          subst h
          have hA : PieceD Tg (directives (l1 ++ c.leave)) :=
            PieceD.ofPlain ((callArgs_plain h1).append (leave_plain c)) (by simp [leave_ne c])
          have hjt : TailD Tg (directives [jmp (Scc.Lower.Names.user g)]) := by
            refine ⟨fun d hd => ?_, rfl, fun d hd T hT' => ?_⟩
            · cases hd; rfl
            · simp only [jmp, ins, directives, List.filterMap_cons, List.filterMap_nil, List.mem_cons,
                List.mem_nil_iff, or_false] at hd
              subst hd
              cases hT'
              exact hT
          rw [directives_append']
          refine ⟨hA.append hjt, ?_⟩
          intro d hd
          rw [getLast?_append_of_ne (by simp [jmp, ins, directives])] at hd
          simp only [jmp, ins, directives, List.filterMap_cons, List.filterMap_nil, List.getLast?_singleton,
            Option.some.injEq] at hd
          subst hd; rfl
    · simp [hlab, bind, Except.bind] at h

/-- **A block of `lowerC2`'s shape with tail calls: its code after its label is a piece ending with an
instruction.** -/
theorem blockItems_c3 {c : FnCtx} {k : Nat} {b : Scc.IR.Block} (hb : BlockC2 b) {Tg : Label → Prop}
    (htl : ∀ g ws, b.term = .tail g ws → Tg g) {code : List Item}
    (h : blockItems c k b = .ok code)
    (hovf : (∃ i ∈ b.insts, ∃ d a b, i = .addChk d a b) → Tg (c.local "abort_overflow"))
    (hbl : ∀ l L, c.blockLabel l = .ok L → Tg L) :
    PieceD Tg (directives code) ∧ ∀ d, (directives code).getLast? = some d → isIns d = true := by
  unfold blockItems at h
  obtain ⟨l1, h1, h⟩ := ok_bind h
  obtain ⟨l2, h2, h⟩ := ok_bind h
  ok_fin h
  obtain ⟨hp, hl⟩ := term_c3 hb.2 htl h2 hbl
  rw [directives_append']
  refine ⟨(instsItems_c2 hb.1 h1 hovf).append_piece hp, fun d hd => hl d ?_⟩
  rwa [getLast?_append_of_ne hp.ne] at hd

/-- **The blocks' codes with tail calls form a body** holding every block's
label, its direct branches to the overflow abort (only where a checked `+`
occurs) and to block labels. -/
theorem body_c3 {c : FnCtx} {Tg : Label → Prop}
    (hbl : ∀ l L, c.blockLabel l = .ok L → Tg L) :
    ∀ {k : Nat} {bs : List Scc.IR.Block}, (∀ b ∈ bs, BlockC2 b) → (∀ b ∈ bs, ∀ g ws, b.term = .tail g ws → Tg g) →
    ∀ {bodyL : List (List Item)},
    codesFromN (fun k b => blockCode c k b) blockAdv k bs = .ok bodyL →
    ((∃ b ∈ bs, ∃ i ∈ b.insts, ∃ d a b', i = .addChk d a b') → Tg (c.local "abort_overflow")) →
    BodyD Tg (directives bodyL.flatten) ∧
      ∀ b ∈ bs, ∀ L, c.blockLabel b.label = .ok L → Directive.label L ∈ directives bodyL.flatten
  | _, [], _, _, bodyL, h, _ => by
    simp only [codesFromN, Except.ok.injEq] at h
    subst h
    exact ⟨BodyD.nil, fun b hb => by simp at hb⟩
  | k, b :: bs, hbs, hnt, bodyL, h, hovf => by
    simp only [codesFromN] at h
    obtain ⟨ys, hys, h⟩ := ok_bind h
    obtain ⟨xs, hxs, h⟩ := ok_bind h
    ok_fin h
    obtain ⟨L, body, hL, hbody, rfl⟩ := blockCode_eq hys
    obtain ⟨hp, hl⟩ := blockItems_c3 (hbs b List.mem_cons_self) (hnt b List.mem_cons_self) hbody
      (fun ⟨i, hi, he⟩ => hovf ⟨b, List.mem_cons_self, i, hi, he⟩) hbl
    obtain ⟨ih, ihm⟩ := body_c3 hbl (fun b' hb' => hbs b' (List.mem_cons_of_mem _ hb'))
      (fun b' hb' => hnt b' (List.mem_cons_of_mem _ hb')) hxs
      fun ⟨b', hb', he⟩ => hovf ⟨b', List.mem_cons_of_mem _ hb', he⟩
    rw [List.flatten_cons, directives_append', directives_cons_lbl]
    refine ⟨(BodyD.label L hp hl).append ih, fun b' hb' L' hL' => ?_⟩
    rcases List.mem_cons.mp hb' with rfl | hb'
    · rw [hL] at hL'
      cases hL'
      exact List.mem_append_left _ List.mem_cons_self
    · exact List.mem_append_right _ (ihm b' hb' L' hL')

/-- **A user function's directives with tail calls form a `UserPart2`**: for a
context whose local labels are user labels off the write abort's
(`hloc`) and a name that is no user label (`hname`). -/
theorem userFunc_part2 {abortFn : String} {g : Scc.IR.Growth} {areas : List (Scc.IR.Sym × Nat)} {fi : Nat}
    {f : Scc.IR.Func} (hcs : f.checkStack = true) (hb : ∀ b ∈ f.blocks, BlockC2 b)
    {Tg' : Label → Prop} (hnt : ∀ b ∈ f.blocks, ∀ g ws, b.term = .tail g ws → Tg' g) (hname : wcL f.name = false)
    (hloc : ∀ s, wcL ((fnCtx abortFn (some g) areas fi f).local s) = true ∧
      (fnCtx abortFn (some g) areas fi f).local s ∉ abLabs)
    {items : List Item} {sps : List Safepoint} (h : emitFunc abortFn (some g) areas fi f = .ok (items, sps)) :
    UserPart2 Tg' (directives items) := by
  obtain ⟨params, bodyL, hparams, hbody, rfl⟩ := emitFunc_items h
  generalize hc : fnCtx abortFn (some g) areas fi f = c at hloc hbody ⊢
  have hm : c.maps = true := by rw [← hc]; rfl
  have hblocks : c.blocks = f.blocks.map (·.label) := by rw [← hc]; rfl
  -- the body
  have hbl : ∀ l L, c.blockLabel l = .ok L → (fun T => UTg c f T ∨ Tg' T) L := by
    intro l L hL
    have hmem := blockLabel_mem hL
    rw [hblocks, List.mem_map] at hmem
    obtain ⟨b, hb', rfl⟩ := hmem
    exact .inl (.inr (.inr (.inr ⟨b, hb', hL⟩)))
  obtain ⟨hB, hBm⟩ := body_c3 hbl hb (fun b hb g ws e => .inr (hnt b hb g ws e)) hbody
    fun ⟨b, hb', i, hi, d, a, b', he⟩ => .inl (.inr (.inr (.inl ⟨hasAddChk_of_mem hb' hi he, .inl rfl⟩)))
  -- the stubs
  have hstubs : BodyD (UTg c f) (directives (stubsOf c f abortFn (some g))) ∧
      Directive.label (c.local "stack_grow") ∈ directives (stubsOf c f abortFn (some g)) ∧
      (hasAddChk f = true → Directive.label (c.local "abort_overflow") ∈ directives (stubsOf c f abortFn (some g)) ∧
        Directive.label (c.local "abort_overflow_halt") ∈ directives (stubsOf c f abortFn (some g))) := by
    unfold stubsOf
    rw [hcs, cloneSites_c2 hb]
    simp only [ite_true, Option.isSome_some, List.flatMap_nil, List.append_nil, directives_append']
    obtain ⟨hg, hgm⟩ := growStubOf_body c f
    refine ⟨hg.append ?_, List.mem_append_left _ hgm, fun ha => ?_⟩
    · split
      · exact (abortStubOf_body (by assumption) abortFn).1
      · exact BodyD.nil
    · rw [ha]
      simp only [ite_true]
      obtain ⟨-, h1, h2⟩ := abortStubOf_body (c := c) ha abortFn
      exact ⟨List.mem_append_right _ h1, List.mem_append_right _ h2⟩
  obtain ⟨hA, hAm⟩ := allocOf_body (f := f) hm
  rw [hcs]
  -- the whole
  simp only [List.cons_append, List.nil_append, directives_cons_raw, directives_cons_lbl, directives_append']
  have hP : BodyD (fun T => UTg c f T ∨ Tg' T) (directives (allocOf c true) ++ directives (saveOf c) ++ directives params ++
      directives bodyL.flatten ++ directives (stubsOf c f abortFn (some g))) :=
    ((((BodyD.mono (fun _ h => .inl h) hA).append_plain (saveOf_plain c)).append_plain hparams).append hB).append
      (BodyD.mono (fun _ h => .inl h) hstubs.1)
  refine ⟨f.name, _, rfl, hname, hP.fol, hP.last, fun d hd T hT => ?_⟩
  refine (hP.tgt d hd T hT).elim (fun hT' => ?_) (fun hT' => .inr hT')
  have hin : Directive.label T ∈ directives (allocOf c true) ++ directives (saveOf c) ++ directives params ++
      directives bodyL.flatten ++ directives (stubsOf c f abortFn (some g)) := by
    rcases hT' with rfl | rfl | ⟨ha, rfl | rfl⟩ | ⟨b, hb', hL⟩
    · exact List.mem_append_right _ hstubs.2.1
    · exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ hAm)))
    · exact List.mem_append_right _ (hstubs.2.2 ha).1
    · exact List.mem_append_right _ (hstubs.2.2 ha).2
    · exact List.mem_append_left _ (List.mem_append_right _ (hBm b hb' T hL))
  have hs : ∃ s, T = c.local s := by
    rcases hT' with rfl | rfl | ⟨-, rfl | rfl⟩ | ⟨b, -, hL⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact ⟨_, rfl⟩
    · exact blockLabel_local' hL
  obtain ⟨s, rfl⟩ := hs
  exact .inl ⟨(hloc s).1, (hloc s).2, hin⟩

/-- **A tail call at a point of a `body3` body is to one of its context's
tail names.** -/
theorem tails_of_tailOf3A {cx : Cx3} {g : String} {is : List String} {a : At} {ts : List Ty} :
    ∀ {e : Expr}, TailOf (.tail g is a ts) e →
      ∀ {cs bufs : List (String × Nat)} {scope : List String}, body3 cx cs bufs scope e = true → g ∈ cx.tails := by
  intro e h
  induction h with
  | refl =>
    intro _ _ _ hb
    simp only [body3, Bool.and_eq_true, List.contains_iff_mem] at hb
    exact hb.1.1.1
  | let_ x op _ ih =>
    intro cs bufs scope hb
    cases op with
    | newBuf n τ =>
      simp only [body3, Bool.and_eq_true] at hb
      have h2 := hb.2
      split at h2
      · simp only [Bool.and_eq_true] at h2; exact ih h2.2
      · cases h2
    | xchgAt b i v =>
      cases b <;> cases i <;> simp only [body3, Bool.and_eq_true, Bool.false_eq_true] at hb
      exact ih hb.2
    | call g' is' a' ts' =>
      simp only [body3, Bool.and_eq_true] at hb
      exact ih hb.2
    | _ =>
      first
        | (simp only [body3, Bool.and_eq_true] at hb; exact ih hb.2)
        | (simp [body3] at hb)
  | split a x y _ ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    exact ih hb.2
  | unpack a i x _ ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    exact ih hb.2
  | yes a b no _ ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    exact ih hb.1.2
  | no a b yes _ ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    exact ih hb.2
  | _ => intro cs bufs scope hb; simp [body3] at hb

/-- **A tail callee of an `Accepted3a` program is a compiled block**: each
of `plainNames` is the name of a compiled block (the twin of x86-64's
`user_mem_funcs2`, at the compiled blocks). -/
theorem plain_compiled3 {p : CoreTerm.Prog} (hp : Scc.Lower.Accepted3a p = true) {g : String}
    (hg : g ∈ Scc.Lower.plainNames p) : ∃ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d ∧ d.name = g := by
  obtain ⟨-, hn, hds, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨hx, dg, hdg, -⟩ := Spike.Lib.LowerShape.tail_plain3 hn hds hg
  have hdm := List.mem_of_find?_eq_some hdg
  have hdn : dg.name = g := by simpa using List.find?_some hdg
  have hdc : dg ∈ compiled2 p := by
    refine List.mem_filter.mpr ⟨hdm, ?_⟩
    rw [hdn]
    cases ha : (Scc.Frontend.externs p).any (·.1 == g) with
    | false => rfl
    | true =>
      obtain ⟨x, hxm, hxe⟩ := List.any_eq_true.mp ha
      have := List.find?_eq_none.mp hx x hxm
      rw [hxe] at this
      exact absurd rfl this
  obtain ⟨i, hi, hie⟩ := List.getElem_of_mem hdc
  refine ⟨i, dg, ?_, hdn⟩
  rw [List.getElem?_eq_getElem hi, hie]

/-- **A user function of an `Accepted3a` program** at index `j` of `funcs2`
(`funcs2_c2`'s twin with tail calls): `func2` of a user name,
stack-checked, every block `BlockC2`, its tail calls to the user names of
the program's ordinary blocks. -/
theorem funcs3_c2A {p : CoreTerm.Prog} (hp : Scc.Lower.Accepted3a p = true) {obj : Scc.ObjLayout}
    {ws : List Spike.Lib.LowerNode.Low2}
    (hws : Pairwise2 (LowC2 p obj) (compiled2 p) ws) {j : Nat} {f : Scc.IR.Func} (hj : (funcs2 p ws)[j]? = some f) :
    (∃ n, f.name = Scc.Lower.Names.user n) ∧ f.checkStack = true ∧ (∀ b ∈ f.blocks, BlockC2 b) ∧
      ∀ b ∈ f.blocks, ∀ g ws, b.term = .tail g ws → g ∈ (Scc.Lower.plainNames p).map Scc.Lower.Names.user := by
  unfold funcs2 at hj
  obtain ⟨hlt, hget⟩ := List.getElem?_eq_some_iff.mp hj
  rw [List.getElem_zipWith] at hget
  have hj' : j < (compiled2 p).length := by simp only [List.length_zipWith] at hlt; omega
  obtain ⟨-, -, hlow⟩ := hws.get j hj'
  have hres := lowerC2_resC2 _ _ _ _ _ _ _ hlow
  obtain ⟨cx, hb, -, -, -, htl⟩ := Spike.Lib.LowerNode.body3_of_compiled3 hp (List.getElem_mem hj')
  have hnt := Spike.Lib.LowerShape.lowerC2_tails _ _ _ _ _ _ _ hlow (· ∈ Scc.Lower.plainNames p)
    (fun f' _ _ _ ht => htl ▸ tails_of_tailOf3A ht hb)
  have hQ : ∀ g, (∃ f', g = Scc.Lower.Names.user f' ∧ f' ∈ Scc.Lower.plainNames p) →
      g ∈ (Scc.Lower.plainNames p).map Scc.Lower.Names.user := by
    rintro g ⟨f', rfl, hf'⟩
    exact List.mem_map.mpr ⟨f', hf', rfl⟩
  subst hget
  refine ⟨⟨_, rfl⟩, rfl, fun b hb => ?_, fun b hb g ws e => ?_⟩
  · simp only [func2, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨hres.1, hres.2.1⟩
    · exact hres.2.2 b hb
  · simp only [func2, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hQ g (hnt.1 g ws e)
    · exact hQ g (hnt.2 b hb g ws e)

/-- The write abort's labels do not start `wc_`. -/
theorem abLabs_take3A : abLabs.all (fun a => a.toList.take 3 != "wc_".toList) = true := by decide

/-- **A user name is none of the write abort's labels.** -/
theorem user_not_abLabs (g : String) : Scc.Lower.Names.user g ∉ abLabs := by
  intro hm
  have h := List.all_eq_true.mp abLabs_take3A _ hm
  have e : (Scc.Lower.Names.user g).toList.take 3 = "wc_".toList := by
    simp [Scc.Lower.Names.user, String.toList_append]
  rw [e] at h
  simp at h

/-- **The branch-target check with gaps passes on scc's output of every
`Accepted3a` program passing the placement check** (`tgOkB_accepted2`'s
twin with tail calls): the runtime's functions have no user label, each user
function is a `UserPart2` whose extra targets are its tail callees' names
(`userFunc_part2`, `funcs3_c2A`), and each such name passes `tgtOkB2` from
its compiled block's prologue (`tgtOkB2_of_prologueIn` at `fnCode3OfPMe`). -/
theorem tgOkB2_accepted3a {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
    {p : CoreTerm.Prog} (hp : Scc.Lower.Accepted3a p = true)
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true) :
    tgOkB2 (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))) = true := by
  -- the tail callees' names pass, from their blocks' prologues
  have hNs : ∀ T, T ∈ (Scc.Lower.plainNames p).map Scc.Lower.Names.user →
      tgtOkB2 (Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))) T = true := by
    intro T hT
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hT
    obtain ⟨j, d, hd, rfl⟩ := plain_compiled3 hp hg
    have hfi := (fnCode3OfPMe_spec hp h Λ j d hd).2.2.1
    have hin := (fnCode3OfPMe hp h Λ j d hd).hpro
    rw [(fnCode3OfPMe hp h Λ j d hd).hfn] at hin
    exact tgtOkB2_of_prologueIn hin (local_not_abLabs hfi "stack_check") (user_not_abLabs d.name)
  obtain ⟨e, he⟩ := lowerAll?_ok_of_placeOKC h
  · have hle : Scc.Lower.A64.lowerAll cfg p = e := by simp [Scc.Lower.A64.lowerAll, he]
    have hle : Scc.Lower.A64.lowerAll cfg p = e := by simp [Scc.Lower.A64.lowerAll, he]
    obtain ⟨ws, rt, hws, hrt, hir⟩ := lowerAll_accepted3a_a64 cfg hp he
    rw [hle] at hir hNs ⊢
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
    rw [htext] at hNs ⊢
    apply tgOkB2_of_tgInv2 (Tg := (· ∈ (Scc.Lower.plainNames p).map Scc.Lower.Names.user)) _ hNs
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

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.userFunc_part2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.userFunc_part2

/-- info: 'Spike.Lib.LowerA64.tgOkB2_accepted3a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.tgOkB2_accepted3a
