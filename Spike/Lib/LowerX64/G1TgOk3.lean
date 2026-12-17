/-
**The branch-target check on scc's x86-64 output of every `Accepted3a`
program** (x86-64; the twin of `Spike/Lib/LowerX64/G1TgOk.lean`):
`TgOkB3Stmt`. A tail call jumps to its callee's name `wc_g`, a user name
(`UsrN`) placed only by the callee's `emitFunc` and followed there by its
`push`: neither the header, the runtime's functions (`scc_rt_` names and
labels local to them) nor the tail (reserved names) places a user name, by
the emitter's naming, so every occurrence of `wc_g` is followed by a
non-label (`tgInv3_of_parts`).

- `not_usrN_rt`, `not_usrN_loc`, `rtFunc_noUW`, `runtimeData_noUW`: the
  runtime's names are neither user labels nor user names;
- `user_mem_funcs2`: an ordinary block's compiled function;
- `tgOkB_accepted3a`: `TgOkB3Stmt`;
- `closed3InW_atT`: `closed3InW_at` with the check discharged.
-/
import Spike.Lib.LowerX64.G1TgOk
import Spike.Lib.LowerX64.G1TgEmit3
import Spike.Lib.LowerX64.G1TgUser3
import Spike.Lib.LowerX64.G1Closed3

namespace Spike.Lib.LowerX64

open Kraken
open Scc.Emit.X64
open CoreLang CoreTerm
open Spike.Lib.LowerNode (Pairwise2 LowC2 compiled2 funcs2)
open Scc.Lower (plainNames Accepted3a)

/-! ## The runtime's names -/

/-- A `scc_rt_` name is no user name. -/
theorem not_usrN_rt (x : String) : ¬ UsrN ("scc_rt_" ++ x) := by
  unfold UsrN
  simp only [String.toList_append]
  intro h
  have := congrArg (·.head?) h
  simp at this

/-- A `.L` label is no user name. -/
theorem not_usrN_loc (t : String) : ¬ UsrN (".L" ++ t) := by
  unfold UsrN
  simp only [String.toList_append]
  intro h
  have := congrArg (·.head?) h
  simp at this

/-- **A runtime function's code places neither a user label nor a user
name.** -/
theorem rtFunc_noUW {arch lay e sw m} {rt : List Scc.IR.Func}
    (hrt : Scc.Lower.Inv.rtFuncs arch lay e sw m = .ok rt) {f : Scc.IR.Func} (hf : f ∈ rt)
    {p : Scc.IR.Program} {areas : List (Scc.IR.Sym × Nat)} {n : Nat} {r : List Item × Nat × List Map}
    (h : emitFuncAt p areas f n = .ok r) : NoUW (dOf r.1) := by
  intro L hL
  refine ⟨rtFunc_noWcL hrt hf h L hL, ?_⟩
  obtain ⟨⟨x, hx⟩, hi⟩ := Spike.Lib.RtLabs.rtFuncs_names hrt f hf
  rcases emitFuncAt_labs h L hL with ⟨t, rfl⟩ | rfl | ⟨b, hb, i, hi', hl⟩
  · rw [String.append_assoc]; exact not_usrN_loc _
  · rw [hx]; exact not_usrN_rt x
  · obtain ⟨y, rfl⟩ := hi b hb i hi' L hl
    exact not_usrN_rt y

/-- **The runtime's data names are neither user labels nor user names.** -/
theorem runtimeData_noUW (lay : Scc.Layout) : ∀ d ∈ Scc.Lower.Runtime.data lay, NUW d.name := by
  intro d hd
  refine ⟨runtimeData_noWcL lay d hd, ?_⟩
  simp only [Scc.Lower.Runtime.data, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_map] at hd
  rcases hd with (rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl) | ⟨k, -, rfl⟩
  all_goals dsimp only
  all_goals first
    | decide
    | (rw [show Scc.Lower.Names.abortMsg k = "scc_rt_" ++ ("msg" ++ toString k.code) by
        simp only [Scc.Lower.Names.abortMsg]; rfl]
       exact not_usrN_rt _)

/-! ## The ordinary blocks' functions -/

/-- **An ordinary block of an `Accepted3a` program has a compiled function**
named its user name. -/
theorem user_mem_funcs2 {p : Prog} (hp : Accepted3a p = true) {ws : List Spike.Lib.LowerNode.Low2}
    {P : Decl → Spike.Lib.LowerNode.Low2 → Prop} (hws : Pairwise2 P (compiled2 p) ws) {g : String}
    (hg : g ∈ plainNames p) : ∃ f ∈ funcs2 p ws, f.name = Scc.Lower.Names.user g := by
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
  have hiw : i < ws.length := hws.1 ▸ hi
  have hz : ((compiled2 p)[i], ws[i]) ∈ (compiled2 p).zip ws := by
    have hl : i < ((compiled2 p).zip ws).length := by simp only [List.length_zip]; omega
    simpa using List.getElem_mem hl
  refine ⟨Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user (compiled2 p)[i].name)
    (Spike.Lib.LowerShape.paramsR (compiled2 p)[i] ws[i].na) ws[i].sc ws[i].hp ws[i].r, ?_, ?_⟩
  · unfold funcs2
    rw [← List.map_uncurry_zip_eq_zipWith]
    exact List.mem_map.mpr ⟨_, hz, rfl⟩
  · show Scc.Lower.Names.user ((compiled2 p)[i]).name = _
    rw [hie, hdn]

/-- **Each function's name is a label of its `emitFuncs` result.** -/
theorem emitFuncs_mem_label {P : Scc.IR.Program} {areas} {fs : List Scc.IR.Func} {n : Nat} {rs}
    (h : emitFuncs P areas fs n = .ok rs) {f : Scc.IR.Func} (hf : f ∈ fs) :
    ∃ r ∈ rs, Directive.label f.name ∈ dOf r.1 := by
  obtain ⟨hl, hall⟩ := emitFuncs_labels h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hf
  exact ⟨rs[i]'(hl ▸ hi), List.getElem_mem _, List.mem_filterMap.mpr ⟨_, (hall i hi).2, rfl⟩⟩

/-! ## The check -/

/-- **The branch-target check passes on scc's x86-64 output of every
`Accepted3a` program**, at every configuration, assembled size table and
label offset table (`TgOkB3Stmt`). -/
theorem tgOkB_accepted3a : TgOkB3Stmt := by
  intro cfg p sizes labelOffs hp
  show tgOkB (Scc.Cert.PlaceOK.X64.cellsOfEmitted (Scc.Lower.X64.lowerAll cfg p) sizes) = true
  by_cases hne : Scc.Cert.PlaceOK.X64.cellsOfEmitted (Scc.Lower.X64.lowerAll cfg p) sizes = []
  · rw [hne]; rfl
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
    apply tgOkB_of_tgInv3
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

section closed
open CoreLang CoreTerm
open Kraken.Promising Kraken.Promising.X64
open Scc.Sem Scc.Sem.X64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.X64

/-- **`In2XW` at every `Accepted3a` instance**, the branch-target check
discharged (`closed3InW_at` at `tgOkB_accepted3a`). -/
theorem closed3InW_atT (cfg : Scc.Config) (hobj : Scc.Obj.nShift cfg.layout.obj < 22) :
    ∀ (pcfg : Scc.Cert.PlaceOK.Config) (p : Prog) (sizes : List Nat) (labelOffs : List (String × Nat))
    (Λ : Scc.Sem.Layout), Scc.Lower.Accepted3a p = true →
    Scc.Lower.mainRetOk p = true →
    CfgNeedOk pcfg = true → ∀ (E : Entry), E.Ok (lay2 Λ p) →
    ∀ h' : Scc.Cert.PlaceOK.X64.placeOKAt pcfg (lay2 Λ p)
      (Scc.Cert.PlaceOK.X64.Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true,
    In2XW h' E :=
  closed3InW_at tgOkB_accepted3a cfg hobj

end closed

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.tgOkB_accepted3a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.tgOkB_accepted3a

/-- info: 'Spike.Lib.LowerX64.closed3InW_atT' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.closed3InW_atT
