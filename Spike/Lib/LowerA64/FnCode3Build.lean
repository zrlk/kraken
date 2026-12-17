/-
**Each tail block's code facts from the placement check** (AArch64): the
twin of `Spike/Lib/LowerX64/FnCode3Build.lean`, `FnCode3`
(`Spike/Lib/LowerA64/ProgC3.lean`) for each compiled block of a program
whose lowering has the closed form (`hIR`: the runtime functions then
`funcs2`, each block lowered by `lowerC2`, its tail arm included) and whose
blocks have the walks' facts (`hsrc`), at the layout
`RuntimeLayout.ofPlaceOK h (imms2Of p)`, as `fnCode2_ofPlaceOKR` without
`Accepted2`.

- `fnPh3_ofPlaceOK`: `fnPh2_ofPlaceOK` from `hIR`;
- `fnCode3_ofPlaceOKR`: `fnCode2_ofPlaceOKR` from `hIR` and `hsrc`, the walk
  predicate `TailAt2 p j` (tail calls allowed).
-/
import Spike.Lib.LowerA64.FnCode2Build
import Spike.Lib.LowerA64.ProgC3

namespace Spike.Lib.LowerA64

open CoreLang CoreTerm
open Kraken Kraken.AArch64.Parser
open Spike.Lib Spike.Lib.A64.Flow
open Scc.Emit.A64 Scc.Lower.InvA64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64
open Scc.Cert.Link.A64 (codeOf)
open Scc.Cert.Rt.A64 (blockAt labelGap)
open Scc.Cert.Code1A64 (blocksOk spills hasAddChk ctxOf fnOk1_of_fnCode1Ok fnOk1_facts blocksOk_block)
open Scc.Cert.Ph1A64 (blocksPh blocksPh_blockPh blocksPh_ra fnPh1Ok_parts fnPhF_of_fnPhAll1 fnPhF_facts)
open Spike.Lib.A64Consumer (blkPh)
open Spike.Lib.A64.Rt (RuntimeLayout bareMC)
open Spike.Lib.LowerShape (func2 paramsR BlockC2)
open Spike.Lib.LowerNode (Pairwise2 Low2 LowC2 compiled2 funcs2 lowerAll_accepted2_a64 mem_progOf_funcs2)
open Scc.Cert.Code1A64 (ctxOf hasAddChk)
open Scc.Cert.Rt.A64 (labelGap)
open Spike.Lib.LowerShape (func2 paramsR env2)
open Spike.Lib.LowerNode (Pairwise2 Low2 LowC2 compiled2 funcs2 lowerAll_accepted2_a64 TailAt2 tailAt2_of
  lcx2 lits2 walk2_srcA walk2Facts_ofAccepted2 compiled2_facts fresh_env2)
open Spike.Lib.LowerNode (Walk2Facts lowerEnvs2 ImmIn TailOf EnvTy2 GrpL LocBaseRegAt xchgsB CallLk ofEnv2)

theorem fnPh3_ofPlaceOK {cfg : Scc.Config} {p : Prog}
    (hIR : ∀ e, Scc.Lower.A64.lowerAll? cfg p = .ok e →
      ∃ (ws : List Low2) (rt : List Scc.IR.Func), Pairwise2 (LowC2 p cfg.layout.obj) (compiled2 p) ws ∧
        Scc.Lower.Inv.rtFuncs cfg.arch cfg.layout (Spike.Lib.LowerNode.entry2 p) (Spike.Lib.LowerNode.setupWords2 p)
          (Spike.Lib.LowerNode.setupMask2 p) = .ok rt ∧
        (Scc.Lower.A64.lowerAll cfg p).low.ir = Scc.Lower.Inv.progOf cfg.layout rt (funcs2 p ws))
    {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true)
    (i : CoreTerm.Expr → String → Nat → Option Nat) :
    let o := Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)
    let ir := (Scc.Lower.A64.lowerAll cfg p).low.ir
    let Ly := RuntimeLayout.ofPlaceOK h i
    let ra := Int64.ofBitVec (Ly.lab bareMC.e0 + 4).toBitVec
    ∃ (ws : List Low2) (rt : List Scc.IR.Func),
      Pairwise2 (LowC2 p cfg.layout.obj) (compiled2 p) ws ∧
      ir = Scc.Lower.Inv.progOf cfg.layout rt (funcs2 p ws) ∧
      (∀ l a, codeOf Λ.code.lo o.prog l = some a → Ly.lab l = Int64.ofNat a) ∧
      ∀ (j : Nat) (d : Decl) (w : Low2), (compiled2 p)[j]? = some d → ws[j]? = some w →
        let f := func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r
        let cx := ctxOf ir (rt.length + j) f
        LowC2 p cfg.layout.obj d w ∧ (f, rt.length + j) ∈ ir.funcs.zipIdx ∧
        FrameOk cx ∧ cx.frame ≤ 4095 ∧ cx.frame % 16 = 0 ∧
        ∃ (entry : Label) (ps : List (XReg × Int64)),
          cx.blockLabel "entry" = .ok entry ∧ spills cx f.params = some ps ∧
          prologueIn o.prog f.name (cx.local "stack_check") entry (Int64.ofInt cx.frame)
            (Int64.ofNat Scc.IR.Tcb.stackLimit) (proL cx) ps = true ∧
          blocksOk o.prog cx 0 f.blocks = true ∧
          (∀ ra' : Int64,
            Spike.Lib.A64.PhRec.ph Ly ra'.toBitVec.toNat = Spike.Lib.A64.PhRec.ph Ly ra.toBitVec.toNat →
            blocksPh (Spike.Lib.A64.PhRec.okPc Ly) (Spike.Lib.A64.PhRec.ph Ly) (labC Λ.code.lo o.prog)
              (fun l => (codeOf Λ.code.lo o.prog l).isSome) cx ra' 0 f.blocks = true) ∧
          ProPh (Spike.Lib.A64.PhRec.okPc Ly) (Spike.Lib.A64.PhRec.ph Ly) Ly.lab
            (cx.local "stack_check") (Int64.ofInt cx.frame) (proL cx) ps ∧
          (hasAddChk f = true →
            blockAt o.prog (cx.local "abort_overflow") 0 ovfBlk = true ∧
            blkPh (Spike.Lib.A64.PhRec.okPc Ly) (Spike.Lib.A64.PhRec.ph Ly)
              (fun _ => false) Ly.lab (Ly.lab (cx.local "abort_overflow") + Int64.ofNat (4 * 0)) 0
              A64.Abort.Local.lb = true) := by
  intro o ir Ly ra
  obtain ⟨_, hlow⟩ := lowerAll?_ok_of_placeOK2 h
  obtain ⟨ws, rt, hws, -, hir⟩ := hIR _ hlow
  have hlab := lab_ofPlaceOK h i
  have hc := fnCode1_of_placeOKAt h (lowerAll_place_ir cfg p)
  obtain ⟨hra, hall⟩ := fnPh1Ok_parts (fnPh1_of_placeOKAt h (lowerAll_place_ir cfg p))
  refine ⟨ws, rt, hws, hir, hlab, fun j d w hd hw => ?_⟩
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hd
  obtain ⟨hjw, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  intro f cx
  have hmem : (f, rt.length + j) ∈ ir.funcs.zipIdx := by
    show _ ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx
    rw [hir]
    exact mem_progOf_funcs2 cfg.layout rt hws j hj
  have hc1 := fnOk1_of_fnCode1Ok hc hmem rfl
  have hF := fnPhF_of_fnPhAll1 hall hmem rfl
  obtain ⟨ps, hps⟩ := spills_of_fnOk1 hc1
  obtain ⟨⟨entry, hent, hpro⟩, hle, h16, hbo, hovf, -⟩ := fnOk1_facts hc1 rfl hps
  obtain ⟨-, rsc, rpro, hpp, hbp, hovp⟩ := fnPhF_facts hF hps
  rw [labC_eq hlab hra] at hbp
  have hpr := List.all_eq_true.mp rpro
  refine ⟨hws.get j hj, hmem, fnCtx_frameOk .., hle, h16, entry, ps, hent, hps, hpro, hbo,
    fun ra' h' => blocksPh_ra h' hbp, ?_, ?_⟩
  · apply proPh_of_proPhOk
    simp only [proPhOk, Bool.and_eq_true, beq_iff_eq] at hpp ⊢
    rw [labC_eq hlab rsc] at hpp
    obtain ⟨⟨⟨⟨hd', ld1⟩, ld2⟩, br⟩, frr⟩ := hpp
    have e := fun (blk : List Directive)
        (hsub : ∀ L ∈ blkLabs blk, L ∈ proLabs (Int64.ofInt cx.frame) (proL cx) ps) =>
      (List.all_eq_true.mpr fun L hL => hpr L (hsub L hL) :
        (blkLabs blk).all (fun l => (codeOf Λ.code.lo o.prog l).isSome) = true)
    refine ⟨⟨⟨⟨?_, ld1⟩, ld2⟩, ?_⟩, ?_⟩
    · rw [← blkPh_labC hlab (e _ fun L hL => by simp [proLabs, hL])]; exact hd'
    · rw [← blkPh_labC hlab (e _ fun L hL => by simp [proLabs, hL])]; exact br
    · rw [← blkPh_labC hlab (e _ fun L hL => by simp [proLabs, hL])]; exact frr
  · intro ha
    obtain ⟨rab, rlb, hb⟩ := hovp ha
    rw [labC_eq hlab rab, blkPh_labC hlab rlb, ovfBlk_eq_lb] at hb
    exact ⟨hovf ha, hb⟩

theorem fnCode3_ofPlaceOKR {cfg : Scc.Config} {p : Prog}
    (hIR : ∀ e, Scc.Lower.A64.lowerAll? cfg p = .ok e →
      ∃ (ws : List Low2) (rt : List Scc.IR.Func), Pairwise2 (LowC2 p cfg.layout.obj) (compiled2 p) ws ∧
        Scc.Lower.Inv.rtFuncs cfg.arch cfg.layout (Spike.Lib.LowerNode.entry2 p) (Spike.Lib.LowerNode.setupWords2 p)
          (Spike.Lib.LowerNode.setupMask2 p) = .ok rt ∧
        (Scc.Lower.A64.lowerAll cfg p).low.ir = Scc.Lower.Inv.progOf cfg.layout rt (funcs2 p ws))
    (hsrc : ∀ d ∈ compiled2 p, ∀ w : Low2, LowC2 p cfg.layout.obj d w →
      ((∀ q ∈ lowerEnvs2 (lcx2 p cfg.layout.obj d) (env2 d w.na) 0 d.body,
          ImmIn (Scc.Lower.imms2Of p) (ofEnv2 q.2.1) q.1 ∧ TailOf q.1 d.body ∧ EnvTy2 q ∧ GrpL q.2.1 ∧
            LocBaseRegAt (ofEnv2 q.2.1) q.1) ∧
        Scc.Lower.countsB p [] [] (lits2 d) d.body = true ∧ xchgsB [] [] d.body = true) ∧
      Walk2Facts p cfg.layout.obj d w.na ∧ ∀ q ∈ Scc.Lower.litWalk2 p (lits2 d) d.body, CallLk p q)
    {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true) :
    let o := Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)
    let Ly := RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)
    let ir := (Scc.Lower.A64.lowerAll cfg p).low.ir
    let raM := Int64.ofBitVec (Ly.lab bareMC.e0 + 4).toBitVec
    ∃ (ws : List Low2) (rt : List Scc.IR.Func),
      Pairwise2 (LowC2 p cfg.layout.obj) (compiled2 p) ws ∧
      ir = Scc.Lower.Inv.progOf cfg.layout rt (funcs2 p ws) ∧ rt.length = 18 ∧
      ∀ (j : Nat) (d : Decl) (w : Low2), (compiled2 p)[j]? = some d → ws[j]? = some w →
        ∃ c : FnCode3 Ly.exe Ly.prog Ly.endPc
          (fun ra => Spike.Lib.A64.PhRec.ph Ly (Int64.ofBitVec ra).toBitVec.toNat =
            Spike.Lib.A64.PhRec.ph Ly raM.toBitVec.toNat)
          (fun ra => CdCLE o.prog (Spike.Lib.A64.PhRec.okPc Ly) (Spike.Lib.A64.PhRec.ph Ly) Ly.lab
            (Int64.ofBitVec ra))
          (Scc.Lower.imms2Of p) (TailAt2 p j) d,
          c.lcx = lcx2 p cfg.layout.obj d ∧ c.na = w.na ∧ c.r = w.r ∧
          c.cx = ctxOf ir (rt.length + j) (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r) ∧
          c.Bl = (fun ra => BlC2L o.prog (Spike.Lib.A64.PhRec.okPc Ly) (Spike.Lib.A64.PhRec.ph Ly) Ly.lab c.cx
            (Int64.ofBitVec ra)) ∧
          (hasAddChk (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r) = true →
            Scc.Cert.Rt.A64.blockAt o.prog (c.cx.local "abort_overflow") 0 ovfBlk = true ∧
            Spike.Lib.A64Consumer.blkPh (Spike.Lib.A64.PhRec.okPc Ly) (Spike.Lib.A64.PhRec.ph Ly) (fun _ => false)
              Ly.lab (Ly.lab (c.cx.local "abort_overflow") + Int64.ofNat (4 * 0)) 0 A64.Abort.Local.lb = true) ∧
          ProPh (Spike.Lib.A64.PhRec.okPc Ly) (Spike.Lib.A64.PhRec.ph Ly) Ly.lab
            (c.cx.local "stack_check") (Int64.ofInt c.cx.frame) (proL c.cx) c.ps ∧
          Scc.Cert.Rt.A64.InRun o.prog c.entry 0 ∧ c.entry ∉ Spike.Lib.A64.AllocG.abLabs := by
  intro o Ly ir raM
  obtain ⟨ws, rt, hws, hir, -, H⟩ := fnPh3_ofPlaceOK hIR h (Scc.Lower.imms2Of p)
  have hrt : rt.length = 18 := by
    obtain ⟨_, hlow⟩ := lowerAll?_ok_of_placeOK2 h
    obtain ⟨ws', rt', hws', hrt', hir'⟩ := hIR _ hlow
    have e := congrArg (fun q => q.funcs.length) (hir.symm.trans hir')
    simp only [Scc.Lower.Inv.progOf, List.length_append, funcs2, List.length_zipWith, hws.1, hws'.1,
      Nat.min_self] at e
    rw [← rtFuncs_length hrt']
    omega
  refine ⟨ws, rt, hws, hir, hrt, fun j d w hd hw => ?_⟩
  obtain ⟨hL, -, hfo, hle, h16, entry, ps, hent, hsp, hpro, hbo, hbp, hphP, hovf⟩ := H j d w hd hw
  have hfi : (ctxOf ir (rt.length + j)
      (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r)).fi ≠ 9 ∧
      (ctxOf ir (rt.length + j)
      (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r)).fi ≠ 12 ∧
      (ctxOf ir (rt.length + j)
      (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r)).fi ≠ 16 := by
    have e : (ctxOf ir (rt.length + j)
        (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r)).fi = rt.length + j := rfl
    omega
  have hm : (ctxOf ir (rt.length + j)
      (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r)).maps = true := by
    show (Scc.Lower.A64.lowerAll cfg p).low.ir.growth.isSome = true
    rw [hir]; rfl
  have hI := Spike.Lib.A64.PhRec.instOk_ofPlaceOK h (Scc.Lower.imms2Of p) (rS := Spike.Lib.A64.Rt.rS0 Ly)
  have hgap : ∀ a b n, labelGap o.prog a b n = true → Ly.lab b = Ly.lab a + Int64.ofNat (4 * n) :=
    fun _ _ _ hg => by rw [← hI.labOk]; exact Scc.Cert.Rt.A64.label_labelGap hI.lays hg
  have hs := Spike.Lib.LowerShape.lowerC2_resC2 _ _ _ _ _ _ _ hL.2.2
  have hcd := fun (ra' : Int64) hra =>
    let hc := fnCodeC2LB hm hgap (lab_ofPlaceOK h _) hfi ⟨_, rfl⟩ hs hent hbo (hbp ra' hra)
    And.intro (codeC2_cdCLE (fun _ _ _ h => BlC2L.posOff h) hs.2.1 _ _ _ hc.1).1
      (blocksCodeC2_cdCLE (fun _ _ _ h => BlC2L.posOff h) (fun b hb => (hs.2.2 b hb).2) hc.2)
  have hdc : d ∈ compiled2 p := List.mem_of_getElem? hd
  obtain ⟨⟨hWk, hcnt, hxchg⟩, hF, hcl⟩ := hsrc d hdc w hL
  exact ⟨{
    lcx := lcx2 p cfg.layout.obj d
    Bl := fun ra => BlC2L o.prog (Spike.Lib.A64.PhRec.okPc Ly) (Spike.Lib.A64.PhRec.ph Ly) Ly.lab
      (ctxOf ir (rt.length + j) (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r))
      (Int64.ofBitVec ra)
    cx := ctxOf ir (rt.length + j) (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r)
    fn := Scc.Lower.Names.user d.name
    entry
    kp := Ly.pfx
    env := env2 d w.na
    r := w.r
    ps
    lits := lits2 d
    hf := hfo
    hdv := rfl
    h1 := hle
    h16
    hp := Ly.lays
    hend := rfl
    hfn := rfl
    hpro := hpro
    hps := (paramSpillN_of_spills hfo hle h16 hsp).hps hle
    hfrm := rfl
    hr := hL.2.2
    hfr := fresh_env2 d w.na
    hCd := fun _ _ pc blk hc => cdOf_cdC Ly.lays rfl pc blk hc.1.toCdC
    hcode := fun ra hra => (hcd (Int64.ofBitVec ra) hra).1
    hbl := fun ra hra => (hcd (Int64.ofBitVec ra) hra).2
    hWk := fun q hq =>
      let ⟨h1, h2, h3, h4, h5⟩ := hWk q hq
      ⟨h1, tailAt2_of hd h2, h3, h4, h5⟩
    hlit := hF.2.1
    hretL := hF.2.2
    hcallL := hcl
    hcnt := hcnt
    hxchg := hxchg
    na := w.na
    henv := rfl
    hlits := rfl
    hsp := hsp }, rfl, rfl, rfl, rfl, rfl, hovf, hphP, inRun_entry hm hs hent hbo,
    blockLabel_not_abLabs hfi hent⟩

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.fnPh3_ofPlaceOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.fnPh3_ofPlaceOK

/-- info: 'Spike.Lib.LowerA64.fnCode3_ofPlaceOKR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.fnCode3_ofPlaceOKR
