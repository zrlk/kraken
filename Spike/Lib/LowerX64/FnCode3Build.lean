/-
**Each tail block's code facts from the placement check** (x86-64):
`FnCode3` (`Spike/Lib/LowerX64/ProgC3.lean`) for each compiled block of a
program whose lowering has the closed form (`hIR`: the IR is the runtime
functions then `funcs2`, each block lowered by `lowerC2`, its tail arm
included) and whose blocks have the walks' facts (`hsrc`), at the layout
`RuntimeLayout.ofPlaceOK h (imms2Of p)`, as `fnCode2_ofPlaceOKR` without
`Accepted2` (the fragment's checks give `hIR` and `hsrc`).

- `fnPh3_ofPlaceOK`: `fnPh2_ofPlaceOK` from `hIR`;
- `fnCode3_ofPlaceOKR`: `fnCode2_ofPlaceOKR` from `hIR` and `hsrc`, the walk
  predicate `TailAt2 p j` (tail calls allowed).
-/
import Spike.Lib.LowerX64.FnCode2Build
import Spike.Lib.LowerX64.ProgC3

namespace Spike.Lib.LowerX64

open CoreLang CoreTerm
open Kraken Kraken.Promising Kraken.Promising.X64
open Scc.Lower.InvX64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.X64
open Scc.Emit.X64 (Frame labelOf)
open Scc.Cert.Code1X64 (blocksOk spills hasAddChk chkL starts fnOk1_of_fnCode1Ok fnOk1_facts)
open Scc.Cert.Ph1X64 (blocksPh blocksPh_ra fnPh1Ok_parts fnPhF_of_fnPhAll1 fnPhF_facts)
open Spike.Lib.X64.Flow (prologueIn)
open Spike.Lib.X64.Rt (RuntimeLayout)
open Spike.Lib.X64Consumer (blkPh)
open Scc.Sem.X64 (codeLabel)
open Spike.Lib.LowerShape (func2 paramsR BlockC2)
open Scc.Cert.Rt.X64 (labelGap)
open Scc.Cert.Ph1X64 (blocksPh_blockPh)
open Scc.Cert.Code1X64 (blocksOk_block)
open Spike.Lib.LowerNode (Pairwise2 Low2 LowC2 compiled2 funcs2 lowerAll_accepted2_x64 mem_progOf_funcs2)
open Scc.Emit.X64 (labelOf)
open Scc.Cert.Code1X64 (hasAddChk)
open Spike.Lib.LowerShape (func2 paramsR env2)
open Spike.Lib.LowerNode (Pairwise2 Low2 LowC2 compiled2 funcs2 TailAt2 tailAt2_of
  lcx2 lits2 walk2_srcA walk2Facts_ofAccepted2 fresh_env2)
open Spike.Lib.LowerNode (Walk2Facts lowerEnvs2 ImmIn TailOf EnvTy2 GrpL LocBaseRegAt xchgsB CallLk ofEnv2)

theorem fnPh3_ofPlaceOK {cfg : Scc.Config} {p : Prog}
    (hIR : ∀ e, Scc.Lower.X64.lowerAll? cfg p = .ok e →
      ∃ (ws : List Low2) (rt : List Scc.IR.Func), Pairwise2 (LowC2 p cfg.layout.obj) (compiled2 p) ws ∧
        (Scc.Lower.X64.lowerAll cfg p).low.ir = Scc.Lower.Inv.progOf cfg.layout rt (funcs2 p ws))
    {sizes : List Nat} {labelOffs : List (String × Nat)}
    {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true)
    (i : CoreTerm.Expr → String → Nat → Option Nat) :
    let o := Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs
    let ir := (Scc.Lower.X64.lowerAll cfg p).low.ir
    let L := RuntimeLayout.ofPlaceOK h i
    let okPc := Spike.Lib.X64.PhRec.okPc L
    let ph := Spike.Lib.X64.PhRec.ph L
    ∃ (ws : List Low2) (rt : List Scc.IR.Func),
      Pairwise2 (LowC2 p cfg.layout.obj) (compiled2 p) ws ∧
      ir = Scc.Lower.Inv.progOf cfg.layout rt (funcs2 p ws) ∧
      (∀ l a, codeLabel Λ.code.lo o.prog l = some a → L.lab l = Int64.ofNat a) ∧
      ∀ (j : Nat) (d : Decl) (w : Low2), (compiled2 p)[j]? = some d → ws[j]? = some w →
        let f := func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r
        let fr := frOf ir f
        LowC2 p cfg.layout.obj d w ∧ (f, rt.length + j) ∈ ir.funcs.zipIdx ∧
        ∃ (n zl zf z1 z2 zs : Nat) (zps : List Nat) (ps : List (Reg64 × Int64 × Nat)),
          (f, n) ∈ starts ir 0 ir.funcs ∧
          FrameOk fr ∧ fr.size < 2 ^ 31 ∧ fr.size % 16 = 0 ∧
          sizesAt o.prog (chkL f) 0 (5 + f.params.length) = zl :: zf :: z1 :: z2 :: zs :: zps ∧
          spills fr f.params zps = some ps ∧
          prologueIn o.prog f.name (chkL f) (labelOf f.name "entry") (Int64.ofInt fr.size)
            (Int64.ofNat Scc.IR.Tcb.stackLimit) (proL fr) zl zf z1 z2 zs ps = true ∧
          blocksOk o.prog fr n (f.blocks.zip (Scc.IR.StackMap.callMaps f)) = true ∧
          (∀ ra' : Int64, ph ra'.toBitVec.toNat = ph (L.lab raL).toBitVec.toNat →
            blocksPh okPc ph (labC Λ.code.lo o.prog) (fun l => (codeLabel Λ.code.lo o.prog l).isSome)
              o.prog fr ra' n (f.blocks.zip (Scc.IR.StackMap.callMaps f)) = true) ∧
          ProPh okPc ph L.lab f.name (labelOf fr.fn "chk") (Int64.ofInt fr.size) (proL fr)
            zl zf z1 z2 zs ps ∧
          (hasAddChk f = true →
            Scc.Cert.Rt.X64.blockAtB o.prog (ovfL fr) 0 ovfBlk = true ∧
            blkPh okPc ph (fun _ => false) L.lab (L.lab (ovfL fr) + Int64.ofNat 0) 0
              Spike.Lib.X64.Abort.Local.lb = true) := by
  intro o ir L okPc ph
  obtain ⟨_, hlow⟩ := lowerAll?_ok_of_placeOK2 h
  obtain ⟨ws, rt, hws, hir⟩ := hIR _ hlow
  have hlab : ∀ l a, codeLabel Λ.code.lo o.prog l = some a → L.lab l = Int64.ofNat a :=
    Spike.Lib.X64.Rt.PhRecOf.hlab_ofPlaceOK h i
  have hirP := lowerAll_place_ir cfg p sizes labelOffs
  have hc := fnCode1_of_placeOKAt h hirP
  obtain ⟨hra, hall⟩ := fnPh1Ok_parts (fnPh1_of_placeOKAt h hirP)
  refine ⟨ws, rt, hws, hir, hlab, fun j d w hd hw => ?_⟩
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hd
  obtain ⟨hjw, rfl⟩ := List.getElem?_eq_some_iff.mp hw
  intro f fr
  have hmem : (f, rt.length + j) ∈ ir.funcs.zipIdx := by
    show _ ∈ (Scc.Lower.X64.lowerAll cfg p).low.ir.funcs.zipIdx
    rw [hir]
    exact mem_progOf_funcs2 cfg.layout rt hws j hj
  have hmemF : f ∈ ir.funcs := by
    rw [List.mem_zipIdx_iff_getElem?] at hmem
    exact List.mem_of_getElem? hmem
  obtain ⟨n, hn⟩ := mem_starts ir 0 hmemF
  have hc1 := fnOk1_of_fnCode1Ok hc hn rfl
  obtain ⟨zl, zf, z1, z2, zs, zps, ps, hz, hps⟩ := fnOk1_sizes hc1
  obtain ⟨-, hpro, hlt, h16, hbo, hovf, -⟩ := fnOk1_facts hc1 rfl hz hps
  have hF := fnPhF_of_fnPhAll1 hall hn rfl
  obtain ⟨rfn, rsc, rpro, hpp, hbp, hovp⟩ := fnPhF_facts hF hz hps
  rw [labC_eq hlab hra] at hbp
  have hpr := List.all_eq_true.mp rpro
  have e := fun (blk : List (Directive × Nat))
      (hsub : ∀ L ∈ blkLabs blk, L ∈ proLabs (Int64.ofInt fr.size) (proL fr) zl z1 z2 zs ps) =>
    (List.all_eq_true.mpr fun L hL => hpr L (hsub L hL) :
      (blkLabs blk).all (fun l => (codeLabel Λ.code.lo o.prog l).isSome) = true)
  refine ⟨hws.get j hj, hmem, n, zl, zf, z1, z2, zs, zps, ps, hn, ⟨_, _, rfl, rfl⟩, hlt, h16, hz, hps,
    hpro, hbo, fun ra' h' => blocksPh_ra h' hbp, ?_, ?_⟩
  · apply proPh_of_proPhOk
    simp only [proPhOk, Bool.and_eq_true, beq_iff_eq] at hpp ⊢
    rw [labC_eq hlab rfn, labC_eq hlab rsc] at hpp
    obtain ⟨⟨⟨⟨⟨hd', lea⟩, ld1⟩, ld2⟩, cmp⟩, frr⟩ := hpp
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ld1⟩, ld2⟩, ?_⟩, ?_⟩
    · rw [← blkPh_labC hlab (e _ fun L hL => by simp [proLabs, hL])]; exact hd'
    · rw [← blkPh_labC hlab (e _ fun L hL => by simp [proLabs, hL])]; exact lea
    · rw [← blkPh_labC hlab (e _ fun L hL => by simp [proLabs, hL])]; exact cmp
    · rw [← blkPh_labC hlab (e _ fun L hL => by simp [proLabs, hL])]; exact frr
  · intro ha
    obtain ⟨rab, rlb, hb⟩ := hovp ha
    rw [labC_eq hlab rab, blkPh_labC hlab rlb, ovfBlk_eq_lb] at hb
    exact ⟨(hovf ha).2, hb⟩

theorem fnCode3_ofPlaceOKR {cfg : Scc.Config} {p : Prog}
    (hIR : ∀ e, Scc.Lower.X64.lowerAll? cfg p = .ok e →
      ∃ (ws : List Low2) (rt : List Scc.IR.Func), Pairwise2 (LowC2 p cfg.layout.obj) (compiled2 p) ws ∧
        (Scc.Lower.X64.lowerAll cfg p).low.ir = Scc.Lower.Inv.progOf cfg.layout rt (funcs2 p ws))
    (hsrc : ∀ d ∈ compiled2 p, ∀ w : Low2, LowC2 p cfg.layout.obj d w →
      ((∀ q ∈ lowerEnvs2 (lcx2 p cfg.layout.obj d) (env2 d w.na) 0 d.body,
          ImmIn (Scc.Lower.imms2Of p) (ofEnv2 q.2.1) q.1 ∧ TailOf q.1 d.body ∧ EnvTy2 q ∧ GrpL q.2.1 ∧
            LocBaseRegAt (ofEnv2 q.2.1) q.1) ∧
        Scc.Lower.countsB p [] [] (lits2 d) d.body = true ∧ xchgsB [] [] d.body = true) ∧
      Walk2Facts p cfg.layout.obj d w.na ∧ ∀ q ∈ Scc.Lower.litWalk2 p (lits2 d) d.body, CallLk p q)
    {sizes : List Nat} {labelOffs : List (String × Nat)} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
    (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true) :
    let o := Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs
    let Ly := RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)
    let ir := (Scc.Lower.X64.lowerAll cfg p).low.ir
    ∃ (ws : List Low2) (rt : List Scc.IR.Func),
      Pairwise2 (LowC2 p cfg.layout.obj) (compiled2 p) ws ∧
      ir = Scc.Lower.Inv.progOf cfg.layout rt (funcs2 p ws) ∧
      ∀ (j : Nat) (d : Decl) (w : Low2), (compiled2 p)[j]? = some d → ws[j]? = some w →
        ∃ c : FnCode3 Ly.exe Ly.prog Ly.endPc
          (fun ra => Spike.Lib.X64.PhRec.ph Ly (Int64.ofBitVec ra).toBitVec.toNat =
            Spike.Lib.X64.PhRec.ph Ly (Ly.lab raL).toBitVec.toNat)
          (fun ra => CdCLE o.prog (Spike.Lib.X64.PhRec.okPc Ly) (Spike.Lib.X64.PhRec.ph Ly) Ly.lab
            (Int64.ofBitVec ra))
          (Scc.Lower.imms2Of p) (TailAt2 p j) d,
          c.lcx = lcx2 p cfg.layout.obj d ∧ c.na = w.na ∧ c.r = w.r ∧
          c.fr = frOf ir (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r) ∧
          c.Bl = (fun ra => BlC2L o.prog (Spike.Lib.X64.PhRec.okPc Ly) (Spike.Lib.X64.PhRec.ph Ly) Ly.lab c.fr
            (Int64.ofBitVec ra)) ∧
          (hasAddChk (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r) = true →
            Scc.Cert.Rt.X64.blockAtB o.prog (ovfL c.fr) 0 ovfBlk = true ∧
            Spike.Lib.X64Consumer.blkPh (Spike.Lib.X64.PhRec.okPc Ly) (Spike.Lib.X64.PhRec.ph Ly) (fun _ => false)
              Ly.lab (Ly.lab (ovfL c.fr) + Int64.ofNat 0) 0 Spike.Lib.X64.Abort.Local.lb = true) ∧
          ProPh (Spike.Lib.X64.PhRec.okPc Ly) (Spike.Lib.X64.PhRec.ph Ly) Ly.lab c.fn
            (labelOf c.fr.fn "chk") (Int64.ofInt c.fr.size) (proL c.fr) c.zl c.zf c.z1 c.z2 c.zs c.ps ∧
          c.entry = labelOf (Scc.Lower.Names.user d.name) "entry" ∧
          Scc.Cert.Rt.X64.InRunB o.prog c.entry 0 := by
  intro o Ly ir
  obtain ⟨ws, rt, hws, hir, -, H⟩ := fnPh3_ofPlaceOK hIR h (Scc.Lower.imms2Of p)
  refine ⟨ws, rt, hws, hir, fun j d w hd hw => ?_⟩
  obtain ⟨hL, -, n, zl, zf, z1, z2, zs, zps, ps, -, hfo, hlt, h16, -, hsp, hpro, hbo, hbp, hphP, hovf⟩ :=
    H j d w hd hw
  have hs := Spike.Lib.LowerShape.lowerC2_resC2 _ _ _ _ _ _ _ hL.2.2
  have hm : (frOf ir (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r)).maps = true := by
    show (Scc.Lower.X64.lowerAll cfg p).low.ir.growth.isSome = true
    rw [hir]; rfl
  have hfn : (frOf ir (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r)).fn =
      Scc.Lower.Names.user d.name := rfl
  have hin : Scc.Cert.Rt.X64.InRunB o.prog (labelOf (Scc.Lower.Names.user d.name) "entry") 0 := by
    rw [← hfn]; exact inRunB_entry hm hs hbo
  have hcd := fun (ra' : Int64) hra =>
    let hc := (fnCodeC2LB_of_fnPh2 h (Scc.Lower.imms2Of p) hir hL hbo (hbp ra' hra)).2
    And.intro (codeC2_cdCLE (fun _ _ _ _ h => BlC2L.posOff h) hs.2.1 _ _ _ hc.1).1
      (blocksCodeC2_cdCLE (fun _ _ _ _ h => BlC2L.posOff h) (fun b hb => (hs.2.2 b hb).2) hc.2)
  have hdc : d ∈ compiled2 p := List.mem_of_getElem? hd
  obtain ⟨⟨hWk, hcnt, hxchg⟩, hF, hcl⟩ := hsrc d hdc w hL
  exact ⟨{
    lcx := lcx2 p cfg.layout.obj d
    Bl := fun ra => BlC2L o.prog (Spike.Lib.X64.PhRec.okPc Ly) (Spike.Lib.X64.PhRec.ph Ly) Ly.lab
      (frOf ir (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r)) (Int64.ofBitVec ra)
    fr := frOf ir (func2 (Scc.Lower.Names.user d.name) (paramsR d w.na) w.sc w.hp w.r)
    fn := Scc.Lower.Names.user d.name
    entry := labelOf (Scc.Lower.Names.user d.name) "entry"
    zl, zf, z1, z2, zs
    kp := Ly.pfx
    env := env2 d w.na
    r := w.r
    kk := n
    ps
    lits := lits2 d
    hf := hfo
    hdv := rfl
    h1 := Nat.le_of_lt hlt
    h16
    hp := Ly.lays
    hend := rfl
    hfn := rfl
    hpro := hpro
    hps := (paramSpillN_of_spills hfo (Nat.le_of_lt hlt) hsp).hps hlt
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
    hsp := ⟨zps, hsp⟩ }, rfl, rfl, rfl, rfl, rfl, hovf, hphP, rfl, hin⟩

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.fnPh3_ofPlaceOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.fnPh3_ofPlaceOK

/-- info: 'Spike.Lib.LowerX64.fnCode3_ofPlaceOKR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.fnCode3_ofPlaceOKR
