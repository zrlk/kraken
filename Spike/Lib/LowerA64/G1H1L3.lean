/-
**The setup block's landings' `H1InAW` for an `Accepted3a` program, at a
code facts family** (AArch64): `Spike/Lib/LowerA64/G1H1.lean` at a family
`Fm` of `FnCode3` code facts, the landings `ElGF h Fm (toC2 ∘ Fm)`
(`rodata_noTail3`), the aborts `AbGLF`.

- `h1InW3_ofSetupL`: `h1InAW_ofSetupL` at `Fm`.
-/
import Spike.Lib.LowerA64.G1H1
import Spike.Lib.LowerA64.G1H1Res3
import Spike.Lib.Src.G1NewBufK3
import Spike.Test.A64Hello1HAWF

namespace Spike.Lib.LowerA64

set_option autoImplicit false

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Scc.Sem Scc.Sem.A64 Scc.Cert.WideA64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64
open Spike.Lib (Region)
open Spike.Lib.Consumer1 Spike.Lib.A64Consumer Spike.Lib.A64ConsumerS Spike.Lib.A64ConsumerA
open Spike.Lib.A64.Flow
open Spike.Lib.A64.Flow.Ret0
open Spike.Lib.A64.Rt (rS0 rtF)
open Spike.Lib.LowerNode (compiled2 imms2Me TailAt2 rodata_noTail3)
open Spike.Lib.AllocReach (Reach IN)

section H1L3

variable {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout} {p : Prog}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true)

set_option hygiene false in
/-- The runtime's layout of the output at the theorem's immediates. -/
local notation "Ly" => Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (imms2Me Λ p)

set_option hygiene false in
/-- The runtime's layout of the output at the compiler's immediates. -/
local notation "LY0" => Spike.Lib.A64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)

set_option hygiene false in
/-- The output's code. -/
local notation "OP" => Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))

set_option hygiene false in
/-- The allocator's arena of the output. -/
local notation "Ar" => Spike.Lib.A64.Rt.arOf (lay2 Λ p)

set_option hygiene false in
/-- The start's frame condition: the private memory loading no runtime word and `rtF`. -/
local notation "WNF" => fun m => Spike.Lib.DmemPriv.WordsNone (Ly).Λ (MachineData.dmem m) ∧ rtF (Ly) m

set_option hygiene false in
/-- **`W2` at the record** at a placement `L`, `ls`, over `IN … J`, at the write tail `fun _ => True`. -/
local notation "W2T" J:max L:max ls:max =>
  fun s c fs => W2 (lay2 Λ p) (Spike.Lib.A64.PhRec.μ (Ly)) p Spike.Lib.LowerNode.IsNum (G2 h p)
    (Spike.Lib.A64.PhRec.own (Ly)) (rS0 (Ly)) (Spike.Lib.A64.PhRec.Tk (Ly)) (Ar)
    (IN (Ar) (fun _ => none) (fun _ => 0) J) (fun _ => True) (Spike.Lib.A64.WriteAb.Ab (Ly).lab) L ls s c fs

set_option hygiene false in
/-- **The rows' memory side at the record** at the nodes' abort `ab2`. -/
local notation "MSR" J:max L:max ls:max =>
  msOfAX (lay2 Λ p) (Spike.Lib.A64.PhRec.μ (Ly)) p Spike.Lib.LowerNode.IsNum (G2 h p)
    (fun s _ => Spike.Lib.A64.PhRec.own (Ly) s) (Ar) (IN (Ar) (fun _ => none) (fun _ => 0) J)
    (ab2 p (Ly).lab) L ls

set_option hygiene false in
/-- The take's outside moves. -/
local notation "KT" => TakeK ((Ly).lab StackTake.siteL) (rS0 (Ly))

set_option hygiene false in
/-- The setup block's `FnCode2` (`rodata_noTail3`). -/
local notation "FCRr" => fun j d hd hn => FnCode3.toC2 (Fm j d hd) (rodata_noTail3 hp hd hn hty)

set_option hygiene false in
/-- The program facts. -/
local notation "HS" => Spike.Lib.LowerNode.SFacts.ofAcc3a hp

set_option hygiene false in
/-- The extended placement's labels. -/
local notation "LU" => Spike.Lib.AllocReach.upd L l b

set_option hygiene false in
/-- The extended placement's sizes. -/
local notation "LN" => Spike.Lib.AllocReach.updN ls l n

/-- **`h1InAW_ofSetupL` for `Accepted3a` at a code facts family `Fm`**: the
setup block's landings' `H1InAW` at `ElGF h Fm (toC2 ∘ Fm)`, from `main`'s call
at every reachable placement (`HM`) and the calls' facts at every family
(`HF`): each landing's segment by `landStk_segH3` at the aborts `AbGLF` at
the extended placement and no walk restriction (the setup block has no tail
call, `rodata_noTail3`; the allocations' `W2` by `hAW_CxOkHF`; the
resumption by `resumeLU3_ofCxOkHF`; the bottom keys' exits by
`exitStk_ofBotHLF`). -/
theorem h1InW3_ofSetupL (hp : Scc.Lower.Accepted3a p = true) (hFW : CallC2FW) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc
        (fun ra => Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
          Spike.Lib.A64.PhRec.ph LY0 (Int64.ofBitVec ((LY0).lab Spike.Lib.A64.Rt.bareMC.e0 + 4).toBitVec).toBitVec.toNat)
        (fun ra => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
          (Int64.ofBitVec ra)) (imms2Me Λ p) (TailAt2 p j) d)
    (hlcx : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).lcx = Spike.Lib.LowerNode.lcx2 p cfg.layout.obj d)
    (hBl : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).Bl = fun ra => BlC2L OP (Spike.Lib.A64.PhRec.okPc LY0) (Spike.Lib.A64.PhRec.ph LY0) (LY0).lab
        (Fm j d hd).cx (Int64.ofBitVec ra))
    (hpro : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d), ProOK3 LY0 (Fm j d hd))
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ (w : Spike.Lib.LowerNode.Low2) (fi : Nat), Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧
        (Fm j d hd).na = w.na ∧
        (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx ∧
        (Fm j d hd).cx = Scc.Cert.Code1A64.ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    (hown : OwnRoomF h Fm) (hrc : CalleeRoomF h Fm) (hlc : CalleeLimF h Fm)
    (hpc : ProCallLF h Fm) (hwc : WCallLF h Fm) (hlb : LaneBufLF h Fm) (hpr : PrintLF h Fm)
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty)
    (hcfg : CfgNeedOkA pcfg = true) (hobj : Scc.Obj.nShift cfg.layout.obj < 22) (htg : tgOkB OP = true)
    (HF : ∀ J : InvS, FnSpecC3AtLF h Fm (fun _ => True) J (fun _ _ => True))
    (HM : MainLUStmt h ty) (E : Entry) :
    H1InAW h E (ElGF h Fm (FCRr)) (fun _ => True) := by
  refine ⟨fun J hJ L ls l b n hR hl hAL => ?_⟩
  have hz : ls l = 0 := Spike.Lib.LowerNode.Reach.lsize_none (fun _ _ => rfl) hR l hl
  have hR' := Reach.step hR hl hAL
  have hTn : ∀ j d, (compiled2 p)[j]? = some d →
      ∀ x cn τ e, TailAt2 p j (.let_ x (.newBuf cn τ) e) → Scc.Lower.elem2 τ = true :=
    fun _ _ hd _ _ _ _ hT => (Spike.Lib.LowerNode.newBufK_of_accepted3a hp hd hT).1
  have hfr : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (hn : d.name = "rodata") (fS : Nat),
      (∀ f fi, (f, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx → f.checkStack = true →
        f.name = Scc.Lower.Names.user "rodata" →
          (Scc.Cert.Code1A64.ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi f).frame = fS) →
      ((FCRr) j d hd hn).cx.frame = fS := by
    intro j d hd hn fS hrow
    obtain ⟨w, fi, -, -, hmem, hcx⟩ := hs2 j d hd
    show (Fm j d hd).cx.frame = fS
    rw [hcx]; exact hrow _ _ hmem rfl (by show Scc.Lower.Names.user d.name = _; rw [hn])
  have hnm : ∀ j d (_ : (compiled2 p)[j]? = some d) R F fs fp ra tp G0 Ab,
      CxOkHF h (FCRr) j R F fs fp ra tp G0 Ab → d.name = "rodata" := by
    intro j d hd _ _ _ _ _ _ _ _ hC
    obtain ⟨d', hd', -, -, -, -, -, -, -, -, hn, -⟩ := hC
    rw [Option.some.inj (hd.symm.trans hd')]; exact hn
  have hAbQ : SegWS (W2T J (LU) (LN)) (KT) p (LU) (MSR J (LU) (LN))
      (AbGLF h Fm (fun _ => True) J (LU) (LN)) fun _ _ _ => False :=
    abGLF_seg h Fm (HS).zb hs2 (fun j d hd => (hpro j d hd).1) hown J (LU) (LN) hR' (fun _ _ _ _ _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
      (fun _ _ _ _ _ _ => trivial)
  exact (landStk_segH3 (hcode := Fm) (CxOk := CxOkHF h (FCRr)) (Bot := BotH h)
    (W := fun L ls => W2T J L ls) (K := KT) (ms := fun L ls => MSR J L ls)
    (Ab₀ := AbGLF h Fm (fun _ => True) J (LU) (LN)) (Q := fun _ _ _ => False) (Tr := fun _ _ => True) hl hz
    (fun _ _ _ _ _ _ _ _ _ hC => by
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, hfs, _⟩ := hC
      rw [hfs]; rfl)
    (fun j d hd R F fs fp ra tp G0 Ab hC => rodata_noTail3 hp hd (hnm j d hd R F fs fp ra tp G0 Ab hC) hty)
    hTn
    (fun j d hd R F fs fp ra tp G0 Ab hC _ =>
      hAW_CxOkHF h HS hty (FCRr) hfr hTn (Dt := fun _ => True) J L ls hR j d hd
        (hnm j d hd R F fs fp ra tp G0 Ab hC) R F fs fp ra tp G0 Ab hC)
    (fun _ _ _ _ _ _ _ _ _ _ => trivial)
    (fun j d hd R F fs fp ra tp G0 Ab hC hB hra =>
      ⟨_, fun _ _ _ h' => h', resumeLU3_ofCxOkHF h hp hFW Fm hlcx hBl hpro hs2 hown hrc hlc hpc hwc hlb hpr hty hcfg
        hobj htg E hJ (HF J) (fun _ _ => True) hR hl hAL hd hC hB hra _⟩)
    (fun _ _ hB => exitStk_ofBotHLF h HS (codeR3_ofAcc3a hp h) hty HM J hR' hAbQ hB) hAbQ).mono_pre
    fun _ _ _ hE => LandStk3.fam hE

end H1L3

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.h1InW3_ofSetupL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.h1InW3_ofSetupL
