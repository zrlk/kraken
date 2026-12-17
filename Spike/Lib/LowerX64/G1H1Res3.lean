/-
**A landing context's resumption at the extended placement for an
`Accepted3a` program, at a code facts family** (x86-64):
`Spike/Lib/LowerX64/G1H1Res.lean` at a family `Fm` of `FnCode3` code facts,
the landing contexts `CxOkHF` at the setup block's `toC2 ∘ Fm`
(`rodata_noTail3`), the aborts `AbGLF`.

- `resumeLU3_ofCxOkHF`: `resumeLU_ofCxOkH` at `Fm`.
-/
import Spike.Lib.LowerX64.G1CallLU3
import Spike.Lib.LowerX64.G1H1Mono
import Spike.Lib.LowerX64.G1H1ResB

namespace Spike.Lib.LowerX64

set_option autoImplicit false

open CoreLang CoreTerm A9NoSpawn
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Scc.Sem Scc.Sem.X64 Scc.Cert.WideX64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.X64
open Spike.Lib (Region)
open Spike.Lib.Consumer1 Spike.Lib.X64Consumer Spike.Lib.X64ConsumerS Spike.Lib.X64ConsumerA
open Spike.Lib.X64 (At)
open Spike.Lib.X64.Flow.Ret0
open Spike.Lib.X64.Rt (rS0 rtF)
open Spike.Lib.LowerNode (compiled2 imms2Me TailAt2)
open Spike.Lib.AllocReach (Reach IN)
open Spike.Lib.LowerNode (rodata_noTail3)

section ResLU3

variable {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout} {p : Prog}
  {sizes : List Nat} {labelOffs : List (String × Nat)}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true)

set_option hygiene false in
/-- The runtime's layout of the output at the theorem's immediates. -/
local notation "Ly" => Spike.Lib.X64.Rt.RuntimeLayout.ofPlaceOK h (imms2Me Λ p)

set_option hygiene false in
/-- The runtime's layout of the output at the compiler's immediates. -/
local notation "LY0" => Spike.Lib.X64.Rt.RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)

set_option hygiene false in
/-- The output's code. -/
local notation "OP" => Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs)

set_option hygiene false in
/-- The allocator's arena of the output. -/
local notation "Ar" => Spike.Lib.X64.Rt.arOf (lay2 Λ p)

set_option hygiene false in
/-- The start's frame condition: the private memory loading no runtime word and `rtF`. -/
local notation "WNF" => fun m => Spike.Lib.DmemPriv.WordsNone (Ly).Λ (MachineData.dmem m) ∧ rtF (Ly) m

set_option hygiene false in
/-- **`W2` at the record** at a placement `L`, `ls`, over `IN … J`, at the write tail `fun _ => True`. -/
local notation "W2T" J:max L:max ls:max =>
  fun s c fs => W2 (lay2 Λ p) (Spike.Lib.X64.PhRec.μ (Ly)) p Spike.Lib.LowerNode.IsNum (G2 h p)
    (Spike.Lib.X64.PhRec.own (Ly)) (rS0 (Ly)) (Spike.Lib.X64.PhRec.Tk (Ly)) (Ar)
    (IN (Ar) (fun _ => none) (fun _ => 0) J) (fun _ => True) (Spike.Lib.X64.WriteAb.Ab (Ly).lab) L ls s c fs

set_option hygiene false in
/-- **The rows' memory side at the record** at the nodes' abort `ab2`. -/
local notation "MSR" J:max L:max ls:max =>
  msOfAX (lay2 Λ p) (Spike.Lib.X64.PhRec.μ (Ly)) p Spike.Lib.LowerNode.IsNum (G2 h p)
    (fun s _ => Spike.Lib.X64.PhRec.own (Ly) s) (Ar) (IN (Ar) (fun _ => none) (fun _ => 0) J)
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

/-- **`resumeLU_ofCxOkH` for `Accepted3a` at a code facts family `Fm`**: a
landing context `CxOkHF` (at the setup block's `toC2 ∘ Fm`) with its bottom
key `BotH` has `ResumeCx2T` at `toC2 (Fm j d hd)` (any no-tail proof `hnt`) at
the extended placement at any walk restriction `Tr`, at the base contexts'
aborts `AbGLF` there: `resumeLU_ofPartsF` at `toC2 ∘ Fm`, the abort node
inside `AbGLF` (`cxCoreLF_ofCxOkHF`), the constructs by `callLU3_ofCxOkHF`
restricted to `Tr j` (the allocations' `W2` instance by
`allocW2AtL_ofCxOkHF`). -/
theorem resumeLU3_ofCxOkHF (hp : Scc.Lower.Accepted3a p = true) (hFW : CallC2FW) (Fm : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      FnCode3 (Ly).exe (Ly).prog (Ly).endPc
        (fun ra => Spike.Lib.X64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
          Spike.Lib.X64.PhRec.ph LY0 ((LY0).lab raL).toBitVec.toNat)
        (fun ra => CdCLE OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
          (Int64.ofBitVec ra)) (imms2Me Λ p) (TailAt2 p j) d)
    (hlcx : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).lcx = Spike.Lib.LowerNode.lcx2 p cfg.layout.obj d)
    (hBl : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      (Fm j d hd).Bl = fun ra => BlC2L OP (Spike.Lib.X64.PhRec.okPc LY0) (Spike.Lib.X64.PhRec.ph LY0) (LY0).lab
        (Fm j d hd).fr (Int64.ofBitVec ra))
    (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
      ∃ w : Spike.Lib.LowerNode.Low2, Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧ (Fm j d hd).na = w.na ∧
        Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r ∈ (Scc.Lower.X64.lowerAll cfg p).low.ir.funcs ∧
        (Fm j d hd).fr = frOf (Scc.Lower.X64.lowerAll cfg p).low.ir
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r))
    (hown : OwnRoomF h Fm) (hrc : CalleeRoomF h Fm) (hlc : CalleeLimF h Fm)
    (hpc : ProCallLF h Fm) (hwc : WCallLF h Fm) (hlb : LaneBufLF h Fm) (hpr : PrintLF h Fm)
    {ty : Ty} (hty : Scc.Lower.setupOf p = some ty)
    (hcfg : CfgNeedOk pcfg = true) (hobj : Scc.Obj.nShift cfg.layout.obj < 22) (htg : tgOkB OP = true)
    (E : Entry) {J : InvS} (hJ : ∀ L ls, Reach (Ar) (fun _ => none) (fun _ => 0) L ls →
      ∀ s c fs, StartsSX h E (WNF) (ElGF h Fm (FCRr)) (fun _ => True) (ab2 p (Ly).lab) L ls s c fs →
        J L ls s c fs)
    (HF : FnSpecC3AtLF h Fm (fun _ => True) J (fun _ _ => True))
    (Tr : Nat → Expr → Prop) {L : Lbl} {ls : Lsize} {l : WeakMem.AllocLabel} {b n : Nat}
    (hre : Reach (Ar) (fun _ => none) (fun _ => 0) L ls) (hl : L l = none)
    (hAL : Spike.Lib.HeapLand.AllocLand (Ar).heap (Ar).cells b n) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame}
    {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa}
    (hC : CxOkHF h (FCRr) j R F fs fp ra tp G0 Ab) (hB : BotH h ⟨j, R, F, fp, ra, tp, G0⟩ fs)
    (hra : Spike.Lib.X64.PhRec.ph LY0 (Int64.ofBitVec ra).toBitVec.toNat =
      Spike.Lib.X64.PhRec.ph LY0 ((LY0).lab raL).toBitVec.toNat)
    (hnt : ∀ f is a ts, ¬ TailAt2 p j (.tail f is a ts)) :
    ResumeCx2T (W2T J (LU) (LN)) (KT) p (LU) (LN) (MSR J (LU) (LN)) (FnCode3.toC2 (Fm j d hd) hnt) R F fs fp ra
      tp G0 (AbGLF h Fm (fun _ => True) J (LU) (LN)) (Tr j) := by
  have hre' := Reach.step hre hl hAL
  obtain ⟨d', hd', -, -, -, -, -, -, -, -, hn', -⟩ := id hC
  have hn : d.name = "rodata" := by rw [Option.some.inj (hd.symm.trans hd')]; exact hn'
  have hAW := allocW2AtL_ofCxOkHF h hp Fm hlcx hBl hs2 hty hobj E hJ hre' hd hC hB (T := TailAt2 p j)
    fun _ h' => h'
  obtain ⟨hcall, hlane, hbuf, hpcc, -⟩ := callLU3_ofCxOkHF h hp hFW Fm hlcx hBl hs2 hown hrc hlc hpc hwc hlb hpr
    hty hcfg htg J HF hre' hd hC hB hAW hra
  have hT : ∀ t, (TailAt2 p j t ∧ Tr j t) → TailAt2 p j t := fun _ h' => h'.1
  have hA : ∀ s c fs', AbGLF h Fm (fun _ => True) J (LU) (LN) s c fs' →
      AbGLF h Fm (fun _ => True) J (LU) (LN) s c fs' := fun _ _ _ h' => h'
  have hfr : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (hn : d.name = "rodata") (fS : Nat),
      (∀ f, f ∈ (Scc.Lower.X64.lowerAll cfg p).low.ir.funcs → f.checkStack = true →
        f.name = Scc.Lower.Names.user "rodata" → (frOf (Scc.Lower.X64.lowerAll cfg p).low.ir f).size = fS) →
      ((FCRr) j d hd hn).fr.size = fS := by
    intro j d hd hn fS hrow
    obtain ⟨w, -, -, hmem, hcx⟩ := hs2 j d hd
    show (Fm j d hd).fr.size = fS
    rw [hcx]; exact hrow _ hmem rfl (by show Scc.Lower.Names.user d.name = _; rw [hn])
  exact resumeLU_ofPartsF h HS hty (FCRr) hfr (fun j d hd _ => hlcx j d hd) (fun j d hd _ => hBl j d hd) htg J
    (Tr j) hre hl hAL hd hn hC
    (fun c0 hc0 s c' hA' => ⟨j, d, hd, rbR R, F, fs, fp, ra, tp, G0,
      cxCoreLF_ofCxOkHF h hp Fm hlcx hBl hs2 hty hcfg J hre' hd hC hB ⟨_, at_F hA'⟩ hAW,
      .inl ⟨rfl, c0, hc0, at_abortN2_monoT hT hA'⟩⟩)
    ⟨hcall.monoTA hT hA, hlane.monoTA hT hA, hbuf.monoTA hT hA, hpcc.monoTA hT hA⟩

end ResLU3

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.resumeLU3_ofCxOkHF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.resumeLU3_ofCxOkHF
