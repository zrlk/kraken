/-
**A tail block's code facts at the theorem's immediates, with their
prologue and stack need rows** (AArch64; the twin of
`Spike/Lib/LowerX64/FnCode3Me.lean` at `Accepted3a`).
-/
import Spike.Lib.LowerA64.FnCode3Of
import Spike.Lib.LowerA64.HproOf
import Spike.Lib.LowerA64.TailRoom
import Spike.Lib.LowerA64.G1Room2
import Spike.Lib.Src.ImmsMeTail3

namespace Spike.Lib.LowerA64

open CoreLang CoreTerm
open Kraken Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.A64
open Scc.Cert.Code1A64 (needOk1 callees ctxOf fnOk1_of_fnCode1Ok)
open Scc.Cert.NeedA64 (row?)
open Spike.Lib Spike.Lib.A64.Flow
open Spike.Lib.A64.Rt (RuntimeLayout bareMC)
open Spike.Lib.LowerNode (compiled2 TailAt2 lcx2 imms2Me immIn_congr Low2 LowC2 Pairwise2 funcs2 TailOf)

namespace FnCode3

variable {exe : _root_.Executable} {prog : List Directive} {endPc : Int64} {RaOk : BitVec 64 → Prop}
  {Cd : BitVec 64 → Int64 → List Directive → Prop} {i : Expr → String → Nat → Option Nat} {T : Expr → Prop}
  {d : Decl}

/-- **The code facts at agreeing immediates** (`FnCode2.withI`). -/
def withI (c : FnCode3 exe prog endPc RaOk Cd i T d) (i' : Expr → String → Nat → Option Nat)
    (hi : ∀ t, T t → ∀ x k, i t x k = i' t x k) : FnCode3 exe prog endPc RaOk Cd i' T d :=
  { c with
    hWk := fun q hq => ⟨immIn_congr (c.hWk q hq).1 (hi _ (c.hWk q hq).2.1), (c.hWk q hq).2⟩ }

end FnCode3

/-- **A tail block's prologue facts** (`ProOK` at `FnCode3`). -/
def ProOK3 (Ly : RuntimeLayout) {exe : _root_.Executable} {prog : List Directive} {endPc : Int64}
    {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List Directive → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    (c : FnCode3 exe prog endPc RaOk Cd i T d) : Prop :=
  (c.cx.fi ≠ 9 ∧ c.cx.fi ≠ 12 ∧ c.cx.fi ≠ 16) ∧
    ProPh (Spike.Lib.A64.PhRec.okPc Ly) (Spike.Lib.A64.PhRec.ph Ly) Ly.lab (c.cx.local "stack_check")
      (Int64.ofInt c.cx.frame) (proL c.cx) c.ps ∧
    PosOff prog Ly.lab (Ly.lab c.entry)

section Place

variable {cfg : Scc.Config} {p : Prog} (hp : Scc.Lower.Accepted3a p = true)
  {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout}
  (h : placeOKAt pcfg Λ (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)) = true)

local notation "LY" => RuntimeLayout.ofPlaceOK h (Scc.Lower.imms2Of p)
local notation "OP" => Scc.Cert.PlaceOK.Out.prog (Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p))
local notation "OUT" => Out.ofEmitted (Scc.Lower.A64.lowerAll cfg p)

include hp in
/-- **Every compiled block's code facts with its prologue's, lowering data
and context** (`fnCode2_ofPlaceOKP2` at `fnCode3_ofAccepted3a`). -/
theorem fnCode3_ofPlaceOKP2 :
    ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d →
      ∃ c : FnCode3 (LY).exe (LY).prog (LY).endPc
        (fun ra => Spike.Lib.A64.PhRec.ph LY (Int64.ofBitVec ra).toBitVec.toNat =
          Spike.Lib.A64.PhRec.ph LY (Int64.ofBitVec ((LY).lab bareMC.e0 + 4).toBitVec).toBitVec.toNat)
        (fun ra => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY) (Spike.Lib.A64.PhRec.ph LY) (LY).lab
          (Int64.ofBitVec ra))
        (Scc.Lower.imms2Of p) (TailAt2 p j) d,
        (c.lcx = lcx2 p cfg.layout.obj d ∧
          c.Bl = (fun ra => BlC2L OP (Spike.Lib.A64.PhRec.okPc LY) (Spike.Lib.A64.PhRec.ph LY) (LY).lab c.cx
            (Int64.ofBitVec ra)) ∧
          ProOK3 LY c) ∧
        ∃ (w : Spike.Lib.LowerNode.Low2) (fi : Nat), Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧
          c.na = w.na ∧
          (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
            w.hp w.r, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx ∧
          c.cx = Scc.Cert.Code1A64.ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi
            (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
              w.hp w.r) := by
  intro j d hd
  obtain ⟨ws, rt, hws, hir, hrt, H⟩ := fnCode3_ofAccepted3a hp h
  obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hd
  have hjw : j < ws.length := hws.1 ▸ hj
  obtain ⟨c, h1, hna, -, hcx, h5, -, hph, hin, hab⟩ := H j _ ws[j] hd (List.getElem?_eq_getElem hjw)
  refine ⟨c, ⟨h1, h5, ?_, hph, c.entry, 0, hin, hab, by rw [show Int64.ofNat (4 * 0) = 0 from rfl, Int64.add_zero]⟩,
    ws[j], rt.length + j, hws.get j hj, hna, ?_, hcx⟩
  · rw [hcx]
    show rt.length + j ≠ 9 ∧ rt.length + j ≠ 12 ∧ rt.length + j ≠ 16
    omega
  · show _ ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx
    rw [hir]
    exact Spike.Lib.LowerNode.mem_progOf_funcs2 cfg.layout rt hws j hj

/-- **A choice of every compiled block's code facts with its prologue's.** -/
noncomputable def fnCode3OfP (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) :
    FnCode3 (LY).exe (LY).prog (LY).endPc
      (fun ra => Spike.Lib.A64.PhRec.ph LY (Int64.ofBitVec ra).toBitVec.toNat =
        Spike.Lib.A64.PhRec.ph LY (Int64.ofBitVec ((LY).lab bareMC.e0 + 4).toBitVec).toBitVec.toNat)
      (fun ra => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY) (Spike.Lib.A64.PhRec.ph LY) (LY).lab
        (Int64.ofBitVec ra))
      (Scc.Lower.imms2Of p) (TailAt2 p j) d :=
  Classical.choose (fnCode3_ofPlaceOKP2 hp h j d hd)

/-- **The placement check's tail block code facts at the theorem's
immediates** (`imms2Me_tailAt3`). -/
noncomputable def fnCode3OfPMe (Λm : Scc.Sem.Layout) (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) :
    FnCode3 (LY).exe (LY).prog (LY).endPc
      (fun ra => Spike.Lib.A64.PhRec.ph LY (Int64.ofBitVec ra).toBitVec.toNat =
        Spike.Lib.A64.PhRec.ph LY (Int64.ofBitVec ((LY).lab bareMC.e0 + 4).toBitVec).toBitVec.toNat)
      (fun ra => CdCLE OP (Spike.Lib.A64.PhRec.okPc LY) (Spike.Lib.A64.PhRec.ph LY) (LY).lab
        (Int64.ofBitVec ra))
      (imms2Me Λm p) (TailAt2 p j) d :=
  (fnCode3OfP hp h j d hd).withI _ fun _ ht x k => (Spike.Lib.LowerNode.imms2Me_tailAt3 hp hd ht x k).symm

/-- **`fnCode3OfPMe`'s lowering context, call predicate and prologue facts.** -/
theorem fnCode3OfPMe_spec (Λm : Scc.Sem.Layout) (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) :
    (fnCode3OfPMe hp h Λm j d hd).lcx = lcx2 p cfg.layout.obj d ∧
    (fnCode3OfPMe hp h Λm j d hd).Bl = (fun ra => BlC2L OP (Spike.Lib.A64.PhRec.okPc LY)
      (Spike.Lib.A64.PhRec.ph LY) (LY).lab (fnCode3OfPMe hp h Λm j d hd).cx (Int64.ofBitVec ra)) ∧
    ProOK3 LY (fnCode3OfPMe hp h Λm j d hd) :=
  (Classical.choose_spec (fnCode3_ofPlaceOKP2 hp h j d hd)).1

/-- **`fnCode3OfPMe`'s lowering data, parameter count and context.** -/
theorem fnCode3OfPMe_spec2 (Λm : Scc.Sem.Layout) (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) :
    ∃ (w : Low2) (fi : Nat), LowC2 p cfg.layout.obj d w ∧ (fnCode3OfPMe hp h Λm j d hd).na = w.na ∧
      (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
        w.hp w.r, fi) ∈ (Scc.Lower.A64.lowerAll cfg p).low.ir.funcs.zipIdx ∧
      (fnCode3OfPMe hp h Λm j d hd).cx = ctxOf (Scc.Lower.A64.lowerAll cfg p).low.ir fi
        (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r) :=
  (Classical.choose_spec (fnCode3_ofPlaceOKP2 hp h j d hd)).2

/-- **A compiled block's row at its frame and its `needOk1`.** -/
theorem row3_of_placeOK (Λm : Scc.Sem.Layout) {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) :
    ∃ (w : Low2) (a : String) (nf : Nat), LowC2 p cfg.layout.obj d w ∧
      row? (OUT).place.need (Scc.Lower.Names.user d.name) = some (a, (fnCode3OfPMe hp h Λm j d hd).cx.frame, nf) ∧
      (fnCode3OfPMe hp h Λm j d hd).cx.frame ≤ nf ∧
      needOk1 (OUT).place.need (Scc.Lower.Names.user d.name) (fnCode3OfPMe hp h Λm j d hd).cx.frame
        (Spike.Lib.LowerShape.func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc
          w.hp w.r) = true := by
  obtain ⟨w, fi, hw, -, hmem, hcx⟩ := fnCode3OfPMe_spec2 hp h Λm j d hd
  have hc := fnCode1_of_placeOKAt h (lowerAll_place_ir cfg p)
  have h1 := needOk1_of_fnOk1 (fnOk1_of_fnCode1Ok hc hmem rfl)
  rw [← hcx] at h1
  obtain ⟨a, nf, hr, hle, -⟩ := needOk1_row h1
  exact ⟨w, a, nf, hw, hr, hle, h1⟩

include hp in
/-- **A tail callee is a compiled block** of an `Accepted3a` program: at a
tail call of `g` at a point of the `j`th compiled block, `g` names a
compiled block `j'`, an ordinary block `Int → Int`. -/
theorem tailCallee3 {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) {g : String} {is : List String}
    {a : At} {ts : List Ty} (ht : TailAt2 p j (.tail g is a ts)) :
    ∃ (j' : Nat) (dg : Decl), (compiled2 p)[j']? = some dg ∧ dg.name = g ∧ p.find? (·.name == g) = some dg ∧
      dg.argTy = .int ∧ dg.retTy = .int := by
  obtain ⟨hdp, hdc⟩ := List.mem_filter.1 (List.mem_of_getElem? hd)
  have hdc' : ((Scc.Frontend.externs p).any (·.1 == d.name)) = false := by simpa using hdc
  obtain ⟨-, hn, hds, hsp, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨hne, hnl⟩ := Spike.Lib.LowerShape.ne_nl3 hp hdp hdc'
  obtain ⟨E, hE, hEn, -⟩ := Spike.Lib.LowerShape.decl3_nodup hds hn List.nodup_nil (by simp) d hdp
  obtain ⟨c, hb, -, -, -, -, -, htl⟩ :=
    Spike.Lib.LowerShape.body_cx3 hE hEn hne hnl (Spike.Lib.LowerShape.setup_simple3 hds hsp)
  obtain ⟨_, _, _, hb'⟩ := Spike.Lib.LowerNode.body3_tail (ht d hd) hb
  simp only [Scc.Lower.body3, Bool.and_eq_true, htl, List.contains_iff_mem] at hb'
  obtain ⟨hx, dg, hdg, hat, hrt⟩ := Spike.Lib.LowerShape.tail_plain3 hn hds hb'.1.1.1
  have hdm := List.mem_of_find?_eq_some hdg
  have hdn : dg.name = g := by simpa using List.find?_some hdg
  have hmc : dg ∈ compiled2 p := by
    refine List.mem_filter.2 ⟨hdm, ?_⟩
    simp only [Bool.not_eq_true', List.any_eq_false, beq_iff_eq]
    intro e he hen
    have : ((Scc.Frontend.externs p).find? (·.1 == g)).isSome = true :=
      List.find?_isSome.2 ⟨e, he, by simp [hen, hdn]⟩
    rw [hx] at this; cases this
  obtain ⟨j', hj'⟩ := List.getElem?_of_mem hmc
  exact ⟨j', dg, hj', hdn, hdg, hat, hrt⟩

include hp h in
/-- **The stack need table's tail edge at a tail call of a compiled block**:
the callee's compiled block `j'` (`tailCallee3`) has a row whose need is at
most the caller's (`needOk1`'s tail edges, `mem_tailCallees_func2`). -/
theorem tailEdge3 (Λm : Scc.Sem.Layout) {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) {g : String}
    {is : List String} {a : At} {ts : List Ty} (ht : TailAt2 p j (.tail g is a ts)) :
    ∃ (j' : Nat) (dg : Decl), (compiled2 p)[j']? = some dg ∧ dg.name = g ∧ p.find? (·.name == g) = some dg ∧
      dg.argTy = .int ∧ dg.retTy = .int ∧ ∃ ag fg ng,
        row? (OUT).place.need (Scc.Lower.Names.user dg.name) = some (ag, fg, ng) ∧
        ∀ af ff nf, row? (OUT).place.need (Scc.Lower.Names.user d.name) = some (af, ff, nf) → ng ≤ nf := by
  obtain ⟨j', dg, hj', hdn, hdg, hat, hrt⟩ := tailCallee3 hp hd ht
  obtain ⟨w, -, -, hw, -, -, hn1⟩ := row3_of_placeOK hp h Λm hd
  obtain ⟨-, ag, ng, -, hrg, -, -⟩ := row3_of_placeOK hp h Λm hj'
  obtain ⟨ws, hm⟩ := Spike.Lib.LowerShape.tail_mem_lowerC2 (ht d hd) hw.2.2
  have hg := mem_tailCallees_func2 (name := Scc.Lower.Names.user d.name)
    (ps := Spike.Lib.LowerShape.paramsR d w.na) (sc := w.sc) (hq := w.hp) hm
  rw [← hdn] at hg
  exact ⟨j', dg, hj', hdn, hdg, hat, hrt, ag, _, ng, hrg, needOk1_tail hn1 hg hrg⟩

include hp in
/-- **A tail callee allocates no buffer** (`HasNewBuf2` fails at its block):
its body is `plain3`'s, at a context without allocations. -/
theorem tailCallee3_noNewBuf {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) {g : String}
    {is : List String} {a : At} {ts : List Ty} (ht : TailAt2 p j (.tail g is a ts)) {j' : Nat} {dg : Decl}
    (hj' : (compiled2 p)[j']? = some dg) (hdn : dg.name = g) : ¬ HasNewBuf2 p j' := by
  rintro ⟨x, cn, τ, e, hnb⟩
  obtain ⟨hdp, hdc⟩ := List.mem_filter.1 (List.mem_of_getElem? hd)
  have hdc' : ((Scc.Frontend.externs p).any (·.1 == d.name)) = false := by simpa using hdc
  obtain ⟨-, hn, hds, hsp, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨hne, hnl⟩ := Spike.Lib.LowerShape.ne_nl3 hp hdp hdc'
  obtain ⟨E, hE, hEn, -⟩ := Spike.Lib.LowerShape.decl3_nodup hds hn List.nodup_nil (by simp) d hdp
  obtain ⟨c, hb, -, -, -, -, -, htl⟩ :=
    Spike.Lib.LowerShape.body_cx3 hE hEn hne hnl (Spike.Lib.LowerShape.setup_simple3 hds hsp)
  obtain ⟨_, _, _, hb'⟩ := Spike.Lib.LowerNode.body3_tail (ht d hd) hb
  simp only [Scc.Lower.body3, Bool.and_eq_true, htl, List.contains_iff_mem] at hb'
  have hdm : dg ∈ p := (List.mem_filter.1 (List.mem_of_getElem? hj')).1
  have hfd : p.find? (·.name == g) = some dg := by
    obtain ⟨dg', hdg'⟩ := Option.isSome_iff_exists.1
      (List.find?_isSome.2 ⟨dg, hdm, by simp [hdn]⟩ : (p.find? (·.name == g)).isSome = true)
    have hn' : dg'.name = g := by simpa using List.find?_some hdg'
    rw [Spike.Lib.LowerNode.eq_of_name_nodup hn (List.mem_of_find?_eq_some hdg') hdm (hn'.trans hdn.symm)] at hdg'
    exact hdg'
  obtain ⟨c', hc', hb2⟩ := Spike.Lib.LowerShape.tail_noAlloc3 hn hds hb'.1.1.1 hfd
  exact Spike.Lib.LowerNode.body3_noNewBuf hc' (hnb dg hj') hb2

end Place

end Spike.Lib.LowerA64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerA64.fnCode3OfPMe_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.fnCode3OfPMe_spec

/-- info: 'Spike.Lib.LowerA64.row3_of_placeOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.row3_of_placeOK

/-- info: 'Spike.Lib.LowerA64.tailEdge3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.tailEdge3

/-- info: 'Spike.Lib.LowerA64.tailCallee3_noNewBuf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerA64.tailCallee3_noNewBuf
