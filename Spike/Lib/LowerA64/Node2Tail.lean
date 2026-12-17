/-
**A tail call's template and edge at `bodyN2`** (AArch64): the code of
`tail f ws` (at most eight words: their loads into `x0`, `x1`, …, the
frame's exit, `b f`), its template (from a slot file where the IR valuation
`ι` sits at `rsOf`, it performs `tail f ws`, each argument register holding
its passed value), and the edge: the template then the IR node step
(`NIB.tail`). The twin of `Spike/Lib/LowerX64/TailTmpl.lean` and
`Spike/Lib/LowerX64/Node2Tail.lean`.

- `retLoads_eq_getOps`: the argument loads are `getOps`'s;
- `tail_tmpl`: the template;
- `TailJ2`, `tailN2`: the tail call's exit at the callee's label (`sp` at
  the frame's top, the source at the callee's body, its argument's words in
  the argument registers, `x29`/`x30` restored);
- `tail_edge2`: `tail f [] a []` lands at `tailN2`.
-/
import Spike.Lib.LowerA64.Node2Edges
import Spike.Lib.A64Tail

namespace Spike.Lib.LowerA64

open CoreLang CoreTerm
open Kraken Kraken.AArch64.Parser Kraken.Promising Kraken.Promising.AArch64 Kraken.Promising.Lower.A64
open Spike.Lib Spike.Lib.A64.Flow
open Scc.Emit.A64 Scc.Lower.InvA64
open Spike.Lib.Form (opdVal SEnv sevalAt)
open Spike.Lib.LowerNode
open Scc.Sem (ValRep)

set_option linter.unusedSimpArgs false

variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat} {lsize : WeakMem.AllocLabel → Nat} {c0 : Ctl}
  {lits : List (String × Scc.Lower.LitV)} {cs bufs : List (String × Nat)}

/-- **The argument loads are `getOps`'s.** -/
theorem retLoads_eq_getOps (cx : FnCtx) : ∀ ps : List (Scc.IR.Operand × XReg), retLoads cx ps = getOps cx ps
  | [] => rfl
  | (a, r) :: ps => by
    simp only [retLoads, getOps, retLoads_eq_getOps cx ps]

/-- **A tail call's template**: the argument loads (`retLoads` of `vs`),
the frame's exit and `b f`, at a valuation `ι` the slots agree with,
perform `tail g vs`: the pc `f`'s label, `sp` at the frame's top, the cells
unchanged, `x29`/`x30` the saved pair, each argument register holding its
passed value. -/
theorem tail_tmpl {cx : FnCtx} (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) {vs : List Scc.IR.Operand}
    {ls : List Item} (hl : retLoads cx (vs.zip argRegs) = .ok ls) (lab : Label → Int64) (pc : Int64) (σ : AS)
    (f : Label) (g : Scc.IR.Sym) {am : AM}
    (ham : arun lab (directives ls ++ tepi (Int64.ofInt cx.frame) f) ⟨pc, ⟨-(cx.frame : Int), []⟩, σ⟩ = am)
    {ι : Scc.IR.Reg → Option Nat} {ns : List Nat} (hι : Spike.Lib.Form.LocOk (rsOf cx) ι σ.slot)
    (hs : Spike.Lib.IR.irVals ι vs = some ns) :
    Spike.Lib.IR.IRTerm (.tail g vs) ι (.tcall g ns) ∧ am.pc = lab f ∧ am.so = ⟨0, []⟩ ∧ am.σ.slot = σ.slot ∧
      am.σ.regs.X29.toBitVec = σ.slot (-16) ∧ am.σ.regs.X30.toBitVec = σ.slot (-8) ∧
      ∀ j (hj : j < vs.length) (hn : j < ns.length) (hr : j < argRegs.length),
        (am.σ.regs.getXReg argRegs[j]).toBitVec.toNat = ns[j] := by
  subst ham
  have hge := frame_ge16 hf
  have hF64 : (Int64.ofInt cx.frame).toInt = cx.frame := toInt_ofInt_small (by omega) (by omega)
  obtain ⟨R, hrun, -, hval⟩ := arun_retLoads hf h1 lab _ hl pc σ
  have hsnd : ((vs.zip argRegs).map Prod.snd).Nodup := argRegs_nodup.sublist (map_snd_zip_sublist _ _)
  obtain ⟨hst, hvals⟩ := ret_tmplN (hval hsnd) hι hs
  rw [arun_append, hrun]
  obtain ⟨hpc, hso, hsl, -, h29, h30, hr0⟩ := arun_tepi lab
    (pc + Int64.ofNat (4 * (directives ls).length)) (-(cx.frame : Int)) { σ with regs := R }
    (Int64.ofInt cx.frame) f
  have h8 : (Int64.ofInt cx.frame - 8).toInt = cx.frame - 8 := by
    rw [Int64.toInt_sub, show (8 : Int64).toInt = 8 from rfl, bmod_sub (by omega) (by rw [hF64]; omega), hF64]
  have h16' : (Int64.ofInt cx.frame - 16).toInt = cx.frame - 16 := by
    rw [Int64.toInt_sub, show (16 : Int64).toInt = 16 from rfl, bmod_sub (by omega) (by rw [hF64]; omega), hF64]
  rw [h8, show -(cx.frame : Int) + (cx.frame - 8) = -8 by omega] at h30
  rw [h16', show -(cx.frame : Int) + (cx.frame - 16) = -16 by omega] at h29
  rw [hF64, show -(cx.frame : Int) + cx.frame = 0 by omega] at hso
  refine ⟨.tail hs, hpc, hso, hsl, h29, h30, fun j hj hn hr => ?_⟩
  have hne := argRegs_ne (List.getElem_mem hr)
  rw [hr0 _ hne.1 hne.2]
  exact hvals j hj hn hr

/-- **The tail call's exit** into `f`: the source at `f`'s body with its
argument bound to words `ws` (at most eight, small), each represented by its
argument register, `x29`/`x30` restored to the ghosts `fp`/`ra`. -/
def TailJ2 (p : Prog) (lbl : WeakMem.AllocLabel → Option Nat) (fp ra : BitVec 64) (f : String) (σ : AS)
    (c : Ctl) : Prop :=
  ∃ d ws, p.find? (·.name == f) = some d ∧ c = ⟨d.body, [(d.arg, TermRun.close [] d.argTy, ws)], none⟩ ∧
    ws.length ≤ argRegs.length ∧
    (∀ j (hj : j < ws.length) (hr : j < argRegs.length),
      ValRep lbl ws[j].val (σ.regs.getXReg argRegs[j]).toBitVec.toNat) ∧
    EnvSmall c.env ∧ σ.regs.X29.toBitVec = fp ∧ σ.regs.X30.toBitVec = ra ∧ ∃ w, ws = [w] ∧ IsNum w

/-- **The tail call's exit node** at the callee's label `pc`: `sp` at the
frame's top. -/
def tailN2 (p : Prog) (lbl : WeakMem.AllocLabel → Option Nat) (fp ra : BitVec 64) (c0 : Ctl) (pc : Int64)
    (f : String) : ND :=
  ⟨pc, ⟨0, []⟩, fun σ c => TailJ2 p lbl fp ra f σ c ∧ LocalRun p c0 c⟩

/-- **`tail f [] a []`'s edge at `bodyN2`**: `a`'s one-word placements `vs`
(at most eight) loaded into the argument registers, the frame's exit,
`b f`; lands at `tailN2` with each word in its register. -/
theorem tail_edge2 {cx : FnCtx} (hf : FrameOk cx) (h1 : cx.frame ≤ 4095) (h16 : cx.frame % 16 = 0)
    {vs : List Scc.IR.Operand} {ls : List Item} (hl : retLoads cx (vs.zip argRegs) = .ok ls)
    (hn : vs.length ≤ argRegs.length) {f : String} {pc : Int64} (lab : Label → Int64)
    {fp ra : BitVec 64} {is : List String} {a : At} {s : SEnv} {t : Ty}
    (hsa : sevalAt s a = some (t, vs.map .one)) {d : Decl} (hd : p.find? (·.name == f) = some d)
    {i : Expr → String → Nat → Option Nat}
    (hin : InLits lits a) (hpl : plLen t = some vs.length) (hmk : litMask (Scc.Lower.litAt lits a) = [true]) :
    BlkEdge p lab (-(cx.frame : Int)) 0 (bodyN2 p lbl lsize i cx fp ra c0 pc (.tail f is a []) s lits cs bufs)
      (directives (ls ++ cx.leave ++ [jmp (Scc.Lower.Names.user f)]))
      (fun _ : Unit => tailN2 p lbl fp ra c0 (lab (Scc.Lower.Names.user f)) f) (fun e : Empty => e.elim) := by
  have hge := frame_ge16 hf
  have hF64 : (Int64.ofInt cx.frame).toInt = cx.frame := toInt_ofInt_small (by omega) (by omega)
  have hds := directives_leaveT hf h1 ls (Scc.Lower.Names.user f)
  have hok : okBlk (-(cx.frame : Int)) 0 (oF cx) (directives (ls ++ cx.leave ++ [jmp (Scc.Lower.Names.user f)])) =
      true := by
    show okBlk _ _ ⟨-(cx.frame : Int), []⟩ _ = true
    rw [hds, okBlk_retLoads hf h1 h16 _ _ hl]
    have := okBlk_tepi (F := Int64.ofInt cx.frame) (by rw [hF64]; omega) (by rw [hF64]; omega)
      (Scc.Lower.Names.user f)
    rwa [hF64] at this
  refine ⟨by rw [hds]; simp [tepi, epi, jmpDirs, directives], hok, fun σ c ⟨⟨L, sm, B, hJ⟩, hfj, hc0, _⟩ => ?_⟩
  have hI := njb_iff_slot.mp hJ
  obtain ⟨ns, hns⟩ := hI.vals hsa
  obtain ⟨hst, hpc, hso, -, h29, h30, hvals⟩ := tail_tmpl hf h1 hl lab pc σ (Scc.Lower.Names.user f)
    (Scc.Lower.Names.user f) (congrArg (fun bl => arun lab bl ⟨pc, ⟨-(cx.frame : Int), []⟩, σ⟩) hds.symm)
    (Spike.Lib.Form.locOk_slotVal _ _) hns
  obtain ⟨_, he', c1, w, hr, hstep, hwl, hrep, hsm, -, -, -, hnum⟩ := hI.tail_num hsa hd hst hin hpl hmk
  cases he'
  obtain ⟨hfp, hra⟩ := hfj
  refine ⟨_, hr.trans (.single hstep), .inl ⟨(), ?_⟩⟩
  show Hit (tailN2 p lbl fp ra c0 (lab (Scc.Lower.Names.user f)) f)
    (arun lab (directives (ls ++ cx.leave ++ [jmp (Scc.Lower.Names.user f)])) ⟨pc, ⟨-(cx.frame : Int), []⟩, σ⟩) _
  refine ⟨hpc.symm, by rw [hso]; rfl, ⟨d, [w], hd, rfl, ?_, ?_, hsm, ?_, ?_, w, rfl, hnum⟩,
    hc0.trans (hr.trans (.single hstep))⟩
  · rw [hwl]; exact hn
  · intro j hj1 hj2
    have hjv : j < vs.length := hwl ▸ hj1
    have hjn : j < ns.length := by rw [Spike.Lib.IR.irVals_length hns]; exact hjv
    rw [hvals j hjv hjn hj2]; exact hrep j hj1 hjn
  · rw [h29, hfp]
  · rw [h30, hra]

end Spike.Lib.LowerA64
