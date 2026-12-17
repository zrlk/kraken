/-
**A tail call's edge at `bodyN2`** (x86-64): the template
(`Spike/Lib/LowerX64/TailTmpl.lean`: argument loads, teardown, `jmp`) then
the IR node step (`NIB.tail`, `Spike/Lib/IR/NodeStepB.lean`).

- `TailJ2`, `tailN2`: the tail call's exit at the callee's label: `%rsp`
  at the caller's return address (offset `8`), the source at the callee's
  body with its argument bound to words each represented by its argument
  register, `%rbp` restored, the return address kept;
- `tail_edge2`: `tail f [] a []` (`a` placed at one-word operands, at most
  six) lands at `tailN2`.
-/
import Spike.Lib.LowerX64.TailTmpl

namespace Spike.Lib.LowerX64

open CoreLang CoreTerm
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Spike.Lib Spike.Lib.X64
open Scc.Emit.X64 (Item)
open Spike.Lib.Form (opdVal SEnv sevalAt)
open Spike.Lib.LowerNode
open Scc.Sem (ValRep)

variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat} {lsize : WeakMem.AllocLabel → Nat} {c0 : Ctl}
  {lits : List (String × Scc.Lower.LitV)} {cs bufs : List (String × Nat)}

/-- **The tail call's exit** into `f`: the source at `f`'s body with its
argument bound to words `ws` (at most six, small), each represented by its
argument register (`%rdi`, `%rsi`, …), `%rbp` restored to the ghost `fp`,
the return address `ra` kept in its cell. -/
def TailJ2 (p : Prog) (lbl : WeakMem.AllocLabel → Option Nat) (fp ra : BitVec 64) (f : String) (σ : AS)
    (c : Ctl) : Prop :=
  ∃ d ws, p.find? (·.name == f) = some d ∧ c = ⟨d.body, [(d.arg, TermRun.close [] d.argTy, ws)], none⟩ ∧
    ws.length ≤ argRegsT.length ∧
    (∀ j (hj : j < ws.length) (hr : j < argRegsT.length), ValRep lbl ws[j].val (σ.regs.get64 argRegsT[j]).toNat) ∧
    EnvSmall c.env ∧ σ.regs.get64 .rbp = fp ∧ σ.slot 8 = ra ∧ ∃ w, ws = [w] ∧ IsNum w

/-- **The tail call's exit node** at the callee's label `pc`: `%rsp` at the
caller's return address. -/
def tailN2 (p : Prog) (lbl : WeakMem.AllocLabel → Option Nat) (fp ra : BitVec 64) (c0 : Ctl) (pc : Int64)
    (f : String) : ND :=
  ⟨pc, ⟨8, []⟩, fun σ c => TailJ2 p lbl fp ra f σ c ∧ LocalRun p c0 c⟩

/-- **`tail f [] a []`'s edge at `bodyN2`**: `a`'s one-word placements `vs`
(at most six) loaded into the argument registers (`getOps` into `argRegs`),
the teardown, `jmp f`; lands at `tailN2` with each word in its register. -/
theorem tail_edge2 {fr : Scc.Emit.X64.Frame} (hf : FrameOk fr) (h1 : fr.size ≤ 2 ^ 31)
    {vs : List Scc.IR.Operand} {lw : List Item} (hl : getOps fr (vs.zip Scc.Emit.X64.argRegs) = .ok lw)
    (hn : vs.length ≤ Scc.Emit.X64.argRegs.length) {f : String} {pc : Int64} {zs : List Nat}
    (hz : zs.length = (tailDirs lw (Scc.Lower.Names.user f)).length) (lab : String → Int64) {fp ra : BitVec 64}
    {is : List String} {a : At} {s : SEnv} {t : Ty} (hsa : sevalAt s a = some (t, vs.map .one)) {d : Decl}
    (hd : p.find? (·.name == f) = some d) {i : Expr → String → Nat → Option Nat}
    (hin : InLits lits a) (hpl : plLen t = some vs.length) (hmk : litMask (Scc.Lower.litAt lits a) = [true]) :
    BlkEdge p lab (-(fr.size : Int)) 16 (bodyN2 p lbl lsize i fr fp ra c0 pc (.tail f is a []) s lits cs bufs)
      ((tailDirs lw (Scc.Lower.Names.user f)).zip zs)
      (fun _ : Unit => tailN2 p lbl fp ra c0 (lab (Scc.Lower.Names.user f)) f) (fun e : Empty => e.elim) := by
  obtain ⟨rws, hlen, hdw, hoks, hvs⟩ := getOps_rw hf h1 hl hn
  have hblk := tailDirs_eq (f := Scc.Lower.Names.user f) hdw
  rw [hblk] at hz ⊢
  have hne : (tailBlk rws (Scc.Lower.Names.user f)).zip zs ≠ [] := by
    intro h
    have h' := congrArg List.length h
    simp only [List.length_zip, List.length_nil, ← hz, Nat.min_self] at h'
    rw [h'] at hz
    simp [tailBlk, tepi, epi, jmpDirs] at hz
  refine ⟨hne, tailBlk_ok (by omega) _ hoks hz, fun σ c ⟨⟨L, sm, B, hJ⟩, hfj, hc0, _⟩ => ?_⟩
  have hI := njb_iff_slot.mp hJ
  obtain ⟨ns, hns⟩ := hI.vals hsa
  obtain ⟨hst, hpc, hso, hsl, -, hbp, -, hval⟩ :=
    tail_tmpl hvs hlen lab pc (-(fr.size : Int)) σ (Scc.Lower.Names.user f) (Scc.Lower.Names.user f) hz rfl
      (Spike.Lib.Form.locOk_slotVal _ _) hns
  obtain ⟨_, he', c1, w, hr, hstep, hwl, hrep, hsm, -, -, -, hnum⟩ := hI.tail_num hsa hd hst hin hpl hmk
  cases he'
  obtain ⟨hfp, hra⟩ := hfj
  refine ⟨_, hr.trans (.single hstep), .inl ⟨(), ?_⟩⟩
  show Hit (tailN2 p lbl fp ra c0 (lab (Scc.Lower.Names.user f)) f)
    (arun lab ((tailBlk rws (Scc.Lower.Names.user f)).zip zs) ⟨pc, oR (-(fr.size : Int)), σ⟩) _
  refine ⟨hpc.symm, by rw [hso]; rfl, ⟨d, [w], hd, rfl, ?_, ?_, hsm, ?_, ?_, w, rfl, hnum⟩,
    hc0.trans (hr.trans (.single hstep))⟩
  · rw [hwl]; exact hn
  · intro j hj1 hj2
    have hjv : j < vs.length := hwl ▸ hj1
    have hjn : j < ns.length := by rw [Spike.Lib.IR.irVals_length hns]; exact hjv
    rw [hval j hjn hj2]; exact hrep j hj1 hjn
  · rw [hbp, hfp]
  · rw [hsl, hra]

end Spike.Lib.LowerX64
