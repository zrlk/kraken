/-
**The lane store as an IR step** (ISA-free; the IR side of a lane store's
segment).

`let x = xchgAt b i v` lowers to `xchgLoad d a; xchgStore a w`
(`Spike/Lib/LowerX64/LaneC2.lean`). Its IR reading over a valuation `ι` takes
the word the exchange reads, `r` (the memory side's), as an input: `d` gets
`r`, and the stored operand `w` must be valued. `NIB.xchg2` is `NJB.xchg2`
(`Spike/Lib/Src/NJBXchg2.lean`) over `ι`.

- `IRLane d w ι r o`: the lane store's step (`next (setV ι d r)`).
- `IRLane.det`: deterministic for a given read word.
- `NodeIE.xchg2`, `NIB.xchg2`: the node past the lane store at the step's
  next valuation, `x` bound to the read word `w'` that `r` represents.
-/
import Spike.Lib.IR.NodeStepB
import Spike.Lib.Src.NJBXchg2

namespace Spike.Lib.IR

open Scc.IR
open Spike.Lib.Form (irVal)
open Spike.Lib.LowerNode (setV)

/-- **A lane store's step** given the word `r` the exchange reads: the
loaded register `d` takes `r`, and the stored operand `w` is valued. -/
inductive IRLane : Reg → Operand → (Reg → Option Nat) → Nat → IROut → Prop
  | xchg {d : Reg} {w : Operand} {ι : Reg → Option Nat} {r vw : Nat} (hw : irVal ι w = some vw) :
      IRLane d w ι r (.next (setV ι d r))

/-- **A lane store's step is deterministic** for a given read word. -/
theorem IRLane.det {d : Reg} {w : Operand} {ι : Reg → Option Nat} {r : Nat} {o o' : IROut}
    (h : IRLane d w ι r o) (h' : IRLane d w ι r o') : o = o' := by
  cases h; cases h'; rfl

end Spike.Lib.IR

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm
open Spike.Lib
open Spike.Lib.Form (SEnv irVal NodeIE WordsRep)
open Spike.Lib.IR (IROut IRLane)
open Scc.Lower (LitV csAfter bufsAfter elem2)
open Scc.Sem (ValRep)

variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat}
  {lits : List (String × LitV)} {cs bufs : List (String × Nat)} {L : WeakMem.AllocLabel → Prop}
  {sm : WeakMem.Memory} {lsize : WeakMem.AllocLabel → Nat} {B : Nat}

/-- **`let x = xchgAt b i v`, the node part over `ι`** (`NodeJE.xchg2`'s
twin): at the exchange site `c1`, the lane store's step with read word `r`
(representing `w'`) gives the node at `e` with `x` bound to `w'` in `d`
(fresh for the placed operands). -/
theorem NodeIE.xchg2 {x : String} {bv i v : At} {e : Expr} {s : SEnv} {ι ι' : Scc.IR.Reg → Option Nat}
    {c1 : Ctl} {u : Ty} {w' : TermRun.Word} {d : Scc.IR.Reg} {w : Scc.IR.Operand} {r : Nat}
    (hj : NodeIE lbl (.let_ x (.xchgAt bv i v) e) s ι c1)
    (hfr : ∀ q ∈ s, ∀ pl ∈ q.2.2, ∀ o ∈ pl.opds, ∀ r', o = .reg r' → r' ≠ d)
    (hst : IRLane d w ι r (.next ι')) (hr : ValRep lbl w'.val r) :
    NodeIE lbl e ((x, u, [.one (.reg d)]) :: s) ι' ⟨e, (x, u, [w']) :: c1.env, none⟩ := by
  cases hst
  have hwr : WordsRep lbl (irVal (setV ι d r)) [w'] [.one (.reg d)] :=
    ⟨⟨r, irVal_setV_self ι d r, hr⟩, trivial⟩
  exact ⟨rfl, rfl, (hj.2.2.congr (irVal_setV_placed r hfr)).bind x rfl hwr⟩

/-- **`let x = xchgAt b i v` at its IR step** (`NJB.xchg2` over `ι`): the
node's parts at the exchange site `c1` (reached by a local run from `c`), the
read word `w'` a number of the element type `u`, represented by `r`. Then
`NIB` at `e` at the step's next valuation, with `x` bound to `w'`. -/
theorem NIB.xchg2 {x : String} {bv i v : At} {e : Expr} {s : SEnv} {ι ι' : Scc.IR.Reg → Option Nat}
    {c1 : Ctl} {u : Ty} {w' : TermRun.Word} {d : Scc.IR.Reg} {w : Scc.IR.Operand} {r : Nat}
    (hj : NodeIE lbl (.let_ x (.xchgAt bv i v) e) s ι c1) (hn : EnvLit lits c1.env)
    (hb : EnvB lits cs bufs L sm lsize c1.env) (hm : MemB L sm B) (hS : EnvSmall c1.env) (hu : elem2 u = true)
    (hw : IsNum w')
    (hfr : ∀ q ∈ s, ∀ pl ∈ q.2.2, ∀ o ∈ pl.opds, ∀ r', o = .reg r' → r' ≠ d)
    (hst : IRLane d w ι r (.next ι')) (hr : ValRep lbl w'.val r) :
    NIB p lbl ((x, .leaf none) :: lits) (csAfter x cs (.xchgAt bv i v)) (bufsAfter x cs bufs (.xchgAt bv i v))
      L sm lsize B e ((x, u, [.one (.reg d)]) :: s) ι' ⟨e, (x, u, [w']) :: c1.env, none⟩ :=
  ⟨_, .refl _, NodeIE.xchg2 hj hfr hst hr, envLit_xchgAt hn hu hw,
    hb.cons (SliceL.leaf _ _) (by rintro _ (h | h) <;> cases h) (by intro _ _ h; cases h), hm,
    EnvSmall.cons hS (WordsSmall.isNum hw)⟩

end Spike.Lib.LowerNode
