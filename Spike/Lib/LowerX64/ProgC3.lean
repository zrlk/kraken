/-
**Compiled blocks with tail calls, one segment each by rank** (x86-64):
the code facts of a block whose body may end in tail calls (`FnCode3`,
`FnCode2`'s without its no-tail field), its function segment at a context
(`FnSpecC3`: `FnSpecC2`'s premises and the tail blocks' write premise
`hWt`, the same exits), and every block's segment by strong induction on a
rank (`fnSpecC3_allR`, `SegWS.rank`): a tail call to a block of rank at
most the caller's is an entry of the same graph, a plain call's callee has
a lower rank.

- `FnCode3`, `FnCode3.ofC2`, `entryN3`, `ProEdge3`, `proSeg3`: the code
  facts, an `Accepted2` block's, the body's entry node, the prologue's edge
  and segment (as `FnCode2`'s);
- `FnPre3`: a function segment's premises at a context;
- `BodySpecC3`, `bodySpecC3_of`: the body's segment to `ExitC3SL`
  (`body3_segS_ofSL`) from the context's construct premises and the walk's
  tail facts;
- `FnSpecC3`, `fnSeg3_of_body`: the function's segment, the prologue then
  the body;
- `tailN2_at`: a tail exit at the callee's label in the caller's region;
- `NeedRoomX.tail`: a tail callee's stack room is the caller's;
- `Ent3`, `fnSpecC3_allR`: every block's `FnSpecC3`, the tail exits by
  `htail` (an entry of rank at most the caller's, the same return type).
-/
import Spike.Lib.LowerX64.ProgC2
import Spike.Lib.LowerX64.Body3SegSL
import Spike.Lib.SegSCfg
import Spike.Lib.LowerX64.CalleeRoom

namespace Spike.Lib.LowerX64

open CoreLang CoreTerm
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Spike.Lib Spike.Lib.X64
open Spike.Lib.X64.Flow (prologueIn prologue_seg_ofW XProW xStSlots xS1 xFrRegs)
open Scc.Lower.InvX64
open Scc.Cert.Rt.X64 (Lays endOf)
open Spike.Lib.LowerNode
open Spike.Lib.LowerShape (lowerC2 Res2)


section ProgC3

variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat} {lsize : WeakMem.AllocLabel → Nat}
  {ms : List TermRun.Frame → MemSide isa}
  {exe : _root_.Executable} [Kraken.Executable.ValidLayout exe] {cells : List (Directive × Nat)}
  {endPc : Int64} {W : FragS isa} {K : State → State → Prop}

/-- **A compiled block's code facts** at the cells `cells` laid out in
`exe` (ending at `endPc`), the code predicates `Cd ra` at each return
address `ra` with `RaOk ra`, the immediates `i` and the walk predicate
`T`: its lowering context `lcx` (calls plain, `hfrm`), call predicate
`Bl ra`, frame `fr`, label and prologue (its cells' sizes `zl` … `zs`) with
its spill `ps` (each a cell of the frame, `hps`), its body's closed form `r`
from the environment `env` (fresh from `0`) and its code at each `ra` (the
entry block's label counter `kk`), the lowering walk's facts, the literal
walk's from `lits` (every `ret` of it at the return type's layout,
`hretL`, every call at its callee's parameter layout, `hcallL`), the pairs'
counts and the lane stores' range; the parameter's word count
`na` with the environment, layouts and spill at it. -/
structure FnCode3 (exe : _root_.Executable) (cells : List (Directive × Nat)) (endPc : Int64)
    (RaOk : BitVec 64 → Prop) (Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop)
    (i : Expr → String → Nat → Option Nat) (T : Expr → Prop) (d : Decl) where
  lcx : Scc.Lower.Ctx
  Bl : BitVec 64 → Int64 → Nat → Label → Nat → Prop
  fr : Scc.Emit.X64.Frame
  fn : Label
  entry : Label
  zl : Nat
  zf : Nat
  z1 : Nat
  z2 : Nat
  zs : Nat
  kp : Nat
  env : Scc.Lower.Env
  r : Res2
  kk : Nat
  ps : List (Reg64 × Int64 × Nat)
  lits : List (String × Scc.Lower.LitV)
  hf : FrameOk fr
  /-- No device registers (`IR.Func.devRegs`): every load is the plain `mov` of its width. -/
  hdv : fr.devRegs = []
  h1 : fr.size ≤ 2 ^ 31
  h16 : fr.size % 16 = 0
  hp : Lays exe cells kp
  hend : endPc = endOf exe cells kp
  hfn : fn = Scc.Lower.Names.user d.name
  hpro : prologueIn cells fn (Scc.Emit.X64.labelOf fr.fn "chk") entry (Int64.ofInt fr.size)
    (Int64.ofNat Scc.IR.Tcb.stackLimit) (proL fr) zl zf z1 z2 zs ps = true
  hps : ∀ q ∈ ps, offOk (-8 - (Int64.ofInt fr.size).toInt) 0 (-8 + q.2.1.toInt) = true
  hfrm : lcx.frames = none
  hr : lowerC2 lcx env 0 "entry" 0 d.body = some r
  hfr : Fresh env 0
  hCd : ∀ ra, RaOk ra → ∀ pc blk, Cd ra pc blk → CdOf exe endPc pc blk
  hcode : ∀ ra, RaOk ra → CodeC2 fr (Cd ra) (Bl ra) kk ((_root_.Executable.labels exe).label entry) r.insts r.term
  hbl : ∀ ra, RaOk ra → BlocksCodeC2 fr (Cd ra) (Bl ra) (_root_.Executable.labels exe).label r.blocks
  hWk : ∀ q ∈ lowerEnvs2 lcx env 0 d.body, ImmIn i (ofEnv2 q.2.1) q.1 ∧ T q.1 ∧ EnvTy2 q ∧ GrpL q.2.1 ∧
    LocBaseRegAt (ofEnv2 q.2.1) q.1
  hlit : ∀ q ∈ Scc.Lower.litWalk2 lcx.prog lits d.body, LitPt q
  hretL : ∀ a lits', (.ret a, lits') ∈ Scc.Lower.litWalk2 lcx.prog lits d.body →
    (Scc.Lower.litAt lits' a).erase = Scc.Lower.shapeOf d.retTy
  hcallL : ∀ q ∈ Scc.Lower.litWalk2 lcx.prog lits d.body, CallLk lcx.prog q
  hcnt : Scc.Lower.countsB lcx.prog [] [] lits d.body = true
  hxchg : xchgsB [] [] d.body = true
  /-- The parameter's word count: the body's environment (`env2`) and the literal walk's start
  (`params2`, `shapeOf`) are the parameter's, the prologue's spill its registers'. -/
  na : Nat
  henv : env = Spike.Lib.LowerShape.env2 d na
  hlits : lits = (Scc.Lower.params2 d).map (·, Scc.Lower.shapeOf d.argTy)
  hsp : ∃ zs, Scc.Cert.Code1X64.spills fr (Spike.Lib.LowerShape.paramsR d na) zs = some ps

/-- **The body's entry node** of a compiled block (code facts `c`) at a
context: `bodyN2` at the entry label, the body, its environment and
literals, no known values or buffers, the thread pointer `tp`. -/
abbrev entryN3 (p : Prog) (lbl : WeakMem.AllocLabel → Option Nat) (lsize : WeakMem.AllocLabel → Nat)
    {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    (c : FnCode3 exe cells endPc RaOk Cd i T d) (fp ra : BitVec 64) (tp : UInt64) (c0 : Ctl) : ND :=
  (bodyN2 p lbl lsize i c.fr fp ra c0 ((_root_.Executable.labels exe).label c.entry) d.body (ofEnv2 c.env)
    c.lits [] []).withTp tp

/-- **The prologue's edge into the body** (`prologue_seg_ofW`'s `hedge`
at the body's entry node): at each entry state of `J`, the stack limit's
cell (off the `%fs` base) readable and unmapped in `F`, every limit value
below the new `%rsp`, and after the check, the frame's set-up and the spill
`ps`, the body's entry node's invariant at the slots shifted to the frame
pointer (`shSl`). -/
def ProEdge3 (p : Prog) (lbl : WeakMem.AllocLabel → Option Nat) (lsize : WeakMem.AllocLabel → Nat)
    (ms : MemSide isa) (F : MachineData → Prop) {RaOk : BitVec 64 → Prop}
    {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    (c : FnCode3 exe cells endPc RaOk Cd i T d) (fp ra : BitVec 64) (tp : UInt64) (c0 : Ctl)
    (J : AS → Ctl → Prop) : Prop :=
  ∀ σ c', J σ c' →
    (σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec).toNat % 8 = 0 ∧
    ms.rt (σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec).toNat ∧
    ms.mp ⟨σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec, 8⟩ false ∧
    (∀ m, F m → Mem.loadInt m.dmem (σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec) 8
      = none) ∧
    ∀ v : Val, ms.G ⟨σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec, 8⟩ v →
      (v.setWidth 64).toNat ≤ (σ.regs.rsp.toBitVec - 8#64 - (Int64.ofInt c.fr.size).toBitVec).toNat ∧
      ∀ σ' : AS, σ'.regs = xFrRegs (Int64.ofInt c.fr.size) (v.setWidth 64) σ.regs →
        σ'.slot = xStSlots σ'.regs c.ps (xS1 σ).slot →
        (entryN3 p lbl lsize c fp ra tp c0).J { σ' with slot := shSl σ'.slot } c'

/-- **The prologue at a compiled block's label**: `prologue_seg_ofW` into
the body's entry node, at the frame `fr.size` and the spill `ps`, the
entry node in the rebased region `rbR R` (`at_rbR`). -/
theorem proSeg3 {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    (c : FnCode3 exe cells endPc RaOk Cd i T d) {R : Region} {F : MachineData → Prop}
    (hF : FStable R F) (hR : R.OK) (hlo : R.lo ≤ -8 - (c.fr.size : Int)) (hhi : 0 ≤ R.hi)
    {W₀ : Frag isa} {ms0 : MemSide isa} {J : AS → Ctl → Prop}
    {fp ra : BitVec 64} {tp : UInt64} {c0 : Ctl}
    (hWpro : XProW W₀ K exe endPc R F ms0 ((_root_.Executable.labels exe).label c.fn) (Int64.ofInt c.fr.size)
      (Int64.ofNat Scc.IR.Tcb.stackLimit) (proL c.fr) c.zl c.zf c.z1 c.z2 c.zs c.ps J)
    (hedge : ProEdge3 p lbl lsize ms0 F c fp ra tp c0 J) :
    SegW W₀ K p lbl ms0 (At exe endPc R F ⟨(_root_.Executable.labels exe).label c.fn, ⟨0, []⟩, J⟩)
      (At exe endPc (rbR R) F (entryN3 p lbl lsize c fp ra tp c0)) := by
  have h1 := c.h1
  have hZ : (Int64.ofInt c.fr.size).toInt = c.fr.size := toInt_ofInt_small (by omega) (by omega)
  exact (prologue_seg_ofW (nb := ⟨(_root_.Executable.labels exe).label c.entry,
      Spike.Lib.X64.Flow.oF (Int64.ofInt c.fr.size), fun σ c' =>
        (entryN3 p lbl lsize c fp ra tp c0).J { σ with slot := shSl σ.slot } c'⟩)
    c.hp c.hend c.hpro (by rw [hZ]; omega) hF hR (by rw [hZ]; exact hlo) hhi c.hps rfl
    (by simp [SO.le, lk]) hWpro (fun σ c' hJ => (hedge σ c' hJ).2)
    (hfs8 := fun σ c' hJ => (hedge σ c' hJ).1)).mono_post fun _ _ h =>
      at_rbR (J' := (entryN3 p lbl lsize c fp ra tp c0).J)
        (by show -8 - _ = _; rw [hZ]) (by simp [SO.get, lk]) (fun _ _ h => h) h

/-- **An `Accepted2` block's code facts are a tail block's** (the no-tail
field dropped). -/
def FnCode3.ofC2 {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    (c : FnCode2 exe cells endPc RaOk Cd i T d) : FnCode3 exe cells endPc RaOk Cd i T d :=
  { c with }

/-- **Code facts without tail calls on the walk are `FnCode2`'s** (the
`hnt` field). -/
abbrev FnCode3.toC2 {exe : _root_.Executable} {cells : List (Directive × Nat)} {endPc : Int64}
    {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    (c : FnCode3 exe cells endPc RaOk Cd i T d) (hnt : ∀ f is a ts, ¬ T (.tail f is a ts)) :
    FnCode2 exe cells endPc RaOk Cd i T d :=
  { c with hnt }

/-- **A function segment's premises at a context** (code facts `c`):
`FnSpecC2`'s (the context `CxOk`, the return address `RaOk`, the region,
the fragment `W₀` inside `W` at `fs`, the ghosts `G0` closed under the
frame runs, the blocks' write premises, the aborts in `Ab`, the ghost, the
prologue's), and the tail blocks' write premise `hWt`. -/
structure FnPre3 (W : FragS isa) (K : State → State → Prop) (p : Prog) (lbl : WeakMem.AllocLabel → Option Nat)
    (lsize : WeakMem.AllocLabel → Nat) (ms : List TermRun.Frame → MemSide isa) {RaOk : BitVec 64 → Prop}
    {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    (CxOk : Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop)
    (c : FnCode3 exe cells endPc RaOk Cd i T d) (R : Region) (F : MachineData → Prop) (fs : List TermRun.Frame)
    (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop) (Ab : FragS isa) (W₀ : Frag isa)
    (J : AS → Ctl → Prop) (c0 : Ctl) : Prop where
  hcx : CxOk R F fs fp ra tp G0 Ab
  hra : RaOk ra
  hF : FStable R F
  hR : R.OK
  hlo : R.lo ≤ -8 - (c.fr.size : Int)
  hhi : 8 ≤ R.hi
  hW₀ : ∀ s c, W₀ s c → W s c fs
  hG0 : ∀ c c', G0 c → FrameRunM p (c, fs) (c', fs) → G0 c'
  hW : ∀ c0, G0 c0 → ∀ pc t s lits cs bufs blk, SubCd (Cd ra) pc blk → Kind2 c.fr blk →
    BlkW W₀ K exe endPc (rbR R) F (bodyN2 p lbl lsize i c.fr fp ra c0 pc t s lits cs bufs) blk
  hWp : ∀ c0, G0 c0 → ∀ pc t s lits cs bufs k blk, SubCd (Cd ra) pc blk → Kind2 c.fr blk → blk.length ≤ 1 →
    BlkW W₀ K exe endPc (rbR R) F (pendN2 p lbl lsize i c.fr fp ra c0 pc t s lits cs bufs k) blk
  hWt : ∀ c0, G0 c0 → ∀ pc f is a s lits cs bufs lw zs,
    SubCd (Cd ra) pc ((tailDirs lw (Scc.Lower.Names.user f)).zip zs) →
    zs.length = (tailDirs lw (Scc.Lower.Names.user f)).length →
    (∃ ws : List Scc.IR.Operand, ws.length ≤ 6 ∧ getOps c.fr (ws.zip Scc.Emit.X64.argRegs) = .ok lw) →
    BlkW W₀ K exe endPc (rbR R) F (bodyN2 p lbl lsize i c.fr fp ra c0 pc (.tail f is a []) s lits cs bufs)
      ((tailDirs lw (Scc.Lower.Names.user f)).zip zs)
  hab : ∀ c0, G0 c0 → ∀ s c',
    At exe endPc (rbR R) F (abortN2 i T p lbl c.fr (_root_.Executable.labels exe).label fp ra c0) s c' →
      Ab s c' fs
  hg0 : G0 c0
  hpro : XProW W₀ K exe endPc R F (ms fs) ((_root_.Executable.labels exe).label c.fn) (Int64.ofInt c.fr.size)
    (Int64.ofNat Scc.IR.Tcb.stackLimit) (proL c.fr) c.zl c.zf c.z1 c.z2 c.zs c.ps J
  hedge : ProEdge3 p lbl lsize (ms fs) F c fp ra tp c0 J

/-- **A tail block's function segment** (code facts `c`): from its label
at any frames `fs` (`%rsp` at 0, the entry invariant `J`) meeting
`FnPre3` to its returns' exits (`ExitC2SL`) in `rbR R`, as `FnSpecC2`. -/
def FnSpecC3 (W : FragS isa) (K : State → State → Prop) (p : Prog) (lbl : WeakMem.AllocLabel → Option Nat)
    (lsize : WeakMem.AllocLabel → Nat) (ms : List TermRun.Frame → MemSide isa) {RaOk : BitVec 64 → Prop}
    {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    (CxOk : Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop)
    (c : FnCode3 exe cells endPc RaOk Cd i T d) : Prop :=
  ∀ (R : Region) (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64)
    (G0 : Ctl → Prop) (Ab : FragS isa) (W₀ : Frag isa) (J : AS → Ctl → Prop) (c0 : Ctl),
    FnPre3 W K p lbl lsize ms CxOk c R F fs fp ra tp G0 Ab W₀ J c0 →
    SegWS W K p lbl ms ((At exe endPc R F ⟨(_root_.Executable.labels exe).label c.fn, ⟨0, []⟩, J⟩).at fs)
      (ExitC2SL p lbl exe endPc (rbR R) F fp ra tp c0 fs d.retTy Ab)

/-- **A tail block's body segment** (code facts `c`): from the body's
entry node at a context meeting `FnPre3` to its exits, its returns' or its
tail calls' (`ExitC3SL`). -/
def BodySpecC3 (W : FragS isa) (K : State → State → Prop) (p : Prog) (lbl : WeakMem.AllocLabel → Option Nat)
    (lsize : WeakMem.AllocLabel → Nat) (ms : List TermRun.Frame → MemSide isa) {RaOk : BitVec 64 → Prop}
    {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    (CxOk : Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop)
    (c : FnCode3 exe cells endPc RaOk Cd i T d) : Prop :=
  ∀ (R : Region) (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64)
    (G0 : Ctl → Prop) (Ab : FragS isa) (W₀ : Frag isa) (J : AS → Ctl → Prop) (c0 : Ctl),
    FnPre3 W K p lbl lsize ms CxOk c R F fs fp ra tp G0 Ab W₀ J c0 →
    SegWS W K p lbl ms ((At exe endPc (rbR R) F (entryN3 p lbl lsize c fp ra tp c0)).at fs)
      (ExitC3SL p lbl exe endPc (rbR R) F fp ra tp c0 fs d.retTy Ab T)

/-- **A tail block's function segment to its body's exits**: the prologue
(`proSeg3`) then the body's segment. -/
theorem fnSeg3_of_body {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    {CxOk : Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop}
    (c : FnCode3 exe cells endPc RaOk Cd i T d) (hb : BodySpecC3 W K p lbl lsize ms CxOk c)
    {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64}
    {G0 : Ctl → Prop} {Ab : FragS isa} {W₀ : Frag isa} {J : AS → Ctl → Prop} {c0 : Ctl}
    (h : FnPre3 W K p lbl lsize ms CxOk c R F fs fp ra tp G0 Ab W₀ J c0) :
    SegWS W K p lbl ms ((At exe endPc R F ⟨(_root_.Executable.labels exe).label c.fn, ⟨0, []⟩, J⟩).at fs)
      (ExitC3SL p lbl exe endPc (rbR R) F fp ra tp c0 fs d.retTy Ab T) :=
  (SegWS.liftS fs (proSeg3 c h.hF h.hR h.hlo (by have := h.hhi; omega) h.hpro h.hedge) h.hW₀).seq
    (hb R F fs fp ra tp G0 Ab W₀ J c0 h)

omit [Kraken.Executable.ValidLayout exe] in
/-- **A tail block's body segment from the context's construct premises**
(`body3_segS_ofSL` in the rebased region, as `bodySpecC2_of`): the plain
calls, lane stores, buffers and prints in `rbR R` (`hcon`), and the walk's
facts at a tail call (`hT`: no type arguments, the callee declared with an
`Int` parameter; `htailL`: its layout the callee's; `htailN`: its operand
at most one word). -/
theorem bodySpecC3_of {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    {CxOk : Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop}
    (c : FnCode3 exe cells endPc RaOk Cd i T d)
    (hT : ∀ f is a ts, T (.tail f is a ts) → ts = [] ∧ (∃ d, p.find? (·.name == f) = some d ∧ d.argTy = .int))
    (htailL : ∀ q ∈ Scc.Lower.litWalk2 c.lcx.prog c.lits d.body, Spike.Lib.LowerNode.TailLk p q)
    (htailN : ∀ q ∈ lowerEnvs2 c.lcx c.env 0 d.body, TailLen1 q)
    (hcon : ∀ R F fs fp ra tp G0 Ab, CxOk R F fs fp ra tp G0 Ab → RaOk ra →
      CallC2 p lbl lsize c.lcx c.fr (Cd ra) (c.Bl ra) exe endPc (rbR R) F W K ms fp ra tp fs G0 i T Ab
        (RetLk d.retTy) ∧
      LaneC p lbl lsize c.lcx c.fr (Cd ra) (c.Bl ra) exe endPc (rbR R) F W K ms fp ra tp fs G0 i T Ab ∧
      NewBufC p lbl lsize c.lcx c.fr (Cd ra) (c.Bl ra) exe endPc (rbR R) F W K ms fp ra tp fs G0 i T Ab
        (RetLk d.retTy) ∧
      PrintCallC p lbl lsize c.lcx c.fr (Cd ra) (c.Bl ra) exe endPc (rbR R) F W K ms fp ra tp fs G0 i T Ab) :
    BodySpecC3 W K p lbl lsize ms CxOk c := by
  intro R F fs fp ra tp G0 Ab W₀ J c0 h
  obtain ⟨hcall, hlane, hbuf, hprint⟩ := hcon R F fs fp ra tp G0 Ab h.hcx h.hra
  obtain ⟨hF', hR', hlo', hhi'⟩ := rbR_facts h.hF h.hR h.hlo h.hhi
  have hCd := c.hCd ra h.hra
  exact body3_segS_ofSL c.hf c.h1 hF' hR' hlo' hhi' hCd h.hW₀ h.hG0 h.hW h.hWt c.hfrm d.retTy hcall hlane hbuf
    hprint (addC2_of c.hf c.h1 hF' hR' hlo' hhi' hCd h.hW₀ h.hW h.hWp h.hab c.lcx tp)
    (subC2_of c.hf c.h1 hF' hR' hlo' hhi' hCd h.hW₀ h.hW h.hWp c.lcx tp)
    (pureMv2_of c.lcx tp) (splitMv2_of c.lcx tp) (unpackMv2_of c.lcx tp)
    (ifC2_of c.hf c.h1 hF' hR' hlo' hhi' hCd h.hW₀ h.hW c.lcx tp) hT
    d.body c.env 0 "entry" 0 c.r c.kk _ c.lits [] [] c.hr c.hfr (c.hcode ra h.hra) (c.hbl ra h.hra) c.hWk
    (fun q hq => ⟨c.hlit q hq, c.hcallL q hq⟩) c.hretL htailL htailN c.hcnt c.hxchg c0 h.hg0

omit [Kraken.Executable.ValidLayout exe] in
/-- **A tail exit is at the callee's label in the caller's region**
(`at_of_rbR`): `tailN2`'s node in `rbR R` (`%rsp` at the return address,
offset `8`) is the label's node in `R` at offset `0`, its invariant read
at the cells shifted back (`shSl`). -/
theorem tailN2_at {R : Region} {F : MachineData → Prop} {fp ra : BitVec 64} {c0 : Ctl} {pc : Int64} {g : String}
    {tp : UInt64} {s : State} {c : Ctl}
    (h : At exe endPc (rbR R) F ((tailN2 p lbl fp ra c0 pc g).withTp tp) s c) :
    At exe endPc R F ⟨pc, ⟨0, []⟩, fun σ c => ((tailN2 p lbl fp ra c0 pc g).withTp tp).J
      { σ with slot := shSl σ.slot } c⟩ s c :=
  at_of_rbR (sp := 8) (fun _ _ h => h) h

/-- **A tail callee's room is the caller's** (a tail call pops the frame,
so the callee's entry stack pointer is the caller's): the caller `f`'s room
at `lo`, the callee `g` with a row whose need is at most `f`'s (the stack
need table's tail edge, `ng ≤ nf`). -/
theorem NeedRoomX.tail {tbl : List Scc.Cert.NeedX64.Row} {f g : String} {s : Nat} {lo : Int}
    (h : NeedRoomX tbl f s lo) {ag : String} {fg ng : Nat}
    (hg : Scc.Cert.NeedX64.row? tbl g = some (ag, fg, ng))
    (hle : ∀ af ff nf, Scc.Cert.NeedX64.row? tbl f = some (af, ff, nf) → ng ≤ nf) : NeedRoomX tbl g s lo := by
  obtain ⟨a, ff, n, hr, hlo⟩ := h
  have := hle a ff n hr
  exact ⟨ag, fg, ng, hg, by omega⟩

/-- **An entry of the ranked graph**: a block (index `j`, declaration `d`)
at a context, a fragment `W₀`, an entry invariant `J` and a ghost `c0`. -/
structure Ent3 (P : Prog) where
  j : Nat
  d : Decl
  hd : P[j]? = some d
  R : Region
  F : MachineData → Prop
  fs : List TermRun.Frame
  fp : BitVec 64
  ra : BitVec 64
  tp : UInt64
  G0 : Ctl → Prop
  Ab : FragS isa
  W₀ : Frag isa
  J : AS → Ctl → Prop
  c0 : Ctl

/-- **Every tail block is one segment, by rank**: the `j`th block of `P`
with its contexts `CxOk j` and walk predicate `T j`, its body's segment
(`hbody`, e.g. `bodySpecC3_of`) from the blocks of lower rank, and each
tail exit (at the callee's label, `tailN2`, the ghost run on from the
block's, at a tail call of the block's walk) an entry of a block of rank at most its own with the same return
type at the same context (`htail`: the callee's premises and entry
invariant, its ghost run on from the caller's). By `SegWS.rank` at the
rank `rk`. -/
theorem fnSpecC3_allR {P : Prog} {RaOk : BitVec 64 → Prop}
    {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Nat → Expr → Prop}
    {CxOk : Nat → Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop}
    (hcode : ∀ (j : Nat) d, P[j]? = some d → FnCode3 exe cells endPc RaOk Cd i (T j) d) (rk : Nat → Nat)
    (hbody : ∀ (j : Nat) d (hd : P[j]? = some d),
      (∀ (j' : Nat) d' (hd' : P[j']? = some d'), rk j' < rk j →
        FnSpecC3 W K p lbl lsize ms (CxOk j') (hcode j' d' hd')) →
      BodySpecC3 W K p lbl lsize ms (CxOk j) (hcode j d hd))
    (htail : ∀ (j : Nat) d (hd : P[j]? = some d) R F fs fp ra tp G0 Ab W₀ J c0,
      FnPre3 W K p lbl lsize ms (CxOk j) (hcode j d hd) R F fs fp ra tp G0 Ab W₀ J c0 →
      ∀ c0' g is a s c, T j (.tail g is a []) → FrameRunM p (c0, fs) (c0', fs) →
        At exe endPc (rbR R) F
          ((tailN2 p lbl fp ra c0' ((_root_.Executable.labels exe).label (Scc.Lower.Names.user g)) g).withTp tp)
          s c →
        ∃ (j' : Nat) (d' : Decl) (hd' : P[j']? = some d') (J' : AS → Ctl → Prop) (c0'' : Ctl),
          rk j' ≤ rk j ∧ d'.retTy = d.retTy ∧ FrameRunM p (c0, fs) (c0'', fs) ∧
          FnPre3 W K p lbl lsize ms (CxOk j') (hcode j' d' hd') R F fs fp ra tp G0 Ab (fun s c => W s c fs) J'
            c0'' ∧
          At exe endPc R F ⟨(_root_.Executable.labels exe).label (hcode j' d' hd').fn, ⟨0, []⟩, J'⟩ s c) :
    ∀ (j : Nat) d (hd : P[j]? = some d), FnSpecC3 W K p lbl lsize ms (CxOk j) (hcode j d hd) := by
  let N : Ent3 P → FragS isa := fun e s c fs' =>
    FnPre3 W K p lbl lsize ms (CxOk e.j) (hcode e.j e.d e.hd) e.R e.F e.fs e.fp e.ra e.tp e.G0 e.Ab e.W₀ e.J e.c0 ∧
      (At exe endPc e.R e.F ⟨(_root_.Executable.labels exe).label (hcode e.j e.d e.hd).fn, ⟨0, []⟩, e.J⟩).at e.fs
        s c fs'
  let X : Ent3 P → FragS isa := fun e =>
    ExitC2SL p lbl exe endPc (rbR e.R) e.F e.fp e.ra e.tp e.c0 e.fs e.d.retTy e.Ab
  have hr := SegWS.rank (W := W) (K := K) (p := p) (lbl := lbl) (ms := ms) (fun e : Ent3 P => rk e.j) N X
    fun e ih => by
      rcases Classical.em (FnPre3 W K p lbl lsize ms (CxOk e.j) (hcode e.j e.d e.hd) e.R e.F e.fs e.fp e.ra e.tp
        e.G0 e.Ab e.W₀ e.J e.c0) with hpre | hpre
      · have hb := hbody e.j e.d e.hd fun j' d' hd' hlt R F fs fp ra tp G0 Ab W₀ J c0 hp =>
          (ih ⟨j', d', hd', R, F, fs, fp, ra, tp, G0, Ab, W₀, J, c0⟩ hlt).mono_pre fun _ _ _ hx => ⟨hp, hx⟩
        refine ((fnSeg3_of_body (hcode e.j e.d e.hd) hb hpre).mono_pre fun _ _ _ hx => hx.2).mono_post
          fun s c fs' hx => ?_
        rcases hx with hx | ⟨hfs, c0', g, is, a, hTg, hrun, hat⟩
        · exact .inr hx
        · obtain ⟨j', d', hd', J', c0'', hrk, hret, hrun', hpre', hat'⟩ :=
            htail e.j e.d e.hd e.R e.F e.fs e.fp e.ra e.tp e.G0 e.Ab e.W₀ e.J e.c0 hpre c0' g is a s c hTg hrun hat
          refine .inl ⟨⟨j', d', hd', e.R, e.F, e.fs, e.fp, e.ra, e.tp, e.G0, e.Ab, fun s c => W s c e.fs, J', c0''⟩, hrk,
            fun s c fs h => ?_, hpre', hat', hfs⟩
          have h' : ExitC2SL p lbl exe endPc (rbR e.R) e.F e.fp e.ra e.tp c0'' e.fs e.d.retTy e.Ab s c fs := by
            rw [← hret]; exact h
          exact ExitC2SL.trans hrun' s c fs h'
      · exact SegWS.empty fun _ _ _ hx => hpre hx.1
  intro j d hd R F fs fp ra tp G0 Ab W₀ J c0 hpre
  exact (hr ⟨j, d, hd, R, F, fs, fp, ra, tp, G0, Ab, W₀, J, c0⟩).mono_pre fun _ _ _ hx => ⟨hpre, hx⟩

end ProgC3

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.bodySpecC3_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.bodySpecC3_of

/-- info: 'Spike.Lib.LowerX64.fnSpecC3_allR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.fnSpecC3_allR
