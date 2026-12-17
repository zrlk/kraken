/-
**A tail exit is a callee's entry** (x86-64): at a tail call's exit
(`tailN2`, in the caller's rebased region) from a block with its premises
(`FnPre3`), the callee's premises at the same context and its entry node at
its label in the caller's region (`fnSpecC3_allR`'s `htail`), for a callee
with an `Int` parameter.

- `tailJ3`: the callee's entry invariant, the tail exit's read at the cells
  shifted back (`shSl`) and pinned at one control;
- `fnPre3_tail`: the callee's `FnPre3` at `tailJ3`, the ghost run on to the
  callee's entry control and the entry node, from the callee's code facts,
  its context, frame room and block premises, its prologue at `tailJ3` and
  the stack limit's facts there.
-/
import Spike.Lib.LowerX64.ProEdge3Of

namespace Spike.Lib.LowerX64

open CoreLang CoreTerm
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Spike.Lib Spike.Lib.X64
open Spike.Lib.X64.Flow (XProW)
open Scc.Lower.InvX64
open Spike.Lib.LowerNode
open Spike.Lib.X64.Flow.Ret0 (LimOk)

section TailPre3

variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat} {lsize : WeakMem.AllocLabel → Nat}
  {ms : List TermRun.Frame → MemSide isa}
  {exe : _root_.Executable} [Kraken.Executable.ValidLayout exe] {cells : List (Directive × Nat)}
  {endPc : Int64} {W : FragS isa} {K : State → State → Prop}

/-- **A tail callee's entry invariant**: the tail exit's (`tailN2` at the
callee's label `pc`, the thread pointer `tp`) read at the cells shifted
back (`shSl`, as `tailN2_at`), its control pinned at `cc`, `%rsp` at the
region `R`'s offset `0` and the frame condition `F` inhabited (as
`calleeJSO`). -/
def tailJ3 (p : Prog) (lbl : WeakMem.AllocLabel → Option Nat) (fp ra : BitVec 64) (c0 : Ctl) (pc : Int64)
    (g : String) (tp : UInt64) (cc : Ctl) (R : Region) (F : MachineData → Prop) : AS → Ctl → Prop :=
  fun σ c => c = cc ∧ ((tailN2 p lbl fp ra c0 pc g).withTp tp).J { σ with slot := shSl σ.slot } c ∧
    SORel R ⟨0, []⟩ σ.regs ∧ ∃ m, F m

omit [Kraken.Executable.ValidLayout exe] in
/-- **A tail exit is the callee's entry with its premises**: at a tail
exit to `g` (the ghost run on from the caller's, `hrun`) of a block with
its premises `hpre`, for the callee `dg` found for `g` with an `Int`
parameter (`hint`, its code facts `c'` at `env2 dg 1`, the entry's
layouts and its spill; the exit's argument one number, `TailJ2`'s): the
callee's `FnPre3` at the caller's context data (its context `hcx`, frame
room `hlo`, block premises `hW`, `hWp`, `hWt`, `hab`, prologue `hpro` at
`tailJ3` and the stack limit's facts `hlim` there), the ghost run on to
the callee's entry control, and the entry node at the callee's label in
the caller's region. -/
theorem fnPre3_tail {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T T' : Expr → Prop} {d dg : Decl}
    {CxOk CxOk' : Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop}
    {c : FnCode3 exe cells endPc RaOk Cd i T d} (c' : FnCode3 exe cells endPc RaOk Cd i T' dg)
    {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64}
    {G0 : Ctl → Prop} {Ab : FragS isa} {W₀ : Frag isa} {J : AS → Ctl → Prop} {c0 : Ctl}
    (hpre : FnPre3 W K p lbl lsize ms CxOk c R F fs fp ra tp G0 Ab W₀ J c0)
    {c0' : Ctl} {g : String} {s : State} {cc : Ctl} (hrun : FrameRunM p (c0, fs) (c0', fs))
    (hat : At exe endPc (rbR R) F
      ((tailN2 p lbl fp ra c0' ((_root_.Executable.labels exe).label (Scc.Lower.Names.user g)) g).withTp tp) s cc)
    (hf : p.find? (·.name == g) = some dg) (hint : dg.argTy = .int)
    (henv : c'.env = Spike.Lib.LowerShape.env2 dg 1)
    (hlits : c'.lits = (Scc.Lower.params2 dg).map (·, Scc.Lower.shapeOf dg.argTy)) {zs : List Nat}
    (hs : Scc.Cert.Code1X64.spills c'.fr (Spike.Lib.LowerShape.paramsR dg 1) zs = some c'.ps)
    (hcx : CxOk' R F fs fp ra tp G0 Ab) (hlo : R.lo ≤ -8 - (c'.fr.size : Int))
    {W₀' : Frag isa} (hW₀' : ∀ s c, W₀' s c → W s c fs)
    (hW : ∀ c0, G0 c0 → ∀ pc t s lits cs bufs blk, SubCd (Cd ra) pc blk → Kind2 c'.fr blk →
      BlkW W₀' K exe endPc (rbR R) F (bodyN2 p lbl lsize i c'.fr fp ra c0 pc t s lits cs bufs) blk)
    (hWp : ∀ c0, G0 c0 → ∀ pc t s lits cs bufs k blk, SubCd (Cd ra) pc blk → Kind2 c'.fr blk →
      blk.length ≤ 1 →
      BlkW W₀' K exe endPc (rbR R) F (pendN2 p lbl lsize i c'.fr fp ra c0 pc t s lits cs bufs k) blk)
    (hWt : ∀ c0, G0 c0 → ∀ pc f is a s lits cs bufs lw zs,
      SubCd (Cd ra) pc ((tailDirs lw (Scc.Lower.Names.user f)).zip zs) →
      zs.length = (tailDirs lw (Scc.Lower.Names.user f)).length →
      (∃ ws : List Scc.IR.Operand, ws.length ≤ 6 ∧ getOps c'.fr (ws.zip Scc.Emit.X64.argRegs) = .ok lw) →
      BlkW W₀' K exe endPc (rbR R) F (bodyN2 p lbl lsize i c'.fr fp ra c0 pc (.tail f is a []) s lits cs bufs)
        ((tailDirs lw (Scc.Lower.Names.user f)).zip zs))
    (hab : ∀ c0, G0 c0 → ∀ s c'',
      At exe endPc (rbR R) F (abortN2 i T' p lbl c'.fr (_root_.Executable.labels exe).label fp ra c0) s c'' →
        Ab s c'' fs)
    (hpro : XProW W₀' K exe endPc R F (ms fs) ((_root_.Executable.labels exe).label c'.fn)
      (Int64.ofInt c'.fr.size) (Int64.ofNat Scc.IR.Tcb.stackLimit) (proL c'.fr) c'.zl c'.zf c'.z1 c'.z2 c'.zs
      c'.ps (tailJ3 p lbl fp ra c0' ((_root_.Executable.labels exe).label (Scc.Lower.Names.user g)) g tp cc R F))
    (hlim : ∀ σ c'', tailJ3 p lbl fp ra c0' ((_root_.Executable.labels exe).label (Scc.Lower.Names.user g)) g
        tp cc R F σ c'' →
      LimOk (ms fs) F (σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec)
        (σ.regs.rsp.toBitVec - 8#64 - (Int64.ofInt c'.fr.size).toBitVec)) :
    FnPre3 W K p lbl lsize ms CxOk' c' R F fs fp ra tp G0 Ab W₀'
        (tailJ3 p lbl fp ra c0' ((_root_.Executable.labels exe).label (Scc.Lower.Names.user g)) g tp cc R F) cc ∧
      FrameRunM p (c0, fs) (cc, fs) ∧
      At exe endPc R F ⟨(_root_.Executable.labels exe).label c'.fn, ⟨0, []⟩,
        tailJ3 p lbl fp ra c0' ((_root_.Executable.labels exe).label (Scc.Lower.Names.user g)) g tp cc R F⟩ s cc := by
  have hname : dg.name = g := by simpa using List.find?_some hf
  have hfn : (_root_.Executable.labels exe).label c'.fn =
      (_root_.Executable.labels exe).label (Scc.Lower.Names.user g) := by rw [c'.hfn, hname]
  have hat' := tailN2_at hat
  obtain ⟨he, hn, hdc, hpc, σ0, hA, hD, hJ0⟩ := hat'
  have hJ1 := hJ0
  obtain ⟨⟨htj, hloc⟩, -⟩ := hJ1
  obtain ⟨d1, ws, hf1, hc1, -, -, -, -, -, w, rfl, hnum⟩ := htj
  rw [hf] at hf1
  cases hf1
  have hclose : TermRun.close [] dg.argTy = dg.argTy := Spike.Lib.LowerNode.close_nil _
  have hcE : cc = ⟨dg.body, [(dg.arg, dg.argTy, [w])], none⟩ := by rw [hc1, hclose]
  have hrunE : FrameRunM p (c0, fs) (cc, fs) := hrun.trans (FrameRunM.ofLocal hloc fs)
  refine ⟨
    { hcx := hcx
      hra := hpre.hra
      hF := hpre.hF
      hR := hpre.hR
      hlo := hlo
      hhi := hpre.hhi
      hW₀ := hW₀'
      hG0 := hpre.hG0
      hW := hW
      hWp := hWp
      hWt := hWt
      hab := hab
      hg0 := hpre.hG0 c0 cc hpre.hg0 hrunE
      hpro := hfn ▸ hpro
      hedge := ?_ }, hrunE, ⟨he, hn, hdc, by rw [hfn]; exact hpc, σ0, hA, hD, rfl, ?_⟩⟩
  · refine proEdge3_ofTailInt c' hint henv hlits hs hcE hnum ?_ hlim
    rintro σ c'' ⟨rfl, ⟨⟨⟨d2, ws2, hf2, hc2, -, hrep, -, hbp, hsl, -⟩, -⟩, htp⟩, -, -⟩
    rw [hf] at hf2
    cases hf2
    have hws : ws2 = [w] := by
      have := congrArg (fun c : Ctl => c.env.head?.map (·.2.2)) (hc2.symm.trans hcE)
      simpa using this
    subst hws
    refine ⟨rfl, hbp, by simpa [shSl] using hsl, htp, ?_⟩
    exact hrep 0 (by simp) (by simp [argRegsT])
  · exact ⟨hJ0, hA.so, _, hD⟩

/-- **A tail callee's premises at the caller's context**: the callee's
code facts `c'`'s context `hcx`, frame room `hlo`, block premises `hW`,
`hWp`, `hWt`, `hab`, its prologue `hpro` at the entry invariant `Jt` and
the stack limit's facts `hlim` there (`fnPre3_tail`'s). -/
structure TailPrem3 (W₀ : Frag isa) (K : State → State → Prop) (p : Prog) (lbl : WeakMem.AllocLabel → Option Nat)
    (lsize : WeakMem.AllocLabel → Nat) (ms : List TermRun.Frame → MemSide isa) {RaOk : BitVec 64 → Prop}
    {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {d : Decl}
    (CxOk : Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop)
    (c : FnCode3 exe cells endPc RaOk Cd i T d) (R : Region) (F : MachineData → Prop) (fs : List TermRun.Frame)
    (fp ra : BitVec 64) (tp : UInt64) (G0 : Ctl → Prop) (Ab : FragS isa) (Jt : AS → Ctl → Prop) : Prop where
  hcx : CxOk R F fs fp ra tp G0 Ab
  hlo : R.lo ≤ -8 - (c.fr.size : Int)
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
  hab : ∀ c0, G0 c0 → ∀ s c'',
    At exe endPc (rbR R) F (abortN2 i T p lbl c.fr (_root_.Executable.labels exe).label fp ra c0) s c'' →
      Ab s c'' fs
  hpro : XProW W₀ K exe endPc R F (ms fs) ((_root_.Executable.labels exe).label c.fn)
    (Int64.ofInt c.fr.size) (Int64.ofNat Scc.IR.Tcb.stackLimit) (proL c.fr) c.zl c.zf c.z1 c.z2 c.zs c.ps Jt
  hlim : ∀ σ c'', Jt σ c'' →
    LimOk (ms fs) F (σ.regs.fsBase.toBitVec + (Int64.ofNat Scc.IR.Tcb.stackLimit).toBitVec)
      (σ.regs.rsp.toBitVec - 8#64 - (Int64.ofInt c.fr.size).toBitVec)

omit [Kraken.Executable.ValidLayout exe] in
/-- **`fnSpecC3_allR`'s tail premise from the callees' premises**: at each
tail exit of a block with its premises, a block of rank at most the
caller's with the same return type, found for the callee's name, with an
`Int` parameter of one word (`na = 1`), and
its premises at the caller's context (`TailPrem3` at `tailJ3`). -/
theorem htail3_of {P : Prog} {RaOk : BitVec 64 → Prop}
    {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
    {i : Expr → String → Nat → Option Nat} {T : Nat → Expr → Prop}
    {CxOk : Nat → Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop}
    (hcode : ∀ (j : Nat) d, P[j]? = some d → FnCode3 exe cells endPc RaOk Cd i (T j) d) (rk : Nat → Nat)
    (hprov : ∀ (j : Nat) d (hd : P[j]? = some d) R F fs fp ra tp G0 Ab W₀ J c0,
      FnPre3 W K p lbl lsize ms (CxOk j) (hcode j d hd) R F fs fp ra tp G0 Ab W₀ J c0 →
      ∀ c0' g is a s cc, T j (.tail g is a []) → FrameRunM p (c0, fs) (c0', fs) →
        At exe endPc (rbR R) F
          ((tailN2 p lbl fp ra c0' ((_root_.Executable.labels exe).label (Scc.Lower.Names.user g)) g).withTp tp)
          s cc →
        ∃ (j' : Nat) (d' : Decl) (hd' : P[j']? = some d'),
          rk j' ≤ rk j ∧ d'.retTy = d.retTy ∧ p.find? (·.name == g) = some d' ∧ d'.argTy = .int ∧
          (hcode j' d' hd').na = 1 ∧
          TailPrem3 (fun s c => W s c fs) K p lbl lsize ms (CxOk j') (hcode j' d' hd') R F fs fp ra tp G0 Ab
            (tailJ3 p lbl fp ra c0' ((_root_.Executable.labels exe).label (Scc.Lower.Names.user g)) g tp cc R F)) :
    ∀ (j : Nat) d (hd : P[j]? = some d) R F fs fp ra tp G0 Ab W₀ J c0,
      FnPre3 W K p lbl lsize ms (CxOk j) (hcode j d hd) R F fs fp ra tp G0 Ab W₀ J c0 →
      ∀ c0' g is a s c, T j (.tail g is a []) → FrameRunM p (c0, fs) (c0', fs) →
        At exe endPc (rbR R) F
          ((tailN2 p lbl fp ra c0' ((_root_.Executable.labels exe).label (Scc.Lower.Names.user g)) g).withTp tp)
          s c →
        ∃ (j' : Nat) (d' : Decl) (hd' : P[j']? = some d') (J' : AS → Ctl → Prop) (c0'' : Ctl),
          rk j' ≤ rk j ∧ d'.retTy = d.retTy ∧ FrameRunM p (c0, fs) (c0'', fs) ∧
          FnPre3 W K p lbl lsize ms (CxOk j') (hcode j' d' hd') R F fs fp ra tp G0 Ab (fun s c => W s c fs) J'
            c0'' ∧
          At exe endPc R F ⟨(_root_.Executable.labels exe).label (hcode j' d' hd').fn, ⟨0, []⟩, J'⟩ s c := by
  intro j d hd R F fs fp ra tp G0 Ab W₀ J c0 hpre c0' g is a s c hTg hrun hat
  obtain ⟨j', d', hd', hrk, hret, hf, hint, hna, hp⟩ := hprov j d hd R F fs fp ra tp G0 Ab W₀ J c0 hpre c0' g is a
    s c hTg hrun hat
  have henv := (hcode j' d' hd').henv
  obtain ⟨zs, hs⟩ := (hcode j' d' hd').hsp
  rw [hna] at henv hs
  obtain ⟨h1, h2, h3⟩ := fnPre3_tail (hcode j' d' hd') hpre hrun hat hf hint henv (hcode j' d' hd').hlits hs
    hp.hcx hp.hlo (fun _ _ h => h) hp.hW hp.hWp hp.hWt hp.hab hp.hpro hp.hlim
  exact ⟨j', d', hd', _, c, hrk, hret, h2, h1, h3⟩

end TailPre3

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.fnPre3_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.fnPre3_tail

/-- info: 'Spike.Lib.LowerX64.htail3_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.htail3_of
