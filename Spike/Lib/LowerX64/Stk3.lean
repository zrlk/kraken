/-
**The suspended frames of an `Accepted3a` program** (x86-64): the twin of
`Spike/Lib/LowerX64/Stk2.lean` (its `Stk` section) and
`Spike/Lib/LowerX64/StkTail.lean` at the tail blocks' code facts. The only
difference: `FnCode3` in place of `FnCode2` (no `hnt` field), so a
suspended caller may be a tail block. The records (`StkFr`, `StkKey`,
`StkFr.key`, `StkLink`) are `Stk2`'s.

- `StkFrOk3`, `StkOk3`, `CxOkS3`: `StkFrOk`, `StkOk`, `CxOkS`;
- `CxOkS3.bot`, `CxOkS3.cx`, `CxOkS3.call`, `CxOkS3.callSite`,
  `StkOk3.uncons`, `StkFrOk3.cx`, `StkFrOk3.pin`, `StkFrOk3.link`: as
  `Stk2`'s;
- `StkOk3.tail`, `CxOkS3.tail`: as `StkTail`'s.
-/
import Spike.Lib.LowerX64.Stk2
import Spike.Lib.LowerX64.StkTail
import Spike.Lib.LowerX64.BodyPt3

namespace Spike.Lib.LowerX64

open CoreLang CoreTerm
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Spike.Lib Spike.Lib.X64 Spike.Lib.X64.Flow
open Spike.Lib.LowerNode

section Stk3

variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat} {lsize : WeakMem.AllocLabel → Nat}
  {exe : _root_.Executable} {cells : List (Directive × Nat)} {endPc : Int64}
  {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
  {i : Expr → String → Nat → Option Nat} {T : Nat → Expr → Prop} {P : Prog}


/-- **A record's facts** at the frame above's key `k` (its region `k.R`
and frame condition `k.F`), for the frame `f` it suspends and the frames `fs` below:
the caller's context (`CxOk j` at `fs`), its return address, its ghost, the
call a resumption point of its block `hcode j d hd`, the frame above in the
callee's region at room `D` (`calleeR` of the caller's body's rebased region
`rbR a.R`, `a.R` its context's entry region), under the caller's frame
condition at the call (`CalleeF2` in `rbR a.R`, with `f` the call's frame), the return site after
the call's `callq`, and the call term's: a plain call `let x = g(b)`
whose argument's word `w` loads into `%rdi` by `lw` (its sizes `zs`), the
`callq g` (its size `zc`) after it, the return site past both
(`CallSite2`'s). The resumption point states the body's walk facts at it
(`BodyPtW3`). Last, the callee a code block (`Callee`), the caller pinned
at the record's data (`CallerAt2`), for the caller's resumption
(`callC2_resume`), and the frame above linked to the record (`StkLink`). -/
def StkFrOk3 (hcode : ∀ (j : Nat) d, P[j]? = some d → FnCode3 exe cells endPc RaOk Cd i (T j) d)
    (CxOk : Nat → Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop)
    (k : StkKey) (a : StkFr) (f : TermRun.Frame) (fs : List TermRun.Frame) : Prop :=
  ∃ (d : Decl) (hd : P[a.j]? = some d),
    CxOk a.j a.R a.F fs a.fp a.ra a.tp a.G0 a.Ab ∧ RaOk a.ra ∧ a.G0 a.c0 ∧
    BodyPtW3 (hcode a.j d hd) a.ra a.pc a.t a.env a.n a.lits a.cs a.bufs ∧
    0 ≤ a.D ∧ a.D % 8 = 0 ∧ (rbR a.R).lo ≤ -((hcode a.j d hd).fr.size : Int) - 8 - a.D ∧
    k.R = calleeR (rbR a.R) (hcode a.j d hd).fr.size a.D ∧ FStable k.R k.F ∧
    CalleeF2 p lbl lsize (hcode a.j d hd).fr (rbR a.R) a.F a.D a.fp a.ra i (T a.j) a.q f k.F ∧
    (∃ pcB zc kk g, (hcode a.j d hd).Bl a.ra pcB zc (Scc.Lower.Names.user g) kk ∧
      a.q.ra = (pcB + Int64.ofNat zc).toBitVec) ∧
    (∃ (x g : String) (b : At) (e : Expr) (t : Ty) (w : Scc.IR.Operand) (lw : List Scc.Emit.X64.Item)
      (zs : List Nat) (zc kk : Nat),
      a.t = .let_ x (.call g [] b []) e ∧ Scc.Lower.Inv.atomV a.env b = some (t, [w]) ∧
      getOp (hcode a.j d hd).fr .rdi w = .ok lw ∧ zs.length = (dirs lw).length ∧
      Cd a.ra a.pc ((dirs lw).zip zs) ∧
      (hcode a.j d hd).Bl a.ra (a.pc + Int64.ofNat zs.sum) zc (Scc.Lower.Names.user g) kk ∧
      a.q.ra = (a.pc + Int64.ofNat zs.sum + Int64.ofNat zc).toBitVec) ∧
    (∀ x g b e, a.t = .let_ x (.call g [] b []) e → Spike.Lib.LowerCall.Callee (hcode a.j d hd).lcx g) ∧
    CallerAt2 p lbl lsize (hcode a.j d hd).fr (rbR a.R) a.D a.fp a.ra a.q f k.F a.c0 a.t a.env a.lits a.cs a.bufs ∧
    StkLink p P k a f fs

/-- **The suspended frames' records** at the running frame's key `k`:
`StkFrOk3` aligned with `fs` above some bottom frames (`Bot` at the last
key), chained by the records' keys. -/
def StkOk3 (hcode : ∀ (j : Nat) d, P[j]? = some d → FnCode3 exe cells endPc RaOk Cd i (T j) d)
    (CxOk : Nat → Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop)
    (Bot : StkKey → List TermRun.Frame → Prop) (k : StkKey) (st : List StkFr) (fs : List TermRun.Frame) : Prop :=
  StkOkB (StkFrOk3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk) StkFr.key Bot k st fs

/-- **A context with its suspended frames**: `CxOk j` and records of the
frames `fs` at its region and frame condition. The shape of `FnSpecC2`'s
context argument. -/
def CxOkS3 (hcode : ∀ (j : Nat) d, P[j]? = some d → FnCode3 exe cells endPc RaOk Cd i (T j) d)
    (CxOk : Nat → Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop) (Bot : StkKey → List TermRun.Frame → Prop) (j : Nat)
    (R : Region) (F : MachineData → Prop) (fs : List TermRun.Frame) (fp ra : BitVec 64) (tp : UInt64)
    (G0 : Ctl → Prop) (Ab : FragS isa) : Prop :=
  CxOk j R F fs fp ra tp G0 Ab ∧
    ∃ st, StkOk3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot ⟨j, R, F, fp, ra, tp, G0⟩ st fs

variable {hcode : ∀ (j : Nat) d, P[j]? = some d → FnCode3 exe cells endPc RaOk Cd i (T j) d}
  {CxOk : Nat → Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop} {Bot : StkKey → List TermRun.Frame → Prop}

/-- **At the bottom frames, no records**: a context whose frames are the
bottom ones at its key (`Bot`; at no frames the depth-`0` context; at the
setup wrapper's frame, `main` under the setup block). -/
theorem CxOkS3.bot {j : Nat} {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame} {fp ra : BitVec 64}
    {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa} (h : CxOk j R F fs fp ra tp G0 Ab)
    (hB : Bot ⟨j, R, F, fp, ra, tp, G0⟩ fs) :
    CxOkS3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot j R F fs fp ra tp G0 Ab :=
  ⟨h, [], StkOkB.bot hB⟩

/-- A context with its suspended frames is a context. -/
theorem CxOkS3.cx {j : Nat} {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame} {fp ra : BitVec 64}
    {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa}
    (h : CxOkS3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot j R F fs fp ra tp G0 Ab) :
    CxOk j R F fs fp ra tp G0 Ab := h.1

/-- **A call pushes the caller's record**: from the caller's records at
its own key (`a.key`) and the record's facts at the callee's key, the
callee's context `CxOk j'` at `f :: fs` has the records `a :: st`. -/
theorem CxOkS3.call {a : StkFr} {st : List StkFr} {f : TermRun.Frame} {fs : List TermRun.Frame}
    (hst : StkOk3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot a.key st fs)
    {j' : Nat} {R' : Region} {F' : MachineData → Prop} {fp' ra' : BitVec 64} {tp' : UInt64}
    {G0' : Ctl → Prop} {Ab' : FragS isa}
    (ha : StkFrOk3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk ⟨j', R', F', fp', ra', tp', G0'⟩ a f fs)
    (hc : CxOk j' R' F' (f :: fs) fp' ra' tp' G0' Ab') :
    CxOkS3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot j' R' F' (f :: fs) fp' ra' tp' G0' Ab' :=
  ⟨hc, a :: st, StkOkB.cons ha hst⟩

/-- **The callee's context with its suspended frames at a plain call**
(`CxOkS3.call` at the call site's record): from the caller's context with
its records (`CxOkS3 j` at `fs`, `RaOk ra`), the call site of `g` returning
to `q.ra` in block `j` (`CallSite2F` at the block's code facts, the literal
walk's facts with `RetLk` at the block's return type, in the body's
rebased region `rbR R`), the callee's room `D`, its frame condition `F'`
the caller's at the call (`CalleeF2` in `rbR R`, stable in the callee's
region `calleeR (rbR R) frame D`) and the return site after the call's `callq`, the
callee's context `CxOk j'` at `f :: fs` has records: the caller's record at
the call pushed (its resumption point `BodyPtW3` from `PtC2`, the ra link
from the argument's load and the `callq`, the pinned caller from
`CallSite2F`), linked to the callee's key (`StkLink`: the call's saved
pair, the thread pointer, the callee's ghosts from the call's entry
control, an `int` block and frame). -/
theorem CxOkS3.callSite {j : Nat} {d : Decl} (hd : P[j]? = some d) {R : Region} {F : MachineData → Prop}
    {fs : List TermRun.Frame} {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa}
    (hcx : CxOkS3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot j R F fs fp ra tp G0 Ab) (hra : RaOk ra)
    {g : String} {q : CallG}
    {D : Int} {f : TermRun.Frame} {F' : MachineData → Prop}
    (hs : CallSite2F p lbl lsize (hcode j d hd).lcx (hcode j d hd).fr (Cd ra) ((hcode j d hd).Bl ra) G0 (T j)
      (_root_.Executable.labels exe).label i (RetLk d.retTy) g q (rbR R) D fp ra f F')
    (hD0 : 0 ≤ D) (hD8 : D % 8 = 0) (hlo : (rbR R).lo ≤ -((hcode j d hd).fr.size : Int) - 8 - D)
    (hF' : FStable (calleeR (rbR R) (hcode j d hd).fr.size D) F')
    (hCF : CalleeF2 p lbl lsize (hcode j d hd).fr (rbR R) F D fp ra i (T j) q f F')
    (hbl : ∃ pcB zc kk, (hcode j d hd).Bl ra pcB zc (Scc.Lower.Names.user g) kk ∧
      q.ra = (pcB + Int64.ofNat zc).toBitVec)
    {j' : Nat} {fp' ra' : BitVec 64} {tp' : UInt64} {G0' : Ctl → Prop} {Ab' : FragS isa}
    (hc : CxOk j' (calleeR (rbR R) (hcode j d hd).fr.size D) F' (f :: fs) fp' ra' tp' G0' Ab')
    (hfp : fp' = q.fp) (hra' : ra' = q.ra) (htp : tp' = tp)
    (hG0' : ∀ c, G0' c → FrameRunM p (q.cE, f :: fs) (c, f :: fs))
    (hj' : ∃ dg, P[j']? = some dg ∧ dg.retTy = .int) (hfty : f.ty = .int) :
    CxOkS3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot j' (calleeR (rbR R) (hcode j d hd).fr.size D)
      F' (f :: fs) fp' ra' tp' G0' Ab' := by
  obtain ⟨hcj, st, hst⟩ := hcx
  obtain ⟨c0, pc, pc', kk, kk', env, n, x, a, e, t, w, lits, cs, bufs, lw, zs, zc, hc0, -, hfr, -, -, -, -, hcl,
    ha, -, hlw, hz, hc1, hb, hq, ⟨l, k, r, hr, hcode', hblk, hW, hL, hC, hX⟩, hpin⟩ := hs
  obtain ⟨pcB, zcB, kB, hB, hqB⟩ := hbl
  let rec_ : StkFr := ⟨j, R, F, fp, ra, tp, G0, Ab, c0, q, D, pc, .let_ x (.call g [] a []) e, env, n, lits, cs,
    bufs⟩
  exact CxOkS3.call (a := rec_) hst
    ⟨d, hd, hcj, hra, hc0, ⟨l, k, r, kk, hr, hfr, hcode', hblk, hW, hL, hC, hX⟩, hD0, hD8, hlo, rfl, hF', hCF,
      ⟨pcB, zcB, kB, g, hB, hqB⟩, ⟨x, g, a, e, t, w, lw, zs, zc, kk, rfl, ha, hlw, hz, hc1, hb, hq⟩,
      fun _ _ _ _ he => by cases he; exact hcl, hpin, hfp, hra', htp, hG0', hj', hfty⟩ hc

/-- **A return pops the record**: the top record's facts at the running
frame's key and the caller's records at the record's. -/
theorem StkOk3.uncons {k : StkKey} {a : StkFr} {st : List StkFr} {f : TermRun.Frame}
    {fs : List TermRun.Frame}
    (h : StkOk3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot k (a :: st) (f :: fs)) :
    StkFrOk3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk k a f fs ∧
      StkOk3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot a.key st fs := h

/-- **The suspended caller's context** of a record. -/
theorem StkFrOk3.cx {k : StkKey} {a : StkFr} {f : TermRun.Frame} {fs : List TermRun.Frame}
    (h : StkFrOk3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk k a f fs) :
    CxOk a.j a.R a.F fs a.fp a.ra a.tp a.G0 a.Ab ∧ RaOk a.ra := by
  obtain ⟨_, _, hc, hra, -⟩ := h
  exact ⟨hc, hra⟩

/-- **A record's resumption data** (`callC2_resume`'s premises at the
record): the call term `let x = g(b)` at the resumption point (`BodyPtW3`),
`g` a callee, `b`'s word `w` loaded by `lw` of sizes `zs`, the `callq` of
size `zc`, the return address after it, the frame above's frame condition
inside the caller's (`CalleeF2`) and the caller pinned at the record's data
(`CallerAt2`). -/
theorem StkFrOk3.pin {k : StkKey} {a : StkFr} {f : TermRun.Frame}
    {fs : List TermRun.Frame} (h : StkFrOk3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk k a f fs) :
    ∃ (d : Decl) (hd : P[a.j]? = some d) (x g : String) (b : At) (e : Expr) (t : Ty) (w : Scc.IR.Operand)
      (lw : List Scc.Emit.X64.Item) (zs : List Nat) (zc kk : Nat), a.t = .let_ x (.call g [] b []) e ∧
      BodyPtW3 (hcode a.j d hd) a.ra a.pc a.t a.env a.n a.lits a.cs a.bufs ∧
      0 ≤ a.D ∧ (rbR a.R).lo ≤ -((hcode a.j d hd).fr.size : Int) - 8 - a.D ∧
      k.R = calleeR (rbR a.R) (hcode a.j d hd).fr.size a.D ∧
      Spike.Lib.LowerCall.Callee (hcode a.j d hd).lcx g ∧ Scc.Lower.Inv.atomV a.env b = some (t, [w]) ∧
      getOp (hcode a.j d hd).fr .rdi w = .ok lw ∧ zs.length = (dirs lw).length ∧
      Cd a.ra a.pc ((dirs lw).zip zs) ∧
      (hcode a.j d hd).Bl a.ra (a.pc + Int64.ofNat zs.sum) zc (Scc.Lower.Names.user g) kk ∧
      a.q.ra = (a.pc + Int64.ofNat zs.sum + Int64.ofNat zc).toBitVec ∧
      (∀ m, k.F m → a.F m) ∧
      CallerAt2 p lbl lsize (hcode a.j d hd).fr (rbR a.R) a.D a.fp a.ra a.q f k.F a.c0 a.t a.env a.lits a.cs
        a.bufs := by
  obtain ⟨d, hd, -, -, -, hb, h0, -, hlo, hk, -, hcal, -, ⟨x, g, b, e, t, w, lw, zs, zc, kk, ht, ha, hw, hz, hc1, hbl,
    hq⟩, hcl, hpin, -⟩ := h
  exact ⟨d, hd, x, g, b, e, t, w, lw, zs, zc, kk, ht, hb, h0, hlo, hk, hcl x g b e ht, ha, hw, hz, hc1, hbl, hq,
    fun m hm => (hcal m hm).1, hpin⟩

/-- **The frame above linked to a record** (`StkLink`). -/
theorem StkFrOk3.link {k : StkKey} {a : StkFr} {f : TermRun.Frame} {fs : List TermRun.Frame}
    (h : StkFrOk3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk k a f fs) : StkLink p P k a f fs := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hl⟩ := h
  exact hl

end Stk3

section StkTail3


variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat} {lsize : WeakMem.AllocLabel → Nat}
  {exe : _root_.Executable} {cells : List (Directive × Nat)} {endPc : Int64}
  {RaOk : BitVec 64 → Prop} {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop}
  {i : Expr → String → Nat → Option Nat} {T : Nat → Expr → Prop} {P : Prog}
  {hcode : ∀ (j : Nat) d, P[j]? = some d → FnCode3 exe cells endPc RaOk Cd i (T j) d}
  {CxOk : Nat → Region → (MachineData → Prop) → List TermRun.Frame → BitVec 64 → BitVec 64 → UInt64 →
      (Ctl → Prop) → FragS isa → Prop} {Bot : StkKey → List TermRun.Frame → Prop}

/-- **The stack records at a tail callee's key**: the caller's key with the
block `j'` (an `int`-returning block of `P`), the bottom's keys closed
under the change. -/
theorem StkOk3.tail {j j' : Nat} {R : Region} {F : MachineData → Prop} {fp ra : BitVec 64} {tp : UInt64}
    {G0 : Ctl → Prop} {st : List StkFr} {fs : List TermRun.Frame}
    (h : StkOk3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot ⟨j, R, F, fp, ra, tp, G0⟩ st fs)
    (hj' : ∃ dg, P[j']? = some dg ∧ dg.retTy = .int)
    (hB : ∀ fs, Bot ⟨j, R, F, fp, ra, tp, G0⟩ fs → Bot ⟨j', R, F, fp, ra, tp, G0⟩ fs) :
    StkOk3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot ⟨j', R, F, fp, ra, tp, G0⟩ st fs :=
  StkOkB.retarget (fun _ _ _ ha => by
    obtain ⟨d, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, hL⟩ := ha
    obtain ⟨l1, l2, l3, l4, -, l6⟩ := hL
    exact ⟨d, hd, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, l1, l2, l3, l4, hj', l6⟩) hB h

/-- **A context with its suspended frames at a tail callee**: `CxOkS3` at
`j` gives it at `j'` from the callee's context (`hcx`, at the same data),
an `int`-returning callee and the bottom's keys closed under the change. -/
theorem CxOkS3.tail {j j' : Nat} {R : Region} {F : MachineData → Prop} {fs : List TermRun.Frame}
    {fp ra : BitVec 64} {tp : UInt64} {G0 : Ctl → Prop} {Ab : FragS isa}
    (h : CxOkS3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot j R F fs fp ra tp G0 Ab)
    (hcx : CxOk j' R F fs fp ra tp G0 Ab) (hj' : ∃ dg, P[j']? = some dg ∧ dg.retTy = .int)
    (hB : ∀ fs, Bot ⟨j, R, F, fp, ra, tp, G0⟩ fs → Bot ⟨j', R, F, fp, ra, tp, G0⟩ fs) :
    CxOkS3 (p := p) (lbl := lbl) (lsize := lsize) hcode CxOk Bot j' R F fs fp ra tp G0 Ab := by
  obtain ⟨-, st, hst⟩ := h
  exact ⟨hcx, st, StkOk3.tail hst hj' hB⟩

end StkTail3

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.CxOkS3.call' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.CxOkS3.call

/-- info: 'Spike.Lib.LowerX64.CxOkS3.bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.CxOkS3.bot

/-- info: 'Spike.Lib.LowerX64.CxOkS3.callSite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.CxOkS3.callSite

/-- info: 'Spike.Lib.LowerX64.StkFrOk3.pin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.StkFrOk3.pin

/-- info: 'Spike.Lib.LowerX64.CxOkS3.tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.CxOkS3.tail
