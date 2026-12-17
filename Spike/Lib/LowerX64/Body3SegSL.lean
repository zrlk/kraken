/-
**A lowered body with tail calls is one segment to its exits** (x86-64):
`body2_segS_ofSL` with the tail call's premise discharged by its edge
(`tail_edge2`) rather than excluded: the body's exits are a `ret`'s
(`ExitC2SL`) or a tail call's, at the callee's label (`tailN2`).

- `ExitC3SL`, `ExitC3SL.trans`: `ExitC2SL` or a tail call's exit node;
- `tailC3SL_of`: a tail call's premise (`TailCX`) at `ExitC3SL` from its
  edge, the call's facts from the walk's `T` (no type arguments, the callee
  declared, the argument one word per operand) and its block's write
  premise (`hWt`);
- `body3_segS_ofSL`: the body's segment to `ExitC3SL`.
-/
import Spike.Lib.LowerX64.RetSL
import Spike.Lib.LowerX64.Node2Tail
import Spike.Lib.LowerX64.FnCodeLE

namespace Spike.Lib.LowerX64

open CoreLang CoreTerm
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Spike.Lib Spike.Lib.X64
open Scc.Emit.X64 (Item)
open Scc.Lower.InvX64
open Spike.Lib.Form (opdVal SEnv sevalAt WordPl WordsRep group)
open Spike.Lib.LowerNode
open Spike.Lib.LowerShape (lowerC2 Res2)
open Scc.Lower.Inv (atomV)

section Body3SL

variable {p : Prog} {lbl : WeakMem.AllocLabel → Option Nat} {lsize : WeakMem.AllocLabel → Nat}
  {ms : List TermRun.Frame → MemSide isa}
  {exe : _root_.Executable} {endPc : Int64} {R : Region} {F : MachineData → Prop}
  {W : FragS isa} {K : State → State → Prop}

/-- **The body's exits with tail calls**: a `ret`'s (`ExitC2SL`), or a
tail call's exit node into some `f` at its label, the frames `fs` kept, at
a tail call `tail f is a []` of the walk `T`. -/
def ExitC3SL (p : Prog) (lbl : WeakMem.AllocLabel → Option Nat) (exe : _root_.Executable) (endPc : Int64)
    (R : Region) (F : MachineData → Prop) (fp ra : BitVec 64) (tp : UInt64) (c0 : Ctl) (fs : List TermRun.Frame)
    (ty : Ty) (Ab : FragS isa) (T : Expr → Prop) : FragS isa := fun s c fs' =>
  ExitC2SL p lbl exe endPc R F fp ra tp c0 fs ty Ab s c fs' ∨
    (fs' = fs ∧ ∃ c0' f is a, T (.tail f is a []) ∧ FrameRunM p (c0, fs) (c0', fs) ∧
      At exe endPc R F
        ((tailN2 p lbl fp ra c0' ((_root_.Executable.labels exe).label (Scc.Lower.Names.user f)) f).withTp tp) s c)

/-- **`ExitC3SL` re-anchored by a frame run** of the ghost. -/
theorem ExitC3SL.trans {fp ra : BitVec 64} {tp : UInt64} {c0 c0' : Ctl} {fs : List TermRun.Frame}
    {ty : Ty} {Ab : FragS isa} {T : Expr → Prop} (hr : FrameRunM p (c0, fs) (c0', fs)) :
    ∀ s c fs', ExitC3SL p lbl exe endPc R F fp ra tp c0' fs ty Ab T s c fs' →
      ExitC3SL p lbl exe endPc R F fp ra tp c0 fs ty Ab T s c fs' :=
  fun s c fs' h => h.imp (ExitC2SL.trans hr s c fs') fun ⟨e, c1, f, is, a, hT, hr', h⟩ => ⟨e, c1, f, is, a, hT, hr.trans hr', h⟩

/-- **A walk point's tail operand is at most one word.** -/
def TailLen1 (q : Expr × Scc.Lower.Env × Nat) : Prop :=
  ∀ f is a ts, q.1 = .tail f is a ts → ∀ t ws, atomV q.2.1 a = some (t, ws) → ws.length ≤ 1

/-- **No operand, no placement**: a grouping of no operands places
nothing. -/
theorem grp_nil_eq : ∀ (t : Ty) {pls : List WordPl} {rest : List Scc.IR.Operand},
    Spike.Lib.Form.grp t [] = some (pls, rest) → pls = [] ∧ rest = []
  | .unit, _, _, h | .void, _, _, h => by
      simp only [Spike.Lib.Form.grp, Option.some.injEq, Prod.mk.injEq] at h
      exact ⟨h.1.symm, h.2.symm⟩
  | .prod a b, pls, rest, h => by
      simp only [Spike.Lib.Form.grp] at h
      cases ha : Spike.Lib.Form.grp a [] with
      | none => simp [ha] at h
      | some r =>
        obtain ⟨p1, o1⟩ := r
        obtain ⟨rfl, rfl⟩ := grp_nil_eq a ha
        cases hb : Spike.Lib.Form.grp b [] with
        | none => simp [ha, hb] at h
        | some r2 =>
          obtain ⟨p2, o2⟩ := r2
          obtain ⟨rfl, rfl⟩ := grp_nil_eq b hb
          simp only [ha, hb, bind, Option.bind, pure, Option.some.injEq, Prod.mk.injEq, List.append_nil] at h
          exact ⟨h.1.symm, h.2.symm⟩
  | .refine t _, _, _, h => grp_nil_eq t (by simpa only [Spike.Lib.Form.grp] using h)
  | .iall t, _, _, h => grp_nil_eq t (by simpa only [Spike.Lib.Form.grp] using h)
  | .mu t, _, _, h => grp_nil_eq t (by simpa only [Spike.Lib.Form.grp] using h)
  | .iex b, _, _, h => by
      simp only [Spike.Lib.Form.grp] at h
      split at h
      · cases h
      · exact grp_nil_eq b h
  | .tex k b, _, _, h => by
      simp only [Spike.Lib.Form.grp] at h
      split at h
      · cases h
      · exact grp_nil_eq b h
  | .int, _, _, h | .intS _, _, _, h | .fix _ _, _, _, h | .lanes _ _, _, _, h | .ptr _ _, _, _, h
  | .loc _ _, _, _, h | .sum _ _, _, _, h | .code _ _ _, _, _, h | .array _ _, _, _, h | .ptrOpt _ _, _, _, h
  | .share _, _, _, h | .cap _ _, _, _, h | .word _ _, _, _, h | .tok _ _, _, _, h | .word2 _ _, _, _, h
  | .tok2 _ _ _ _, _, _, h | .epair _ _, _, _, h | .tokE _ _ _, _, _, h | .tvar _, _, _, h => by
      simp [Spike.Lib.Form.grp] at h

/-- **`PtC2` at a weaker literal-walk fact.** -/
theorem PtC2.monoLk {lcx : Scc.Lower.Ctx} {fr : Scc.Emit.X64.Frame} {Cd : Int64 → List (Directive × Nat) → Prop}
    {Bl : Int64 → Nat → Label → Nat → Prop} {lab : Label → Int64} {i : Expr → String → Nat → Option Nat}
    {T : Expr → Prop} {Lk Lk' : Expr × List (String × Scc.Lower.LitV) → Prop} {kk : Nat} {pc : Int64}
    {env : Scc.Lower.Env} {n : Nat} {lits : List (String × Scc.Lower.LitV)} {cs bufs : List (String × Nat)}
    {t : Expr} (h : PtC2 lcx fr Cd Bl lab i T Lk kk pc env n lits cs bufs t) (hm : ∀ q, Lk q → Lk' q) :
    PtC2 lcx fr Cd Bl lab i T Lk' kk pc env n lits cs bufs t := by
  obtain ⟨l, k, r, h1, h2, h3, h4, h5, h6⟩ := h
  exact ⟨l, k, r, h1, h2, h3, h4, fun q hq => ⟨(h5 q hq).1, (h5 q hq).2.1, hm q (h5 q hq).2.2⟩, h6⟩

/-- **`CallC2` at a stronger literal-walk fact** (`Lk` only in its `PtC2`
premise). -/
theorem CallC2.monoLk {lcx : Scc.Lower.Ctx} {fr : Scc.Emit.X64.Frame} {Cd : Int64 → List (Directive × Nat) → Prop}
    {Bl : Int64 → Nat → Label → Nat → Prop} {fp ra : BitVec 64} {tp : UInt64} {fs : List TermRun.Frame}
    {G0 : Ctl → Prop} {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {Ab : FragS isa}
    {Lk Lk' : Expr × List (String × Scc.Lower.LitV) → Prop}
    (h : CallC2 p lbl lsize lcx fr Cd Bl exe endPc R F W K ms fp ra tp fs G0 i T Ab Lk) (hm : ∀ q, Lk' q → Lk q) :
    CallC2 p lbl lsize lcx fr Cd Bl exe endPc R F W K ms fp ra tp fs G0 i T Ab Lk' := by
  intro c0 pc pc' kk kk' env n x g is a ts e t w lits cs bufs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
  exact h c0 pc pc' kk kk' env n x g is a ts e t w lits cs bufs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    (h14.monoLk hm)

/-- **`NewBufC` at a stronger literal-walk fact** (`Lk` only in its `PtC2`
premise). -/
theorem NewBufC.monoLk {lcx : Scc.Lower.Ctx} {fr : Scc.Emit.X64.Frame} {Cd : Int64 → List (Directive × Nat) → Prop}
    {Bl : Int64 → Nat → Label → Nat → Prop} {fp ra : BitVec 64} {tp : UInt64} {fs : List TermRun.Frame}
    {G0 : Ctl → Prop} {i : Expr → String → Nat → Option Nat} {T : Expr → Prop} {Ab : FragS isa}
    {Lk Lk' : Expr × List (String × Scc.Lower.LitV) → Prop}
    (h : NewBufC p lbl lsize lcx fr Cd Bl exe endPc R F W K ms fp ra tp fs G0 i T Ab Lk) (hm : ∀ q, Lk' q → Lk q) :
    NewBufC p lbl lsize lcx fr Cd Bl exe endPc R F W K ms fp ra tp fs G0 i T Ab Lk' := by
  intro c0 pc pc' kk kk' env n x cn τ e tk kv en em hh lits cs bufs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14
    h15 h16
  exact h c0 pc pc' kk kk' env n x cn τ e tk kv en em hh lits cs bufs h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12 h13
    h14 h15 (h16.monoLk hm)

/-- **A tail call's premise at `ExitC3SL`** from its edge (`tail_edge2`):
the walk's `T` at a tail call gives no type arguments, the callee
declared with an `Int` parameter (`hT`), the operand at most one word
(`hRk`), its layout the callee's (`hLk`, so one number); the block's write
premise `hWt`. -/
theorem tailC3SL_of {fr : Scc.Emit.X64.Frame} (hf : FrameOk fr) (h1 : fr.size ≤ 2 ^ 31)
    (hF : FStable R F) (hR : R.OK) (hlo : R.lo ≤ -(fr.size : Int)) (hhi : 16 ≤ R.hi) {fp ra : BitVec 64}
    {Cd : Int64 → List (Directive × Nat) → Prop} {Bl : Int64 → Nat → Label → Nat → Prop}
    (hCd : ∀ pc blk, Cd pc blk → CdOf exe endPc pc blk)
    {fs : List TermRun.Frame} {W₀ : Frag isa} (hW₀ : ∀ s c, W₀ s c → W s c fs)
    {G0 : Ctl → Prop} {i : Expr → String → Nat → Option Nat}
    (hWt : ∀ c0, G0 c0 → ∀ pc f is a s lits cs bufs lw zs,
      SubCd Cd pc ((tailDirs lw (Scc.Lower.Names.user f)).zip zs) →
      zs.length = (tailDirs lw (Scc.Lower.Names.user f)).length →
      (∃ ws : List Scc.IR.Operand, ws.length ≤ 6 ∧ getOps fr (ws.zip Scc.Emit.X64.argRegs) = .ok lw) →
      BlkW W₀ K exe endPc R F (bodyN2 p lbl lsize i fr fp ra c0 pc (.tail f is a []) s lits cs bufs)
        ((tailDirs lw (Scc.Lower.Names.user f)).zip zs))
    {T : Expr → Prop}
    (hT : ∀ f is a ts, T (.tail f is a ts) → ts = [] ∧ (∃ d, p.find? (·.name == f) = some d ∧ d.argTy = .int))
    {Rk : Expr × Scc.Lower.Env × Nat → Prop} (hRk : ∀ q, Rk q → TailLen1 q)
    {Lk : Expr × List (String × Scc.Lower.LitV) → Prop} (hLk : ∀ q, Lk q → TailLk p q)
    {Ab : FragS isa} (lcx : Scc.Lower.Ctx) (tp : UInt64) (ty : Ty) :
    TailCX p lbl lsize lcx fr Cd Bl exe endPc R F W K ms fp ra tp fs G0 i T Rk Lk
      (fun c0 => ExitC3SL p lbl exe endPc R F fp ra tp c0 fs ty Ab T) := by
  intro c0 pc kk env n f is a ts t ws lits cs bufs hP hRq hLq _ ha hn hcode
  obtain ⟨hG, hTt, -, -, -, hg, -, -, -⟩ := hP
  obtain ⟨rfl, ⟨d, hd, hint⟩⟩ := hT f is a ts hTt
  have hlen := hRk _ hRq f is a [] rfl t ws ha
  obtain ⟨hin, her⟩ := hLk _ hLq f is a [] rfl
  have hmk : litMask (Scc.Lower.litAt lits a) = [true] := by
    rw [← litMask_erase, her, argShape_of_find hd, hint]; rfl
  rcases hcode with hu | ⟨l1, zs, hE, hz, hc⟩ | ⟨ws', lw, zs, hw, -⟩
  · cases hu
  · obtain ⟨lw, hlw⟩ := emitTerm_tailN_ok (fr := fr) hn (hE { out := [], next := 0, maps := [] })
    have hl1 : l1 = lw ++ tailItems (Scc.Lower.Names.user f) := emits_unique hE (emits_tailN hn hlw)
    subst hl1
    obtain ⟨pls, hgp, hs⟩ := sevalAt_ofEnv2G hg ha
    have hpe : pls = ws.map .one := by
      match ws, hlen with
      | [], _ =>
        have hg0 : Spike.Lib.Form.grp t [] = some (pls, []) := by
          simp only [group] at hgp
          split at hgp
          · rename_i pls' hg'; simp only [Option.some.injEq] at hgp; subst hgp; exact hg'
          · cases hgp
        simpa using (grp_nil_eq t hg0).1
      | [w], _ => simpa using group_one hgp
    subst hpe
    have hsa := hs
    have hpl : plLen t = some ws.length := by simpa using (group_grp hgp).2.1
    have hn' : ws.length ≤ Scc.Emit.X64.argRegs.length := by simpa [Scc.Emit.X64.argRegs] using hn
    have htl := SegW.of_next1E (((tail_edge2 (p := p) (lbl := lbl) (lsize := lsize) (c0 := c0) (lits := lits)
      (cs := cs) (bufs := bufs) (fp := fp) (ra := ra) (is := is) (i := i) hf h1 hlw hn' hz
      (_root_.Executable.labels exe).label hsa hd hin hpl hmk).tp tp).seg
      (W := W₀) (K := K) (lbl := lbl) (ms := ms fs) hF hR hlo hhi (hCd _ _ hc)
      (BlkW.withTp (hWt c0 hG pc f is a _ lits cs bufs lw zs (SubCd.whole hc) hz ⟨ws, hn, hlw⟩) tp))
    exact (SegWS.liftS fs htl hW₀).mono_post fun s c fs' ⟨h, hfs⟩ => .inr ⟨hfs, c0, f, is, a, hTt, .refl _, h⟩
  · cases hw

/-- **A lowered body with tail calls is one segment to its exits**
(`body2_segS_ofX` at `ExitC3SL`, the `ret`'s premise `retC2SL_of`, the
tail call's `tailC3SL_of`): `body2_segS_ofSL`'s premises with the tail
call's (`hWt`, `hT`) for its exclusion. -/
theorem body3_segS_ofSL {fr : Scc.Emit.X64.Frame} (hf : FrameOk fr) (h1 : fr.size ≤ 2 ^ 31)
    (hF : FStable R F) (hR : R.OK) (hlo : R.lo ≤ -(fr.size : Int)) (hhi : 16 ≤ R.hi) {fp ra : BitVec 64}
    {Cd : Int64 → List (Directive × Nat) → Prop} {Bl : Int64 → Nat → Label → Nat → Prop}
    (hCd : ∀ pc blk, Cd pc blk → CdOf exe endPc pc blk)
    {fs : List TermRun.Frame} {W₀ : Frag isa} (hW₀ : ∀ s c, W₀ s c → W s c fs)
    {G0 : Ctl → Prop} (hG0 : ∀ c c', G0 c → FrameRunM p (c, fs) (c', fs) → G0 c')
    {i : Expr → String → Nat → Option Nat}
    (hW : ∀ c0, G0 c0 → ∀ pc t s lits cs bufs blk, SubCd Cd pc blk → Kind2 fr blk →
      BlkW W₀ K exe endPc R F (bodyN2 p lbl lsize i fr fp ra c0 pc t s lits cs bufs) blk)
    (hWt : ∀ c0, G0 c0 → ∀ pc f is a s lits cs bufs lw zs,
      SubCd Cd pc ((tailDirs lw (Scc.Lower.Names.user f)).zip zs) →
      zs.length = (tailDirs lw (Scc.Lower.Names.user f)).length →
      (∃ ws : List Scc.IR.Operand, ws.length ≤ 6 ∧ getOps fr (ws.zip Scc.Emit.X64.argRegs) = .ok lw) →
      BlkW W₀ K exe endPc R F (bodyN2 p lbl lsize i fr fp ra c0 pc (.tail f is a []) s lits cs bufs)
        ((tailDirs lw (Scc.Lower.Names.user f)).zip zs))
    {T : Expr → Prop} {Ab : FragS isa}
    {lcx : Scc.Lower.Ctx} (hfrm : lcx.frames = none) {tp : UInt64} (ty : Ty)
    (hcall : CallC2 p lbl lsize lcx fr Cd Bl exe endPc R F W K ms fp ra tp fs G0 i T Ab (RetLk ty))
    (hlane : LaneC p lbl lsize lcx fr Cd Bl exe endPc R F W K ms fp ra tp fs G0 i T Ab)
    (hbuf : NewBufC p lbl lsize lcx fr Cd Bl exe endPc R F W K ms fp ra tp fs G0 i T Ab (RetLk ty))
    (hprint : PrintCallC p lbl lsize lcx fr Cd Bl exe endPc R F W K ms fp ra tp fs G0 i T Ab)
    (hadd : AddC2 p lbl lsize lcx fr Cd Bl exe endPc R F W K ms fp ra tp fs G0 i T Ab)
    (hsub : SubC2 p lbl lsize lcx fr Cd Bl exe endPc R F W K ms fp ra tp fs G0 i T Ab)
    (hpure : PureMv2 p lbl lsize lcx fr exe endPc R F fp ra tp fs G0 i T)
    (hsplit : SplitMv2 p lbl lsize lcx fr exe endPc R F fp ra tp fs G0 i T)
    (hunpack : UnpackMv2 p lbl lsize lcx fr exe endPc R F fp ra tp fs G0 i T)
    (hif : IfC2 p lbl lsize lcx fr Cd Bl exe endPc R F W K ms fp ra tp fs G0 i T)
    (hT : ∀ f is a ts, T (.tail f is a ts) → ts = [] ∧ (∃ d, p.find? (·.name == f) = some d ∧ d.argTy = .int)) :
    ∀ (e : Expr) (env : Scc.Lower.Env) (n : Nat) (l : Scc.IR.Label) (k : Nat) (r : Res2) (kk : Nat) (pc : Int64)
      (lits : List (String × Scc.Lower.LitV)) (cs bufs : List (String × Nat)),
      lowerC2 lcx env n l k e = some r → Fresh env n →
      CodeC2 fr Cd Bl kk pc r.insts r.term →
      BlocksCodeC2 fr Cd Bl (_root_.Executable.labels exe).label r.blocks →
      (∀ q ∈ lowerEnvs2 lcx env n e, ImmIn i (ofEnv2 q.2.1) q.1 ∧ T q.1 ∧ EnvTy2 q ∧ GrpL q.2.1 ∧
        LocBaseRegAt (ofEnv2 q.2.1) q.1) →
      (∀ q ∈ Scc.Lower.litWalk2 lcx.prog lits e, LitPt q ∧ CallLk lcx.prog q) →
      (∀ a lits', (.ret a, lits') ∈ Scc.Lower.litWalk2 lcx.prog lits e →
        (Scc.Lower.litAt lits' a).erase = Scc.Lower.shapeOf ty) →
      (∀ q ∈ Scc.Lower.litWalk2 lcx.prog lits e, TailLk p q) →
      (∀ q ∈ lowerEnvs2 lcx env n e, TailLen1 q) →
      Scc.Lower.countsB lcx.prog cs bufs lits e = true → xchgsB cs bufs e = true →
      ∀ c0, G0 c0 → SegWS W K p lbl ms (LetAt p lbl lsize i fr exe endPc R F fp ra tp c0 fs pc e env lits cs bufs)
        (ExitC3SL p lbl exe endPc R F fp ra tp c0 fs ty Ab T) := by
  intro e env n l k r kk pc lits cs bufs hr hfr hcode hbl hWk hL hretL htailL htailN
  have hret : RetCX p lbl lsize lcx fr Cd Bl exe endPc R F W K ms fp ra tp fs G0 i T TailLen1
      (fun q => RetLk ty q ∧ TailLk p q) (fun c0 => ExitC3SL p lbl exe endPc R F fp ra tp c0 fs ty Ab T) :=
    fun c0 pc kk env n a t ws lits cs bufs h1' h2 h3 h4 h5 =>
      (retC2SL_of (Ab := Ab) (Rk := TailLen1) hf h1 hF hR hlo hhi hCd hW₀ hW lcx tp ty c0 pc kk env n a t ws lits cs bufs
        h1' h2 h3.1 h4 h5).mono_post fun _ _ _ h => .inl h
  exact body2_segS_ofX (Rk := TailLen1) (Lk := fun q => RetLk ty q ∧ TailLk p q) hG0 hfrm
    (fun _ _ hr => ExitC3SL.trans hr) (fun _ _ _ _ h => .inl (.inr h)) (hcall.monoLk fun _ h => h.1) hlane
    (hbuf.monoLk fun _ h => h.1) hprint hadd hsub hpure hsplit hunpack hif hret
    (tailC3SL_of hf h1 hF hR hlo hhi hCd hW₀ hWt hT (fun _ h => h) (fun _ h => h.2) lcx tp ty) e env n l k r kk pc
    lits cs bufs hr hfr hcode hbl (fun q hq => have h := hWk q hq; ⟨h.1, h.2.1, htailN q hq, h.2.2⟩)
    (fun q hq => ⟨(hL q hq).1, (hL q hq).2, fun a ha => hretL a q.2 (by rw [← ha]; exact hq), htailL q hq⟩)

end Body3SL

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.tailC3SL_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.tailC3SL_of

/-- info: 'Spike.Lib.LowerX64.body3_segS_ofSL' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.body3_segS_ofSL

/-- info: 'Spike.Lib.LowerX64.PtC2.monoLk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.PtC2.monoLk

/-- info: 'Spike.Lib.LowerX64.CallC2.monoLk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.CallC2.monoLk

/-- info: 'Spike.Lib.LowerX64.NewBufC.monoLk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.NewBufC.monoLk

/-- info: 'Spike.Lib.LowerX64.grp_nil_eq' depends on axioms: [propext] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.grp_nil_eq
