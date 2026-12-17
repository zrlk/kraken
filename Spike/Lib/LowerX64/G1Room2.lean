/-
**A compiled block's stack rooms from the placement check** (x86-64; the
twin of `Spike/Lib/LowerA64/G1Room2.lean`): the `Accepted2` twins of
`ownRoom_of_placeOK`, `calleeRoom_of_placeOK`
(`Spike/Lib/LowerX64/CalleeRoom.lean`) and `calleeLim_of_placeOK`
(`Spike/Lib/LowerX64/LimRoom.lean`) at the placement check's code facts at
the theorem's immediates (`fnCode2OfPMe`), and the prologue's limit facts
inside the assembled theorem's memory side `MSAt` (the twin of
`limOk_callee_ofPlaceOK`, `Spike/Lib/LowerX64/LimOk0.lean`).

A compiled block's IR function is `func2` of its closed form
(`fnCode2OfPMe_spec2`), stack-checked, so the placement check's `fnOk1`
gives its row of the stack need table at its frame `sd + 8` (the frame and
the saved `%rbp`, `needOk1`). A plain call of `g` at a point of the block's
body is a `call` of `Names.user g` in the closed form (`call_mem_lowerC2`),
so one of the function's callees, and `g` names an earlier compiled block
(`callOrder2T`): the call site's rows `sd + 16 + ng ≤ nd` (the return
address on top).

- `lowerC2_let_sub`, `call_mem_lowerC2`, `mem_callees_func2`: a call at a
  `TailOf` the body is in the closed form's instructions, so a callee of
  `func2`;
- `row2_of_placeOK`: a compiled block's row at its frame, with the bound on
  its callees;
- `room2Own`, `room2Callee`, `lim2Callee`, `limOk2`: `Room2OwnStmt`,
  `Room2CalleeStmt`, `Lim2CalleeStmt`, `LimOk2Stmt`
  (`Spike/Lib/LowerX64/G1FnSpec.lean`).
-/
import Spike.Lib.LowerX64.G1FnSpec
import Spike.Lib.LowerX64.ProgC3
import Spike.Lib.Src.CallOrder2

namespace Spike.Lib.LowerX64

set_option autoImplicit false

open CoreLang CoreTerm
open Kraken Kraken.Promising Kraken.Promising.X64 Kraken.Promising.Lower.X64
open Scc.Cert.PlaceOK Scc.Cert.PlaceOK.X64
open Scc.Cert.Code1X64 (needOk1 callees fnOk1_of_fnCode1Ok)
open Scc.Cert.NeedX64 (row?)
open Spike.Lib.LowerShape (allInsts lowerC2 Res2 func2)
open Spike.Lib.LowerNode (compiled2 TailAt2 TailOf IsNum imms2Me)
open Spike.Lib.X64.Flow.Ret0 (limA pinA tpOf)

/-! ## A call in the closed form -/

/-- **A `let`'s body's closed form inside the `let`'s**: every instruction
of the body's closed form (at some environment, counter and label counter)
is one of the `let`'s. -/
theorem lowerC2_let_sub {cx : Scc.Lower.Ctx} {env : Scc.Lower.Env} {n : Nat} {l : Scc.IR.Label} {k : Nat}
    {y : String} {op : Op} {e : Expr} {r : Res2} (hr : lowerC2 cx env n l k (.let_ y op e) = some r) :
    ∃ env' n' k' r', lowerC2 cx env' n' l k' e = some r' ∧
      ∀ i ∈ allInsts r'.toRes1, i ∈ allInsts r.toRes1 := by
  cases op
  all_goals first
    | (obtain ⟨t, ws, sc, hq, r', -, -, he, rfl⟩ := Spike.Lib.LowerShape.lowerC2_pure_inv rfl hr
       exact ⟨_, _, _, r', he, fun i hi => by simpa [allInsts] using hi⟩)
    | (simp [lowerC2, Spike.Lib.LowerShape.pureOp] at hr; done)
    | skip
  · obtain ⟨_, _, _, _, r', -, -, he, rfl⟩ := Spike.Lib.LowerShape.lowerC2_add_inv hr
    exact ⟨_, _, _, r', he, fun i hi => by
      simp only [allInsts, List.mem_append, List.mem_cons] at hi ⊢; rcases hi with hi | hi <;> simp [hi]⟩
  · obtain ⟨_, _, _, _, r', -, -, he, rfl⟩ := Spike.Lib.LowerShape.lowerC2_sub_inv hr
    exact ⟨_, _, _, r', he, fun i hi => by
      simp only [allInsts, List.mem_append, List.mem_cons] at hi ⊢; rcases hi with hi | hi <;> simp [hi]⟩
  · obtain ⟨_, _, _, _, _, _, _, r', -, -, -, -, -, he, rfl⟩ := Spike.Lib.LowerShape.lowerC2_newBuf_inv hr
    exact ⟨_, _, _, r', he, fun i hi => by
      simp only [allInsts, List.mem_append, List.mem_cons] at hi ⊢; rcases hi with hi | hi <;> simp [hi]⟩
  · rcases Spike.Lib.LowerShape.lowerC2_call_inv hr with
      ⟨_, _, _, r', -, -, -, -, he, rfl⟩ | ⟨_, _, _, _, _, _, _, r', -, -, -, -, he, rfl⟩
    · exact ⟨_, _, _, r', he, fun i hi => by
      simp only [allInsts, List.mem_append, List.mem_cons] at hi ⊢; rcases hi with hi | hi <;> simp [hi]⟩
    · exact ⟨_, _, _, r', he, fun i hi => by
      simp only [allInsts, List.mem_append] at hi ⊢; rcases hi with hi | hi <;> simp [hi]⟩
  · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, r', -, -, -, -, -, -, -, -, he, rfl⟩ :=
      Spike.Lib.LowerShape.lowerC2_xchg_inv hr
    exact ⟨_, _, _, r', he, fun i hi => by
      simp only [allInsts, List.mem_append, List.mem_cons] at hi ⊢; rcases hi with hi | hi <;> simp [hi]⟩

/-- **A plain call at a `TailOf` a term is in its closed form**: a call of
`g`, not one of the lowering context's externs, at a `TailOf` `e` is a
`call` of `Names.user g` among the instructions of `e`'s closed form (from
any environment, counter, label and label counter). -/
theorem call_mem_lowerC2 {cx : Scc.Lower.Ctx} {x g : String} {is : List String} {a : At} {ts : List Ty}
    {e' e : Expr} (ht : TailOf (.let_ x (.call g is a ts) e') e) (hx : cx.externs.find? (·.1 == g) = none) :
    ∀ {env : Scc.Lower.Env} {n : Nat} {l : Scc.IR.Label} {k : Nat} {r : Res2},
      lowerC2 cx env n l k e = some r →
      ∃ ds ws, Scc.IR.Inst.call ds (Scc.Lower.Names.user g) ws ∈ allInsts r.toRes1 := by
  induction ht with
  | refl =>
    intro env n l k r hr
    rcases Spike.Lib.LowerShape.lowerC2_call_inv hr with
      ⟨_, _, w, _, -, -, -, -, -, rfl⟩ | ⟨_, _, _, _, _, _, _, _, hxe, -⟩
    · exact ⟨[Scc.Lower.Inv.regName "r" n], [w], by simp [allInsts]⟩
    · rw [hx] at hxe; cases hxe
  | let_ y op _ ih =>
    intro env n l k r hr
    obtain ⟨_, _, _, r', he, hsub⟩ := lowerC2_let_sub hr
    obtain ⟨ds, ws, hm⟩ := ih he
    exact ⟨ds, ws, hsub _ hm⟩
  | split a' y z _ ih =>
    intro env n l k r hr
    obtain ⟨_, _, _, _, _, -, -, -, he⟩ := Spike.Lib.LowerShape.lowerC2_split_inv hr
    exact ih he
  | unpack a' i y _ ih =>
    intro env n l k r hr
    obtain ⟨_, _, -, he⟩ := Spike.Lib.LowerShape.lowerC2_unpack_inv hr
    exact ih he
  | unpackT a' α y _ ih =>
    intro env n l k r hr
    simp [lowerC2] at hr
  | yes a' b no _ ih =>
    intro env n l k r hr
    obtain ⟨_, _, _, _, ry, rn, -, -, hy, -, rfl⟩ := Spike.Lib.LowerShape.lowerC2_ifeq_inv hr
    obtain ⟨ds, ws, hm⟩ := ih hy
    refine ⟨ds, ws, ?_⟩
    simp only [allInsts, List.mem_append, List.mem_flatMap, List.mem_cons] at hm ⊢
    rcases hm with hm | ⟨b, hb, hm⟩
    · exact .inr ⟨_, .inl (.inl rfl), hm⟩
    · exact .inr ⟨b, .inl (.inr hb), hm⟩
  | no a' b yes _ ih =>
    intro env n l k r hr
    obtain ⟨_, _, _, _, ry, rn, -, -, -, hn, rfl⟩ := Spike.Lib.LowerShape.lowerC2_ifeq_inv hr
    obtain ⟨ds, ws, hm⟩ := ih hn
    refine ⟨ds, ws, ?_⟩
    simp only [allInsts, List.mem_append, List.mem_flatMap, List.mem_cons] at hm ⊢
    rcases hm with hm | ⟨b, hb, hm⟩
    · exact .inr ⟨_, .inr (.inl rfl), hm⟩
    · exact .inr ⟨b, .inr (.inr hb), hm⟩
  | lt => intro env n l k r hr; simp [lowerC2] at hr
  | ge => intro env n l k r hr; simp [lowerC2] at hr
  | null => intro env n l k r hr; simp [lowerC2] at hr
  | nonnull => intro env n l k r hr; simp [lowerC2] at hr
  | casOk => intro env n l k r hr; simp [lowerC2] at hr
  | casFail => intro env n l k r hr; simp [lowerC2] at hr
  | caseL => intro env n l k r hr; simp [lowerC2] at hr
  | caseR => intro env n l k r hr; simp [lowerC2] at hr

/-- **A `call` of a closed form is a callee of its `func2`** (`callees`). -/
theorem mem_callees_func2 {name : Scc.IR.Sym} {ps sc hq : List Scc.IR.Reg} {r : Res2} {ds : List Scc.IR.Reg}
    {g : Scc.IR.Sym} {ws : List Scc.IR.Operand} (h : Scc.IR.Inst.call ds g ws ∈ allInsts r.toRes1) :
    g ∈ (callees (func2 name ps sc hq r)).1 := by
  simp only [allInsts, List.mem_append, List.mem_flatMap] at h
  simp only [callees, func2, List.flatMap_cons, List.mem_append, List.mem_flatMap, List.mem_filterMap]
  rcases h with h | ⟨b, hb, h⟩
  · exact .inl ⟨_, h, rfl⟩
  · exact .inr ⟨b, hb, _, h, rfl⟩


/-! ## The rows -/

section Place

variable {cfg : Scc.Config} {pcfg : Scc.Cert.PlaceOK.Config} {Λ : Scc.Sem.Layout} {p : Prog}
  {sizes : List Nat} {labelOffs : List (String × Nat)}
  (h : placeOKAt pcfg (lay2 Λ p) (Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs) = true)

set_option hygiene false in
/-- The output. -/
local notation "OUT" => Out.ofEmitted (Scc.Lower.X64.lowerAll cfg p) sizes labelOffs

set_option hygiene false in
/-- The `j`th compiled block's code facts at the theorem's immediates. -/
local notation "FC" j:max d:max hd:max => fnCode2OfPMe hp h Λ j d hd

/-! ### Over a code facts family

The facts below read a block's code facts only through its frame and
lowering context: `FC` is any family of `FnCode3` code facts of the
compiled blocks with the placement check's lowering data (`hs2`), lowering
contexts (`hlcx`) and, for a plain call, the call order (`hord`). -/

section Fam

variable {exe : _root_.Executable} {cells : List (Directive × Nat)} {endPc : Int64} {RaOk : BitVec 64 → Prop}
  {Cd : BitVec 64 → Int64 → List (Directive × Nat) → Prop} {i : Expr → String → Nat → Option Nat}
  {T : Nat → Expr → Prop}
  (F : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d → FnCode3 exe cells endPc RaOk Cd i (T j) d)
  (hs2 : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
    ∃ w : Spike.Lib.LowerNode.Low2, Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧ (F j d hd).na = w.na ∧
      func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc w.hp w.r ∈
        (Scc.Lower.X64.lowerAll cfg p).low.ir.funcs ∧
      (F j d hd).fr = frOf (Scc.Lower.X64.lowerAll cfg p).low.ir
        (func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc w.hp w.r))

include h hs2 in
/-- **A compiled block's row at its frame** (`row2_of_placeOK` at a family). -/
theorem rowF_of_placeOK {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) :
    ∃ (w : Spike.Lib.LowerNode.Low2) (a : String) (nf : Nat),
      Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧
      row? (OUT).place.need (Scc.Lower.Names.user d.name) = some (a, (F j d hd).fr.size + 8, nf) ∧
      (F j d hd).fr.size + 8 ≤ nf ∧
      ∀ g ∈ (callees (func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc w.hp
          w.r)).1, ∀ a' fg ng, row? (OUT).place.need g = some (a', fg, ng) →
            (F j d hd).fr.size + 8 + 8 + ng ≤ nf := by
  obtain ⟨w, hw, -, hmem, hfr⟩ := hs2 j d hd
  have hc := fnCode1_of_placeOKAt h (lowerAll_place_ir cfg p sizes labelOffs)
  obtain ⟨n, hn⟩ := mem_starts _ 0 hmem
  have h1 := needOk1_of_fnOk1 (fnOk1_of_fnCode1Ok hc hn rfl)
  rw [← hfr] at h1
  obtain ⟨a, nf, hr, hle, hcal⟩ := needOk1_row h1
  exact ⟨w, a, nf, hw, hr, hle, hcal⟩

include h hs2 in
/-- **A compiled block's room covers its frame, its saved `%rbp` and the
slack** (`room2Own` at a family). -/
theorem roomOwnF : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (s : Nat) (lo : Int),
    NeedRoomX (OUT).place.need (Scc.Lower.Names.user d.name) s lo →
      lo ≤ -(((F j d hd).fr.size : Int) + 8 + s) := by
  intro j d hd s lo hR
  obtain ⟨-, a, nf, -, hr, hle, -⟩ := rowF_of_placeOK h F hs2 hd
  obtain ⟨a', f', n, hr', hlo⟩ := hR
  rw [hr] at hr'
  cases hr'
  omega

variable (hlcx : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d),
    (F j d hd).lcx = Spike.Lib.LowerNode.lcx2 p cfg.layout.obj d)
  (hord : ∀ (j : Nat) (d : Decl), (compiled2 p)[j]? = some d → ∀ {x g : String} {is : List String} {a : At}
    {ts : List Ty} {e' : Expr}, TailOf (.let_ x (.call g is a ts) e') d.body →
    (Scc.Frontend.externs p).find? (·.1 == g) = none → ∀ {dg : Decl}, p.find? (·.name == g) = some dg →
    ∃ j', j' < j ∧ (compiled2 p)[j']? = some dg)

include h hs2 hlcx hord in
/-- **The callee of a plain call at a point of a compiled block**
(`callee2_of_placeOK` at a family). -/
theorem calleeF_of_placeOK {j : Nat} {d : Decl} (hd : (compiled2 p)[j]? = some d) {x g : String} {a : At}
    {e : Expr} (ht : TailAt2 p j (.let_ x (.call g [] a []) e)) (hcl : Spike.Lib.LowerCall.Callee (F j d hd).lcx g) :
    ∃ (j' : Nat) (dg : Decl) (_ : (compiled2 p)[j']? = some dg), j' < j ∧ dg.name = g ∧
      ∃ (a1 : String) (nd : Nat) (a2 : String) (fg ng : Nat),
        row? (OUT).place.need (Scc.Lower.Names.user d.name) = some (a1, (F j d hd).fr.size + 8, nd) ∧
        row? (OUT).place.need (Scc.Lower.Names.user g) = some (a2, fg, ng) ∧
        (F j d hd).fr.size + 8 + 8 + ng ≤ nd := by
  have hl := hlcx j d hd
  obtain ⟨hx, dg, hf, -⟩ := hcl
  rw [hl] at hx hf
  obtain ⟨j', hlt, hj'⟩ := hord j d hd (ht d hd) hx hf
  have hn : dg.name = g := by simpa using List.find?_some hf
  obtain ⟨w, a1, nd, hw, hr, -, hcal⟩ := rowF_of_placeOK h F hs2 hd
  obtain ⟨-, a2, ng, -, hrg, -, -⟩ := rowF_of_placeOK h F hs2 hj'
  rw [hn] at hrg
  obtain ⟨ds, ws, hm⟩ := call_mem_lowerC2 (cx := Spike.Lib.LowerNode.lcx2 p cfg.layout.obj d) (ht d hd) hx hw.2.2
  exact ⟨j', dg, hj', hlt, hn, a1, nd, a2, _, ng, hr, hrg, hcal _ (mem_callees_func2 hm) _ _ _ hrg⟩

include h hs2 hlcx hord in
/-- **A plain call's callee room** (`room2Callee` at a family). -/
theorem roomCalleeF : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (x g : String) (a : At) (e : Expr)
    (s : Nat) (lo : Int),
    TailAt2 p j (.let_ x (.call g [] a []) e) → Spike.Lib.LowerCall.Callee (F j d hd).lcx g →
    NeedRoomX (OUT).place.need (Scc.Lower.Names.user d.name) s lo →
    ∃ (j' : Nat) (dg : Decl) (_ : (compiled2 p)[j']? = some dg), j' < j ∧ dg.name = g ∧
      NeedRoomX (OUT).place.need (Scc.Lower.Names.user g) s (lo + ((F j d hd).fr.size : Int) + 16) := by
  intro j d hd x g a e s lo ht hcl hR
  obtain ⟨j', dg, hj', hlt, hn, a1, nd, a2, fg, ng, hr, hrg, hle⟩ :=
    calleeF_of_placeOK h F hs2 hlcx hord hd ht hcl
  refine ⟨j', dg, hj', hlt, hn, a2, fg, ng, hrg, ?_⟩
  obtain ⟨a', f', n, hr', hlo⟩ := hR
  rw [hr] at hr'
  cases hr'
  omega

include h hs2 hlcx hord in
/-- **A plain call's callee limit room** (`lim2Callee` at a family). -/
theorem limCalleeF : ∀ (j : Nat) (d : Decl) (hd : (compiled2 p)[j]? = some d) (x g : String) (a : At) (e : Expr)
    (G : Val → Prop) (sp sp' : Nat),
    TailAt2 p j (.let_ x (.call g [] a []) e) → Spike.Lib.LowerCall.Callee (F j d hd).lcx g →
    sp' + (F j d hd).fr.size + 16 = sp →
    LimRoomX (OUT).place.need (Scc.Lower.Names.user d.name) G sp →
    LimRoomX (OUT).place.need (Scc.Lower.Names.user g) G sp' := by
  intro j d hd x g a e G sp sp' ht hcl hsp hL
  obtain ⟨j', dg, hj', hlt, hn, a1, nd, a2, fg, ng, hr, hrg, hle⟩ :=
    calleeF_of_placeOK h F hs2 hlcx hord hd ht hcl
  refine ⟨a2, fg, ng, hrg, fun v hv => ?_⟩
  obtain ⟨a', f', n, hr', hv'⟩ := hL
  rw [hr] at hr'
  cases hr'
  have := hv' v hv
  omega

end Fam

/-- **A compiled block's row at its frame** from the placement check: the
`j`th compiled block's closed form (`LowC2`, data `w`) and its row of the
stack need table at its code facts' frame `sd` and saved `%rbp`, with a
need `nf ≥ sd + 8` covering them, the return address and each callee's
need. -/
theorem row2_of_placeOK (hp : Scc.Lower.Accepted2 p = true) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) :
    ∃ (w : Spike.Lib.LowerNode.Low2) (a : String) (nf : Nat),
      Spike.Lib.LowerNode.LowC2 p cfg.layout.obj d w ∧
      row? (OUT).place.need (Scc.Lower.Names.user d.name) = some (a, (FC j d hd).fr.size + 8, nf) ∧
      (FC j d hd).fr.size + 8 ≤ nf ∧
      ∀ g ∈ (callees (func2 (Scc.Lower.Names.user d.name) (Spike.Lib.LowerShape.paramsR d w.na) w.sc w.hp
          w.r)).1, ∀ a' fg ng, row? (OUT).place.need g = some (a', fg, ng) →
            (FC j d hd).fr.size + 8 + 8 + ng ≤ nf := by
  exact rowF_of_placeOK h (fun j d hd => FnCode3.ofC2 (fnCode2OfPMe hp h Λ j d hd)) (fun j d hd => fnCode2OfPMe_spec2 hp h Λ j d hd) hd

/-- **`Room2OwnStmt`**: a compiled block's room covers its frame, its saved
`%rbp` and the slack (its row's need is at least `sd + 8`). -/
theorem room2Own (hp : Scc.Lower.Accepted2 p = true) : Room2OwnStmt h hp := by
  exact roomOwnF h (fun j d hd => FnCode3.ofC2 (fnCode2OfPMe hp h Λ j d hd)) (fun j d hd => fnCode2OfPMe_spec2 hp h Λ j d hd)

/-- **The callee of a plain call at a point of a compiled block**: the
earlier compiled block `dg` named `g`, and the call site's rows: the
caller's need `nd` covers its frame, its saved `%rbp`, the return address
and `g`'s need `ng`. -/
theorem callee2_of_placeOK (hp : Scc.Lower.Accepted2 p = true) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) {x g : String} {a : At} {e : Expr}
    (ht : TailAt2 p j (.let_ x (.call g [] a []) e)) (hcl : Spike.Lib.LowerCall.Callee (FC j d hd).lcx g) :
    ∃ (j' : Nat) (dg : Decl) (_ : (compiled2 p)[j']? = some dg), j' < j ∧ dg.name = g ∧
      ∃ (a1 : String) (nd : Nat) (a2 : String) (fg ng : Nat),
        row? (OUT).place.need (Scc.Lower.Names.user d.name) = some (a1, (FC j d hd).fr.size + 8, nd) ∧
        row? (OUT).place.need (Scc.Lower.Names.user g) = some (a2, fg, ng) ∧
        (FC j d hd).fr.size + 8 + 8 + ng ≤ nd := by
  exact calleeF_of_placeOK h (fun j d hd => FnCode3.ofC2 (fnCode2OfPMe hp h Λ j d hd)) (fun j d hd => fnCode2OfPMe_spec2 hp h Λ j d hd) (fun j d hd => (fnCode2OfPMe_spec hp h Λ j d hd).1) (fun j d hd _ _ _ _ _ _ ht hx _ hf => Spike.Lib.LowerNode.callOrder2T hp hd ht hx hf) hd ht hcl

/-- **`Room2CalleeStmt`**: at a plain call of `g` at a point of the `j`th
compiled block whose room is at `lo` below its entry `%rsp`, the callee is
an earlier compiled block named `g` whose room is at `lo + sd + 16` (below
the caller's frame `sd`, its saved `%rbp` and the return address). -/
theorem room2Callee (hp : Scc.Lower.Accepted2 p = true) : Room2CalleeStmt h hp := by
  exact roomCalleeF h (fun j d hd => FnCode3.ofC2 (fnCode2OfPMe hp h Λ j d hd)) (fun j d hd => fnCode2OfPMe_spec2 hp h Λ j d hd) (fun j d hd => (fnCode2OfPMe_spec hp h Λ j d hd).1) (fun j d hd _ _ _ _ _ _ ht hx _ hf => Spike.Lib.LowerNode.callOrder2T hp hd ht hx hf)

/-- **`Lim2CalleeStmt`**: at the same call, the caller's limit room at its
entry `%rsp` `sp` gives the callee's at its entry `sp'`, `sd + 16` below. -/
theorem lim2Callee (hp : Scc.Lower.Accepted2 p = true) : Lim2CalleeStmt h hp := by
  exact limCalleeF h (fun j d hd => FnCode3.ofC2 (fnCode2OfPMe hp h Λ j d hd)) (fun j d hd => fnCode2OfPMe_spec2 hp h Λ j d hd) (fun j d hd => (fnCode2OfPMe_spec hp h Λ j d hd).1) (fun j d hd _ _ _ _ _ _ ht hx _ hf => Spike.Lib.LowerNode.callOrder2T hp hd ht hx hf)

set_option hygiene false in
/-- The runtime's layout of the output at the theorem's immediates. -/
local notation "Ly" => Spike.Lib.X64.Rt.RuntimeLayout.ofPlaceOK h (imms2Me Λ p)

set_option hygiene false in
/-- The canonical load's memory of the output. -/
local notation "M0" => Spike.Lib.X64.PhRec.m0Of (Ly).Λ (Scc.Cert.PlaceOK.Out.prog (OUT)) (OUT).secs

/-- **`LimOk2Stmt`**: the prologue's limit facts inside `MSAt` at any
frames, the abort and the invariant: the limit word a runtime word, mapped
(`rt_limOk` at no label placed, `limOk_toAX`), unmapped in `F` and with
room by the premises, at the state's `%fs` base (`limOk_fsBase`). -/
theorem limOk2 (hp : Scc.Lower.Accepted2 p = true) : LimOk2Stmt h hp := by
  intro J F fs σ fsz htp hun hroom
  refine limOk_fsBase htp ?_
  have e : tpOf (pinA (Ly).lab + 0#64 + 8#64) = tpOf ((Ly).pinA + 0#64 + 8#64) := by
    rw [Spike.Lib.X64.Rt.pinA_lab0 (Ly)]
  have h0 := Spike.Lib.X64.Rt.rt_limOk (L := Ly) (μ := Spike.Lib.X64.PhRec.μ (Ly)) (rd := IsNum)
    (G := Spike.Lib.X64.PhRec.GOf Ly M0) (own := Spike.Lib.X64.PhRec.own (Ly)) (lbl := fun _ => none)
    (lsize := fun _ => 0) (Spike.Lib.X64.Rt.rtFree_none _ fun _ => rfl) (Z := BitVec.allOnes 64)
    (fun v _ => by have := (v.setWidth 64).isLt; simp only [BitVec.toNat_allOnes]; omega)
  have h1 := limOk_toAX (p := p) (ar := Spike.Lib.X64.Rt.arOf (Ly).Λ)
    (J := Spike.Lib.AllocReach.IN (Spike.Lib.X64.Rt.arOf (Ly).Λ) (fun _ => none) (fun _ => 0) J)
    (ab := ab2 p (Ly).lab) h0
  rw [← e] at h1
  revert hroom
  generalize ab2 p (Ly).lab = ab at h1 ⊢
  cases ab <;> exact fun hroom => ⟨h1.rt, h1.mp, hun, hroom, h1.al⟩

end Place

end Spike.Lib.LowerX64

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerX64.lowerC2_let_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.lowerC2_let_sub

/-- info: 'Spike.Lib.LowerX64.call_mem_lowerC2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.call_mem_lowerC2

/-- info: 'Spike.Lib.LowerX64.mem_callees_func2' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.mem_callees_func2

/-- info: 'Spike.Lib.LowerX64.row2_of_placeOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.row2_of_placeOK

/-- info: 'Spike.Lib.LowerX64.room2Own' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.room2Own

/-- info: 'Spike.Lib.LowerX64.callee2_of_placeOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.callee2_of_placeOK

/-- info: 'Spike.Lib.LowerX64.room2Callee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.room2Callee

/-- info: 'Spike.Lib.LowerX64.lim2Callee' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.lim2Callee

/-- info: 'Spike.Lib.LowerX64.limOk2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.limOk2

/-- info: 'Spike.Lib.LowerX64.rowF_of_placeOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.rowF_of_placeOK

/-- info: 'Spike.Lib.LowerX64.roomOwnF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.roomOwnF

/-- info: 'Spike.Lib.LowerX64.calleeF_of_placeOK' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.calleeF_of_placeOK

/-- info: 'Spike.Lib.LowerX64.roomCalleeF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.roomCalleeF

/-- info: 'Spike.Lib.LowerX64.limCalleeF' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerX64.limCalleeF
