import WeakCore.S4GQRun
import WeakCore.RSkelLet
import WeakCore.RArm

/-! The general `callc` rule: a restricted body may `callc (.var y)` for ANY variable `y` whose checker type is a
restricted code type.  The type is read from the checker's binder table of the declaration,
`declTbl p d = (d.arg, d.argTy) :: checkBinders p (declCx d) d.body`: every entry for `y` must be
`Code(σ, τ; restricted F S ro)`, and the call is charged the largest such `F`. -/
namespace S4Fuel
open S4Run (restrictedCoreProg_shape loopQA_stepC)
open CoreLang CoreTerm CoreTyping TermRun TermSound TermClose TermTv RCoarse RSkel

/-! ### Loop-part helpers -/

/-- The kind lookup and argument code kind `restrictedCoreDeclOK` passes to `restrictedCoreOK`. -/
def kindOfP (p : Prog) (f : String) : Option DeclKind := (p.find? (·.name == f)).map (·.kind)
/-- `e` has no tail call to `s`. -/
def noTailTo (s : String) : Expr → Bool
  | .let_ _ _ e | .split _ _ _ e | .unpack _ _ _ e | .unpackT _ _ _ e | .openPub _ _ _ _ e | .region _ _ _ _ e =>
      noTailTo s e
  | .case _ _ e₁ _ e₂ | .ifnull _ e₁ _ e₂ | .parity _ _ e₁ e₂ | .ifeq _ _ e₁ e₂ | .iflt _ _ _ e₁ e₂
  | .cas _ _ _ _ _ _ e₁ e₂ | .casp _ _ _ _ _ _ _ _ e₁ e₂ => noTailTo s e₁ && noTailTo s e₂
  | .ret _ => true
  | .tail f _ _ _ => f != s
theorem merge_noTail {a b : Tail} (h : a.merge b = .noTail) : a = .noTail ∧ b = .noTail := by
  cases a <;> cases b <;> simp_all [Tail.merge] <;> (split at h <;> simp_all)
/-- A body the loop rule judges `noTail` has no self tail. -/
theorem noTailTo_of_selfBoundW {d : Decl} {vs dec nam tup guard} {e : Expr}
    (h : selfBoundW d vs dec nam tup guard e = .noTail) : noTailTo d.name e = true := by
  fun_induction selfBoundW d vs dec nam tup guard e <;>
    first
    | (simp_all [noTailTo]; done)
    | (have := merge_noTail h; simp_all [noTailTo]; done)
    | (exfalso; simp (config := { zetaDelta := true }) only at h
       split at h <;> (try split at h) <;> simp at h)
/-- The loop part: no batch loop, no self tail and `c = 0`; `loop B`, a counter bound `c ≤ B` with `LoopQB`. -/
def LoopPart (d : Decl) (c : Nat) (e : Expr) (env : Env) : Prop :=
  match d.kind with
  | .restricted _ _ _ none => noTailTo d.name e = true ∧ c = 0
  | .restricted _ _ _ (some B) => c ≤ B ∧ LoopQB d c e env
  | _ => False
theorem noShadow_fresh {d : Decl} (h : noShadow d = true) : d.body.binders.Nodup ∧ d.arg ∉ d.body.binders := by
  simp only [noShadow, beq_iff_eq] at h
  have hn := (eraseDups_len _).2 h
  rw [List.cons_append, List.nodup_cons, List.nodup_append] at hn
  exact ⟨hn.2.2.1, fun hm => hn.1 (List.mem_append_right _ hm)⟩
/-- Entry arithmetic: a body entered at counter bound `B` is charged at most the declaration's fuel. -/
theorem entry_le (F B : Nat) : F + B * F = (B + 1) * F := by rw [Nat.succ_mul]; omega
/-- New names that come from the code's binders keep the binders fresh. -/
theorem fresh_ext {t e' : Expr} {env new : Env}
    (hsl : List.Sublist ((new.map (·.1)).reverse ++ e'.binders) t.binders) (hnd : t.binders.Nodup)
    (hfr : ∀ z ∈ t.binders, lookupE env z = none) :
    e'.binders.Nodup ∧ (∀ z ∈ e'.binders, lookupE (new ++ env) z = none) ∧
      (∀ z ∈ new.map (·.1), lookupE env z = none) := by
  have hnd' := List.nodup_append.1 (hnd.sublist hsl)
  refine ⟨hnd'.2.1, fun z hz => ?_, fun z hz => hfr z (hsl.subset (List.mem_append_left _ (List.mem_reverse.2 hz)))⟩
  have hn : z ∉ new.map (·.1) := fun hm => hnd'.2.2 z (List.mem_reverse.2 hm) z hz rfl
  rw [lookupE_app_ne hn]; exact hfr z (hsl.subset (List.mem_append_right _ hz))
/-- The loop part along a step: the no-loop part by `noTailTo`, the loop part by `LoopQB`. -/
theorem loopPart_map {d : Decl} {c : Nat} {t e' : Expr} {env env' : Env}
    (h1 : noTailTo d.name t = true → noTailTo d.name e' = true) (h2 : LoopQB d c t env → LoopQB d c e' env')
    (h : LoopPart d c t env) : LoopPart d c e' env' := by
  revert h
  unfold LoopPart
  split
  · exact fun h => ⟨h1 h.1, h.2⟩
  · exact fun h => ⟨h.1, h2 h.2⟩
  · exact id
/-- The callee's kind, read off the restricted rule at a call or a non-self tail. -/
theorem kindOfP_restricted {p : Prog} {f : String} (h : (match kindOfP p f with
    | some (.restricted ..) => true | _ => false) = true) :
    ∃ d fu st ro l, p.find? (·.name == f) = some d ∧ d.kind = .restricted fu st ro l := by
  unfold kindOfP at h
  cases hf : p.find? (·.name == f) with
  | none => simp [hf] at h
  | some d =>
    cases hk : d.kind <;> simp [hf, hk] at h
    exact ⟨d, _, _, _, _, rfl, hk⟩
/-- A sum introduction (`inl`/`inr`): may allocate a boxed block (`injM`). -/
def sumIntro : Op → Bool
  | .inl .. | .inr .. => true
  | _ => false

/-! ### The rule (CoreTerm: `restrictedCoreOK`, `fuelOf`, `declTbl`) -/









def bodyFuel (p : Prog) (d : Decl) : Nat := fuelOf (declFuel p) d.name (declTbl p d) d.body



/-! ### Reading the rule -/

theorem le_foldl_max : ∀ (l : List Nat) (a n : Nat), n ∈ l ∨ n ≤ a → n ≤ l.foldl max a
  | [], a, n, h => by simp at h; simpa using h
  | b :: l, a, n, h => by
      simp only [List.foldl_cons]
      apply le_foldl_max l (max a b) n
      rcases h with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact .inr (Nat.le_max_right _ _)
        · exact .inl h
      · exact .inr (Nat.le_trans h (Nat.le_max_left _ _))

/-- An admitted target's every table entry is a restricted code type, of fuel at most the charge. -/
theorem codeCallOK_entry {tbl : Tbl} {y : String} (h : codeCallOK tbl (.var y) = true) {U : Ty} (hU : (y, U) ∈ tbl) :
    ∃ σ τ F S ro, U = .code σ τ (.restricted F S ro) ∧ F ≤ codeCallFuel tbl (.var y) := by
  simp only [codeCallOK, Bool.and_eq_true, List.all_eq_true] at h
  have hm : codeFuel U ∈ codeEntries tbl y := List.mem_map.2 ⟨(y, U), List.mem_filter.2 ⟨hU, by simp⟩, rfl⟩
  have hs := h.2 _ hm
  cases U with
  | code σ τ k =>
      cases k with
      | restricted F S ro =>
          refine ⟨σ, τ, F, S, ro, rfl, ?_⟩
          simp only [codeCallFuel]
          exact le_foldl_max _ 0 F (.inl (List.mem_map.2 ⟨some F, hm, rfl⟩))
      | plain => simp [codeFuel] at hs
  | _ => simp [codeFuel] at hs



/-! ### Segments -/

/-- Code `e` over `env` at type arguments `σs` inside an invocation of the restricted declaration `d` at counter
bound `c`: the rule holds, binders are fresh, and the checker-context state `St` (skeleton invariant) holds. -/
def Seg (p : Prog) (d : Decl) (c : Nat) (σs : List Ty) (e : Expr) (env : Env) : Prop :=
  p.find? (·.name == d.name) = some d ∧ restrictedCoreOK d.name (kindOfP p) (declTbl p d) e = true ∧
    e.binders.Nodup ∧ (∀ z ∈ e.binders, lookupE env z = none) ∧ St p (declTbl p d) σs e env ∧
    (∃ bs lits prs, ArgD p d.name bs lits prs e env) ∧ LoopPart d c e env

def segMu (p : Prog) (d : Decl) (c : Nat) (e : Expr) : Nat :=
  fuelOf (declFuel p) d.name (declTbl p d) e + c * bodyFuel p d

abbrev Fr := Decl × Nat

/-- The top `ds.length` frames are pending segments, for the value each returns (at the frame's type). -/
def FramesOK (p : Prog) : List Fr → List Frame → Prop
  | [], _ => True
  | (d, c) :: ds, fr :: frs => (∀ ws, Seg p d c fr.σs fr.body ((fr.x, fr.ty, ws) :: fr.env)) ∧ FramesOK p ds frs
  | _ :: _, [] => False

def framesMu (p : Prog) : List Fr → List Frame → Nat
  | (d, c) :: ds, fr :: frs => segMu p d c fr.body + framesMu p ds frs
  | _, _ => 0

def Inv (p : Prog) (th : TTh) (d : Decl) (c : Nat) (ds : List Fr) : Prop :=
  Seg p d c th.σs th.term th.env ∧ FramesOK p ds th.stack

def mu (p : Prog) (th : TTh) (d : Decl) (c : Nat) (ds : List Fr) : Nat :=
  segMu p d c th.term + framesMu p ds th.stack

/-- Well-kinded entry type arguments. -/
def EntryK (d : Decl) (σs : List Ty) : Prop := KindsOK (declCx d).ke σs ∧ (declCx d).ke.length ≤ σs.length

/-! ### Entry -/

theorem declTbl_ok {p : Prog} {d : Decl} (h : (checkBinders p (declCx d) d.body).isOk = true) :
    ∃ l, checkBinders p (declCx d) d.body = .ok l ∧ declTbl p d = (d.arg, d.argTy) :: l := by
  cases hc : checkBinders p (declCx d) d.body with
  | ok l => exact ⟨l, rfl, by unfold declCx at hc; unfold declTbl; rw [hc]⟩
  | error _ => simp [hc, Except.isOk, Except.toBool] at h

theorem st_entry {p : Prog} {d : Decl} {σs : List Ty} {ws : List Word}
    (h : (checkBinders p (declCx d) d.body).isOk = true) (hK : EntryK d σs) :
    St p (declTbl p d) σs d.body [(d.arg, close σs d.argTy, ws)] := by
  obtain ⟨l, hc, ht⟩ := declTbl_ok h
  refine ⟨declCx d, l, hc, fun z hz => by rw [ht]; exact List.mem_cons_of_mem _ hz, ⟨fun y T b hm => ?_, ?_⟩,
    fun y T b hm => ?_, hK.1, hK.2⟩
  · simp only [declCx, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨_, ws, by simp [lookupE], rfl⟩
  · intro tn hm; simp [declCx] at hm
  · simp only [declCx, List.mem_singleton, Prod.mk.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact ⟨_, by rw [ht]; exact List.mem_cons_self .., rfl⟩

theorem declOK {p : Prog} (hR : RestrictedCoreProg p) {d : Decl} (hd : p.find? (·.name == d.name) = some d)
    {fu st : Nat} {ro : Bool} {l : Option Nat} (hk : d.kind = .restricted fu st ro l) :
    noShadow d = true ∧ (l = none → selfBound d d.body = .noTail) ∧
      (checkBinders p (declCx d) d.body).isOk = true ∧ restrictedCoreOK d.name (kindOfP p) (declTbl p d) d.body = true ∧
      (loopBound d + 1) * bodyFuel p d ≤ fu := by
  obtain ⟨hok, -⟩ := hR.2 d (List.mem_of_find?_eq_some hd)
  unfold restrictedCoreDeclOK at hok
  rw [hk] at hok
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
  refine ⟨h1, fun hl => ?_, h3, h4, h5⟩
  subst hl
  generalize selfBound d d.body = sb at h2
  cases sb <;> simp_all

theorem seg_body {p : Prog} (hR : RestrictedCoreProg p) {d : Decl} (hd : p.find? (·.name == d.name) = some d)
    {fu st : Nat} {ro : Bool} {l : Option Nat} (hk : d.kind = .restricted fu st ro l) {c : Nat} {σs : List Ty}
    {ws : List Word} (hK : EntryK d σs) (hl : LoopPart d c d.body [(d.arg, close σs d.argTy, ws)]) :
    Seg p d c σs d.body [(d.arg, close σs d.argTy, ws)] := by
  obtain ⟨hns, -, hok, hcore, -⟩ := declOK hR hd hk
  obtain ⟨_, hlc⟩ := hR.2 d (List.mem_of_find?_eq_some hd)
  obtain ⟨hnd, hna⟩ := noShadow_fresh hns
  have hA2 : loopArgBad p d.name d.allNames [] [] d.body = none := by
    have h := hlc
    simp only [loopCallsOK, Bool.and_eq_true, Option.isNone_iff_eq_none] at h
    exact h.2
  refine ⟨hd, hcore, hnd, fun z hz => ?_, st_entry hok hK, ⟨_, _, _, argD_decl hA2 _ ws⟩, hl⟩
  have hne : d.arg ≠ z := fun he => hna (he ▸ hz)
  simp [lookupE, hne]

theorem seg_entry {p : Prog} (hR : RestrictedCoreProg p) {d : Decl} (hd : p.find? (·.name == d.name) = some d)
    {fu st : Nat} {ro : Bool} {l : Option Nat} (hk : d.kind = .restricted fu st ro l) {σs : List Ty} {ws : List Word}
    (hK : EntryK d σs) (hL : ∀ B, l = some B → LoopQB d B d.body [(d.arg, close σs d.argTy, ws)]) :
    ∃ c, Seg p d c σs d.body [(d.arg, close σs d.argTy, ws)] ∧ segMu p d c d.body ≤ declFuel p d.name := by
  have hdf : declFuel p d.name = fu := by simp [declFuel, hd, hk]
  obtain ⟨-, hsb, -, -, hfu⟩ := declOK hR hd hk
  rw [hdf]
  cases l with
  | none =>
    have hsbv := hsb rfl
    refine ⟨0, seg_body hR hd hk hK ?_, ?_⟩
    · simp only [LoopPart, hk]; exact ⟨noTailTo_of_selfBoundW hsbv, by simp⟩
    · simp only [segMu, loopBound, hk, bodyFuel] at hfu ⊢; omega
  | some B =>
    refine ⟨B, seg_body hR hd hk hK ?_, ?_⟩
    · simp only [LoopPart, hk]; exact ⟨Nat.le_refl B, hL B rfl⟩
    · have := entry_le (bodyFuel p d) B
      simp only [loopBound, hk] at hfu
      simp only [segMu, bodyFuel] at this hfu ⊢; omega

/-! ### Checker facts at calls -/

theorem enter_σs {g : G} {th th' : TTh} {f : String} {ts : List Ty} {a : At} (h : enter g th f ts a = some th') :
    th'.σs = (ts.map (close th.σs)).reverse := by
  simp only [enter, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at h
  obtain ⟨_, -, ⟨_, _⟩, -, rfl⟩ := h; rfl

theorem kindsOK_nil : KindsOK [] [] :=
  ⟨fun k h => by simp [KEnv.ask] at h, fun k h => by simp [KEnv.ask] at h, fun σ h => by simp at h⟩

/-- A `let`'s checker state: the operation's typing in some agreeing context. -/
theorem st_letOp {p : Prog} {tbl : Tbl} {σs : List Ty} {env : Env} {x : String} {op : Op} {e : Expr}
    (hS : St p tbl σs (.let_ x op e) env) :
    ∃ cx cx', OpT p cx x op cx' ∧ SkC cx σs env ∧ KT cx tbl ∧ KindsOK cx.ke σs ∧ cx.ke.length ≤ σs.length := by
  obtain ⟨cx, l, hc, -, hSk, hK, hk, hlen⟩ := hS
  simp only [checkBinders, bind_ok_iff] at hc
  obtain ⟨cx', hco, -⟩ := hc
  exact ⟨cx, cx', checkOp_sound p cx x op cx' hco, hSk, hK, hk, hlen⟩

theorem st_tailInst {p : Prog} {tbl : Tbl} {σs : List Ty} {env : Env} {f : String} {is : List String} {a : At}
    {ts : List Ty} (hS : St p tbl σs (.tail f is a ts) env) :
    ∃ cx d at_ rt, p.find f = .ok d ∧ instantiate cx d is ts = .ok (at_, rt) ∧ KindsOK cx.ke σs ∧
      cx.ke.length ≤ σs.length := by
  obtain ⟨cx, l, hc, -, -, -, hk, hlen⟩ := hS
  simp only [checkBinders, bind_ok_iff] at hc
  obtain ⟨_, ht, -⟩ := hc
  unfold tailCheck at ht
  simp only [bind_ok_iff] at ht
  obtain ⟨d, hd, ⟨at_, rt⟩, hi, -⟩ := ht
  exact ⟨cx, d, at_, rt, hd, hi, hk, hlen⟩

theorem entryK_call {cx : Cx} {σs ts : List Ty} {d : Decl} {is : List String} {at_ rt : Ty}
    (hk : KindsOK cx.ke σs) (hlen : cx.ke.length ≤ σs.length) (hi : instantiate cx d is ts = .ok (at_, rt)) :
    EntryK d (ts.map (close σs)).reverse := by
  obtain ⟨us, hl, -, -⟩ := instantiate_ok hi
  refine ⟨KindsOK_call KindSound.zero_close hk hlen hi, ?_⟩
  simp [declCx, hl]

theorem entryK_nil {d : Decl} (h : d.tparams = []) : EntryK d [] := by
  refine ⟨?_, by simp [declCx, h]⟩
  show KindsOK (d.tparams.reverse.map some) []
  rw [h]; exact kindsOK_nil

/-- The callee of a `callc` through a variable: a monomorphic declaration of the variable's run-time code kind. -/
theorem callc_kind6 {p : Prog} {E : TEnv} {Tot : Res} {th : TTh} {x y : String} {a : At} {e : Expr}
    {σr τr : Ty} {k : CodeKind} {ws : List Word} (hre : ThInvRE p E th Tot)
    (ht : th.term = .let_ x (.callc (.var y) a) e) (hl : lookupE th.env y = some (.code σr τr k, ws)) :
    ∃ i d0, ws.map (·.val) = [.loc ⟨i, 0⟩ 0] ∧ p[i]? = some d0 ∧ p.find? (·.name == d0.name) = some d0 ∧
      KindLe d0 k ∧ d0.tparams = [] := by
  obtain ⟨ρ, η, cx, Rf, Rs, -, hE, hTK, -, hi, -⟩ := hre
  have hTy := hTK.1
  rw [ht] at hTy
  cases hTy with
  | let_ hop he =>
    cases hop with
    | @callc c₁ _ _ _ _ tf' σ τ t' htf hc hu _ hsub hb =>
      obtain ⟨rt1, ws1, hl1, hvr, hLay⟩ := hi.1.2.1 y _ (peek_var htf)
      rw [hl] at hl1; cases hl1
      cases tf' with
      | code σ' τ' k' =>
        have hk := hLay.2.1
        simp only [close, substTs, skel, etok, Ty.code.injEq] at hk
        obtain ⟨-, -, rfl⟩ := hk
        simp only [VR] at hvr
        obtain ⟨i', d', hws, hd', hf', htp, -, -, -, hkl⟩ := hvr
        rw [hE.1] at hd' hf'
        exact ⟨i', d', hws, hd', hf', hkl, htp⟩
      | _ => simp [codeOf] at hc

/-- **The crux of the general rule.** At an admitted `callc y`, the code word names a monomorphic declaration
whose declared fuel is at most the charge: the checker's type of `y` is a restricted code type (`KT` and the
table rule), its erasure is the run-time type's (`SkC`), and the run-time code kind bounds the callee (`VR`). -/
theorem callc_crux {p : Prog} {E : TEnv} {Tot : Res} {th : TTh} {tbl : Tbl} {x y : String} {a : At} {e : Expr}
    (hre : ThInvRE p E th Tot) (hS : St p tbl th.σs th.term th.env)
    (ht : th.term = .let_ x (.callc (.var y) a) e) (hok : codeCallOK tbl (.var y) = true) :
    ∃ ra rb k w i d0, lookupE th.env y = some (.code ra rb k, [w]) ∧ w.val = .loc ⟨i, 0⟩ 0 ∧ p[i]? = some d0 ∧
      p.find? (·.name == d0.name) = some d0 ∧ d0.tparams = [] ∧
      ∃ f0 s0 ro0 l, d0.kind = .restricted f0 s0 ro0 l ∧ f0 ≤ codeCallFuel tbl (.var y) := by
  rw [ht] at hS
  obtain ⟨cx, cx', hT, hSk, hK, -, -⟩ := st_letOp hS
  cases hT with
  | @callc c₁ _ _ _ _ tf σ τ t htf hc hu _ _ hb =>
    have hm := peek_mem htf
    obtain ⟨U, hU, hcode⟩ := hK y tf true hm
    obtain ⟨σ0, τ0, F, S, ro, rfl, hF⟩ := codeCallOK_entry hok hU
    obtain ⟨rt, ws, hl, hcs⟩ := hSk.vars y tf true hm
    cases tf with
    | code σ1 τ1 k1 =>
      simp only [codeK, Option.some.injEq] at hcode
      subst hcode
      obtain ⟨ra, rb, rfl, -, -⟩ := cs_eq_code (show cs rt = .code _ _ _ from hcs)
      obtain ⟨i, d0, hws, hd, hf, hkl, htp⟩ := callc_kind6 hre ht hl
      obtain ⟨f0, s0, ro0, l, hk0, hf0, -, -⟩ := hkl
      rcases ws with _ | ⟨w, _ | ⟨w2, ws⟩⟩ <;> simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true,
        reduceCtorEq, and_false] at hws
      exact ⟨ra, rb, _, w, i, d0, hl, hws, hd, hf, htp, f0, s0, ro0, l, hk0, Nat.le_trans hf0 hF⟩
    | _ => simp [codeOf] at hc

/-- The value a `callc` returns into: the run-time code type's result, erasure-equal to the checker's. -/
theorem opRes_callc {p : Prog} {σs : List Ty} {env : Env} {x y : String} {a : At} {ra rb : Ty} {k : CodeKind}
    {w : Word} (hl : lookupE env y = some (.code ra rb k, [w])) (t0 : Ty) :
    ∀ cx cx', OpT p cx x (.callc (.var y) a) cx' → SkC cx σs env → KindsOK cx.ke σs →
      OpRes cx cx' σs x (retOf (.code ra rb k) t0) := by
  intro cx cx' hT hSk _
  cases hT with
  | @callc c₁ _ _ _ _ tf σ τ t htf hc hu _ _ hb =>
    obtain ⟨rt, ws, hl', hcs⟩ := hSk.vars _ _ true (peek_mem htf)
    rw [hl] at hl'; cases hl'
    cases tf with
    | code σ1 τ1 k1 =>
      simp only [codeOf, Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, rfl⟩ := hc
      simp only [cs, close, substTs, Ty.code.injEq] at hcs
      refine opRes_bind (sim_trans (sim_use hu) (sim_iteH _ _ _)) hb ?_
      simp only [retOf, close]; exact hcs.2.1
    | _ => simp [codeOf] at hc

/-- The value a `call` returns into: the callee's return type at the closed type arguments. -/
theorem opRes_call {p : Prog} (hP : ProgT p) {σs : List Ty} {env : Env} {x f : String} {is : List String} {a : At}
    {ts : List Ty} {d : Decl} (hd : p.find? (·.name == f) = some d) :
    ∀ cx cx', OpT p cx x (.call f is a ts) cx' → SkC cx σs env → KindsOK cx.ke σs →
      OpRes cx cx' σs x (close (ts.map (close σs)).reverse d.retTy) := by
  intro cx cx' hT _ _
  cases hT with
  | call hf hi hu _ _ hb =>
    rw [find_ok hf] at hd; cases hd
    obtain ⟨us, hlen, -, rfl⟩ := instantiate_ok hi
    obtain ⟨-, hwr, -, -, -⟩ := hP _ (List.mem_of_find?_eq_some (find_ok hf))
    refine opRes_bind (sim_trans (sim_use hu) (sim_iteH _ _ _)) hb ?_
    exact (cs_call σs ts us _ (by rw [hlen]; exact TvB_skel _ _ _ hwr)).symm

/-! ### Descents inside a segment -/

theorem dsub_core {self : String} {kd : String → Option DeclKind} {cf : String → Nat} {tbl : Tbl}
    {t e' : Expr} {ns : List String} (h : DSub t e' ns) (hc : restrictedCoreOK self kd tbl t = true) :
    restrictedCoreOK self kd tbl e' = true ∧ (noTailTo self t = true → noTailTo self e' = true) ∧
      fuelOf cf self tbl e' < fuelOf cf self tbl t := by
  cases h <;> simp_all [restrictedCoreOK, noTailTo, fuelOf] <;> omega

theorem fuelOf_let {cf : String → Nat} {self x : String} {tbl : Tbl} {op : Op} {e : Expr}
    (hc : ∀ f is a ts, op ≠ .call f is a ts) (hcc : ∀ f a, op ≠ .callc f a) :
    fuelOf cf self tbl (.let_ x op e) = 1 + fuelOf cf self tbl e := by
  cases op <;> first | exact absurd rfl (hc _ _ _ _) | exact absurd rfl (hcc _ _) | simp only [fuelOf, Nat.add_zero]

theorem core_let {self : String} {kd : String → Option DeclKind} {tbl : Tbl} {x : String} {op : Op}
    {e : Expr} (h : restrictedCoreOK self kd tbl (.let_ x op e) = true) : restrictedCoreOK self kd tbl e = true ∧ opAllocates op = false := by
  simp only [restrictedCoreOK, Bool.and_eq_true, Bool.not_eq_true'] at h; exact ⟨h.2, h.1.1⟩

theorem st_child {p : Prog} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {tbl : Tbl}
    (hnl : ∀ x op e, th.term ≠ .let_ x op e) (hnr : ∀ a, th.term ≠ .ret a) (hnt : ∀ f is a ts, th.term ≠ .tail f is a ts)
    (hS : St p tbl th.σs th.term th.env) : ∀ r ∈ tstep g mem pairs th, St p tbl r.2.2.σs r.2.2.term r.2.2.env := by
  generalize ht : th.term = t at hnl hnr hnt
  cases t with
  | let_ x op e => exact absurd rfl (hnl x op e)
  | ret a => exact absurd rfl (hnr a)
  | tail f is a ts => exact absurd rfl (hnt f is a ts)
  | split => exact st_split ht hS
  | unpack => exact st_unpack ht hS
  | unpackT => exact st_unpackT ht hS
  | region => exact st_region ht hS
  | openPub => exact st_openPub ht hS
  | case => exact st_case ht hS
  | ifnull => exact st_ifnull ht hS
  | parity => exact st_parity ht hS
  | ifeq => exact st_ifeq ht hS
  | iflt => exact st_iflt ht hS
  | cas => exact st_cas ht hS
  | casp => exact st_casp ht hS

theorem seg_let_step {p : Prog} (hT : ProgT p) {E : TEnv} {Tot : Res} {g : G} {mem : WeakMem.Memory}
    {pairs : List WeakMem.Ts} {th : TTh} {d : Decl} {c : Nat} {x : String} {op : Op} {e : Expr} (hg : g.p = p)
    (hre : ThInvRE p E th Tot) (hterm : th.term = .let_ x op e) (hc : ∀ f is a ts, op ≠ .call f is a ts)
    (hcc : ∀ f a, op ≠ .callc f a) (hS : Seg p d c th.σs th.term th.env) : ∀ r ∈ tstep g mem pairs th,
      Seg p d c r.2.2.σs r.2.2.term r.2.2.env ∧ segMu p d c r.2.2.term < segMu p d c th.term := by
  intro r hr
  obtain ⟨hd, hcore, hnd, hfr, hSt, ⟨bs, lits, prs, hD⟩, hl⟩ := hS
  obtain ⟨hte, t, ws, henv⟩ := tstep_let_env hterm hc hcc r hr
  obtain ⟨lits', prs', hD'⟩ := tstep_argD_let hre hterm hc hcc hD r hr
  rw [hterm] at hcore
  obtain ⟨hcore', hna⟩ := core_let hcore
  have hSt' := st_let hT hg hterm hc hcc hna hSt r hr
  rw [hterm] at hnd hfr hl
  obtain ⟨g1, g2, -⟩ := fresh_ext (new := [(x, t, ws)]) (e' := e) (List.Sublist.refl _) hnd hfr
  have hl' := loopPart_map (env' := r.2.2.env) (e' := r.2.2.term) (fun h => by rw [hte]; simpa [noTailTo] using h)
    (fun h => loopQB_let_step hre hterm hc hcc (hterm ▸ h) r hr) hl
  refine ⟨⟨hd, hte ▸ hcore', hte ▸ g1, by rw [hte, henv]; exact g2, hSt', ⟨bs, lits', prs', hD'⟩, hl'⟩, ?_⟩
  simp only [segMu, hte, hterm, fuelOf_let hc hcc]
  omega

theorem seg_child {p : Prog} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {d : Decl} {c : Nat}
    (hnl : ∀ x op e, th.term ≠ .let_ x op e) (hnr : ∀ a, th.term ≠ .ret a)
    (hnt : ∀ f is a ts, th.term ≠ .tail f is a ts) (hS : Seg p d c th.σs th.term th.env) : ∀ r ∈ tstep g mem pairs th,
      Seg p d c r.2.2.σs r.2.2.term r.2.2.env ∧ segMu p d c r.2.2.term < segMu p d c th.term := by
  intro r hr
  obtain ⟨hd, hcore, hnd, hfr, hSt, ⟨bs, lits, prs, hD⟩, hl⟩ := hS
  obtain ⟨new, henv, hds⟩ := tstep_sub hnl hnr hnt r hr
  obtain ⟨new2, henv2, hch, hchA⟩ := tstep_child (p := p) hnl hnr hnt r hr
  obtain rfl : new2 = new := List.append_cancel_right (henv2.symm.trans henv)
  obtain ⟨c1, c2, c3⟩ := dsub_core (cf := declFuel p) hds hcore
  obtain ⟨g1, g2, -⟩ := fresh_ext (dsub_sl hds) hnd hfr
  refine ⟨⟨hd, c1, g1, by rw [henv]; exact g2, st_child hnl hnr hnt hSt r hr, ⟨bs, lits, prs, ?_⟩,
    loopPart_map c2 (fun h => loopQB_child hnl hnr hnt h r hr) hl⟩, ?_⟩
  · rw [henv]; exact argD_child hD hch hchA
  · simp only [segMu]; omega

/-- The frame a call pushes: its continuation is a segment for the returned value at `rty`. -/
theorem seg_frame {p : Prog} {d : Decl} {c : Nat} {σs : List Ty} {x : String} {op : Op} {e : Expr} {env : Env}
    {rty : Ty} (hop : (∃ f is a ts, op = .call f is a ts) ∨ ∃ f a, op = .callc f a)
    (hres : ∀ cx cx', OpT p cx x op cx' → SkC cx σs env → KindsOK cx.ke σs → OpRes cx cx' σs x rty)
    (hS : Seg p d c σs (.let_ x op e) env) : ∀ ws, Seg p d c σs e ((x, rty, ws) :: env) := by
  intro ws
  obtain ⟨hd, hcore, hnd, hfr, hSt, ⟨bs, lits, prs, hD⟩, hl⟩ := hS
  obtain ⟨g1, g2, -⟩ := fresh_ext (new := [(x, rty, ws)]) (e' := e) (List.Sublist.refl _) hnd hfr
  have hsb : ∀ {vs dec nam tup guard}, selfBoundW d vs dec nam tup guard (.let_ x op e) =
      selfBoundW d vs dec nam tup guard e := by
    intros; rcases hop with ⟨_, _, _, _, rfl⟩ | ⟨_, _, rfl⟩ <;> simp only [selfBoundW]
  exact ⟨hd, (core_let hcore).1, g1, g2, st_bindRes hSt hres, ⟨bs, lits, prs, argD_frame hop hD rty ws⟩,
    loopPart_map (fun h => by simpa [noTailTo] using h) (fun h => loopQB_let hsb h rty ws) hl⟩

theorem inv_same {p : Prog} {th th' : TTh} {d : Decl} {c : Nat} {ds : List Fr}
    (hst : th'.stack = th.stack) (hfr : FramesOK p ds th.stack)
    (h : Seg p d c th'.σs th'.term th'.env ∧ segMu p d c th'.term < segMu p d c th.term) :
    ∃ d' c' ds', Inv p th' d' c' ds' ∧ mu p th' d' c' ds' < mu p th d c ds ∧
      ds'.length + th.stack.length = ds.length + th'.stack.length :=
  ⟨d, c, ds, ⟨h.1, hst ▸ hfr⟩, by simp only [mu, hst]; omega, by rw [hst]⟩

theorem self_tail_dec {p : Prog} (hT : ProgT p) {g : G} {th th' : TTh} {E Tot} {d : Decl} {c : Nat}
    {is : List String} {a : At} {ts : List Ty} (hg : g.p = p) (hre : ThInvRE p E th Tot)
    (hd : p.find? (·.name == d.name) = some d) (hfr : d.body.binders.Nodup ∧ d.arg ∉ d.body.binders)
    (ht : th.term = .tail d.name is a ts) (hq : LoopQB d c th.term th.env) (hen : enter g th d.name ts a = some th')
    (cf : String → Nat) (tbl : Tbl) :
    LoopQB d (c - 1) th'.term th'.env ∧ th'.term = d.body ∧
      fuelOf cf d.name tbl th'.term + (c - 1) * fuelOf cf d.name tbl d.body <
        fuelOf cf d.name tbl th.term + c * fuelOf cf d.name tbl d.body := by
  obtain ⟨h1, h2⟩ := loopQB_self hT hg hre hd hfr ht hq hen
  obtain ⟨d0, t, ws, hd0, -, -, hterm, -⟩ := enter_body hen
  rw [hg, hd] at hd0; cases hd0
  refine ⟨h2, hterm, ?_⟩
  rw [hterm, ht]
  simp only [fuelOf, beq_self_eq_true, ite_true]
  obtain ⟨j, rfl⟩ : ∃ j, c = j + 1 := ⟨c - 1, by omega⟩
  rw [Nat.add_sub_cancel, Nat.succ_mul]
  omega

/-! ### The step -/

/-- **The step-level fuel decrease (general rule).** Every `tstep` successor of a thread inside a restricted
invocation either ends the invocation (a `ret` at the entry level) or stays inside it with a smaller measure. -/
theorem step_dec {p : Prog} (hT : ProgT p) (hR : RestrictedCoreProg p) {g : G} {mem : WeakMem.Memory}
    {pairs : List WeakMem.Ts} {th : TTh} {E : TEnv} {Tot : Res} {d : Decl} {c : Nat} {ds : List Fr}
    (hg : g.p = p) (hre : ThInvRE p E th Tot) (hI : Inv p th d c ds) : ∀ r ∈ tstep g mem pairs th,
      (ds = [] ∧ (∃ a, th.term = .ret a) ∧ r.2.2.stack.length + 1 = th.stack.length) ∨
      ∃ d' c' ds', Inv p r.2.2 d' c' ds' ∧ mu p r.2.2 d' c' ds' < mu p th d c ds ∧
        ds'.length + th.stack.length = ds.length + r.2.2.stack.length := by
  intro r hr
  obtain ⟨hS, hfr⟩ := hI
  have hsh := restrictedCoreProg_shape hR
  generalize ht : th.term = t at hS
  cases t with
  | let_ x op e =>
    cases op
    case call f is a ts =>
      have hSt := hS.2.2.2.2.1
      simp only [tstep, ht, ol, Option.mem_toList, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
      obtain ⟨th', ⟨fr, hfrm, hen⟩, rfl⟩ := hr
      simp only [callFrame, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hfrm
      obtain ⟨d0', hd0', rfl⟩ := hfrm
      have hσ := enter_σs hen
      obtain ⟨d0, t0, ws, hd0, hn0, hev, hterm, henv⟩ := enter_body hen
      rw [hg] at hd0 hd0'
      subst hn0
      have e0 : d0 = d0' := Option.some.inj (hd0.symm.trans hd0'); subst e0
      have hcore := hS.2.1
      simp only [restrictedCoreOK, Bool.and_eq_true] at hcore
      obtain ⟨d1, fu, st, ro, l, hd1, hk⟩ := kindOfP_restricted hcore.1.2
      rw [hd0] at hd1; cases hd1
      obtain ⟨bs, lits, prs, hD⟩ := hS.2.2.2.2.2.1
      have hQ := entryOK_arg hT hsh hg hre (n := 0) (fn := d.name) ⟨d.name, bs, lits, prs, ht ▸ hD, fun h => absurd h (by omega)⟩
        (Or.inl ⟨x, is, e, ht⟩) hen
      obtain ⟨cx, cx', hTo, -, -, hk1, hlen1⟩ := st_letOp hSt
      have hKE : EntryK d0 th'.σs := by
        cases hTo with
        | call hf hi _ _ _ _ =>
          rw [find_ok hf] at hd0; cases hd0
          rw [hσ]; exact entryK_call hk1 hlen1 hi
      obtain ⟨c0, hS0, hle⟩ := seg_entry hR hd0 hk hKE (ws := ws) fun B hB => by
        subst hB; have := hQ d0 hd0 fu st ro B hk; rwa [hterm, henv] at this
      refine Or.inr ⟨d0, c0, (d, c) :: ds, ⟨by rw [hterm, henv]; exact hS0, ?_⟩, ?_, ?_⟩
      · rw [enter_stack hen]
        exact ⟨seg_frame (Or.inl ⟨_, _, _, _, rfl⟩) (opRes_call hT hd0) hS, hfr⟩
      · simp only [mu, enter_stack hen, hterm, framesMu, ht, segMu, fuelOf] at hle ⊢
        omega
      · simp only [enter_stack hen, List.length_cons]; omega
    case callc fa a =>
      have hSt := hS.2.2.2.2.1
      have hcore := hS.2.1
      simp only [restrictedCoreOK, Bool.and_eq_true] at hcore
      obtain ⟨⟨-, hok⟩, -⟩ := hcore
      obtain ⟨y, rfl⟩ : ∃ y, fa = .var y := by cases fa <;> simp_all [codeCallOK]
      obtain ⟨ra, rb, k, w1, i1, d1, hl1, hw1, hp1, hf1, htp, f0, s0, ro0, l0, hk0, hf0⟩ :=
        callc_crux hre (ht ▸ hSt) ht hok
      simp only [tstep, ht, evalAt, hl1, hw1, hg, hp1] at hr
      simp only [ol, Option.mem_toList, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hr
      obtain ⟨th', ⟨fr, hfrm, hen⟩, rfl⟩ := hr
      simp only [callFrame, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def, Option.some.injEq] at hfrm
      obtain ⟨_, -, rfl⟩ := hfrm
      have hσ := enter_σs hen
      obtain ⟨d2, t0, ws, hd2, hn2, hev, hterm, henv⟩ := enter_body hen
      rw [hg, hf1] at hd2; cases hd2
      have hnl : l0 = none := by
        cases l0 with
        | none => rfl
        | some B => exact absurd hk0 (callc_nl hT hsh hre ht (by simp only [evalAt]; exact hl1) hw1 hp1 f0 s0 ro0 B)
      subst hnl
      have hKE : EntryK d1 th'.σs := by rw [hσ]; simpa using entryK_nil htp
      obtain ⟨c0, hS0, hle⟩ := seg_entry hR hf1 hk0 hKE (ws := ws) fun B hB => by cases hB
      refine Or.inr ⟨d1, c0, (d, c) :: ds, ⟨by rw [hterm, henv]; exact hS0, ?_⟩, ?_, ?_⟩
      · rw [enter_stack hen]
        exact ⟨seg_frame (Or.inr ⟨_, _, rfl⟩) (opRes_callc hl1 (close (([] : List Ty).map (close th.σs)).reverse d1.retTy)) hS, hfr⟩
      · have hdf : declFuel p d1.name = f0 := by simp [declFuel, hf1, hk0]
        simp only [mu, enter_stack hen, hterm, framesMu, ht, segMu, fuelOf] at hle ⊢
        omega
      · simp only [enter_stack hen, List.length_cons]; omega
    all_goals
      exact Or.inr (inv_same (tstep_stack (fun _ _ _ _ _ _ he => by cases ht.symm.trans he)
        (fun _ _ _ _ he => by cases ht.symm.trans he) (fun _ he => by cases ht.symm.trans he) r hr) hfr
        (seg_let_step hT hg hre ht (fun _ _ _ _ he => by cases he) (fun _ _ he => by cases he) (ht ▸ hS) r hr))
  | ret a =>
    simp only [tstep, ht] at hr
    cases hst : th.stack with
    | nil => simp [hst] at hr
    | cons fr rest =>
      cases hv : evalAt th.env a with
      | none => simp [hst, hv] at hr
      | some v =>
        simp only [hst, hv, List.mem_singleton] at hr; subst hr
        cases ds with
        | nil => exact Or.inl ⟨rfl, ⟨a, rfl⟩, rfl⟩
        | cons dc ds1 =>
          obtain ⟨d1, c1⟩ := dc
          rw [hst] at hfr
          obtain ⟨h1, hfr1⟩ := hfr
          refine Or.inr ⟨d1, c1, ds1, ⟨h1 _, hfr1⟩, ?_, by simp only [List.length_cons]; omega⟩
          simp only [mu, hst, framesMu, ht, segMu, fuelOf]
          omega
  | tail f is a ts =>
    simp only [tstep, ht, ol, Option.mem_toList, Option.map_eq_some_iff] at hr
    obtain ⟨th', hen, rfl⟩ := hr
    have hσ := enter_σs hen
    obtain ⟨d0, t0, ws, hd0, hn0, hev, hterm, henv⟩ := enter_body hen
    rw [hg] at hd0
    subst hn0
    obtain ⟨hdd, hcore, -, -, hSt, ⟨bs, lits, prs, hD⟩, hl⟩ := hS
    have hst := enter_stack hen
    obtain ⟨cx, d', at_, rt, hf', hi, hk1, hlen1⟩ := st_tailInst hSt
    have e0 : d' = d0 := Option.some.inj ((find_ok hf').symm.trans hd0); subst e0
    have hKE : EntryK d' th'.σs := by rw [hσ]; exact entryK_call hk1 hlen1 hi
    cases hself : (d'.name == d.name) with
    | true =>
      obtain rfl : d' = d := by
        have h2 := find_ok hf'; rw [beq_iff_eq.1 hself, hdd] at h2; exact (Option.some.inj h2).symm
      unfold LoopPart at hl
      split at hl
      · simp [noTailTo] at hl
      · rename_i fu st ro B hk
        obtain ⟨hcB, hq⟩ := hl
        obtain ⟨hnd, hna⟩ := noShadow_fresh (declOK hR hdd hk).1
        obtain ⟨hq', hterm', hlt⟩ := self_tail_dec hT hg hre hdd ⟨hnd, hna⟩ ht (by rw [ht]; exact hq) hen (declFuel p) (declTbl p d')
        have hS0 := seg_body hR hdd hk (c := c - 1) (σs := th'.σs) (ws := ws) hKE (by
          simp only [LoopPart, hk]; rw [← hterm, ← henv]; exact ⟨by omega, hq'⟩)
        refine Or.inr ⟨d', c - 1, ds, ⟨by rw [hterm, henv]; exact hS0, hst ▸ hfr⟩, ?_, by rw [hst]⟩
        simp only [mu, hst, segMu, ht, bodyFuel] at hlt ⊢
        omega
      · exact hl.elim
    | false =>
      simp only [restrictedCoreOK, hself, Bool.false_eq_true, ite_false] at hcore
      obtain ⟨d1, fu, st, ro, l, hd1, hk⟩ := kindOfP_restricted hcore
      rw [hd0] at hd1; cases hd1
      have hQ := entryOK_arg hT hsh hg hre (n := 1) (fn := d.name) (s := th.stack)
        ⟨d.name, bs, lits, prs, ht ▸ hD, fun _ => rfl⟩ (Or.inr ⟨by simpa using hself, Nat.le_refl 1, is, ht⟩) hen
      obtain ⟨c0, hS0, hle⟩ := seg_entry hR hd0 hk hKE (ws := ws) fun B hB => by
        subst hB; have := hQ d' hd0 fu st ro B hk; rwa [hterm, henv] at this
      refine Or.inr ⟨d', c0, ds, ⟨by rw [hterm, henv]; exact hS0, hst ▸ hfr⟩, ?_, by rw [hst]⟩
      simp only [mu, hst, hterm, ht, segMu, fuelOf, hself, Bool.false_eq_true, ite_false] at hle ⊢
      omega
  | _ =>
    exact Or.inr (inv_same (tstep_stack (fun _ _ _ _ _ _ h => by cases ht.symm.trans h)
      (fun _ _ _ _ h => by cases ht.symm.trans h) (fun _ h => by cases ht.symm.trans h) r hr) hfr
      (seg_child (fun _ _ _ h => by cases ht.symm.trans h) (fun _ h => by cases ht.symm.trans h)
        (fun _ _ _ _ h => by cases ht.symm.trans h) (ht ▸ hS) r hr))

/-! ### Extern steps -/

theorem sig2_closed (n : ExtName) (σs : List Ty) (hok : n.ok = true) : close σs n.sig.2 = n.sig.2 := by
  cases n <;> first
    | rfl
    | (simp only [ExtName.ok] at hok
       simp only [ExtName.sig, close, substTs, substTs_lendCellOK σs 0 0 _ hok])

/-- Past an extern `let`, the segment continues one fuel lower, `x` bound at the extern's result type. -/
theorem seg_plain {p : Prog} {d : Decl} {c : Nat} {σs : List Ty} {x : String} {n : ExtName} {a : At} {e : Expr}
    {env : Env} (hS : Seg p d c σs (.let_ x (.ext n a) e) env) (ws : List Word) :
    Seg p d c σs e ((x, n.sig.2, ws) :: env) ∧ segMu p d c e < segMu p d c (.let_ x (.ext n a) e) := by
  obtain ⟨hl, hn, hpr, hc, hsb⟩ := S4Run.plainOp_ext n a
  obtain ⟨hd, hcore, hnd, hfr, hSt, ⟨bs, lits, prs, hb, hN, hL, hPr⟩, hlp⟩ := hS
  obtain ⟨g1, g2, -⟩ := fresh_ext (new := [(x, n.sig.2, ws)]) (e' := e) (List.Sublist.refl _) hnd hfr
  have hres : ∀ cx cx', OpT p cx x (.ext n a) cx' → SkC cx σs env → KindsOK cx.ke σs →
      OpRes cx cx' σs x n.sig.2 := by
    intro cx cx' hT _ _
    cases hT with
    | ext hu hok _ hb => exact opRes_bind (sim_use hu) hb (by rw [sig2_closed _ _ hok])
    | extPeek _ _ hok _ hb => exact opRes_bind (sim_refl _) hb (by rw [sig2_closed _ _ hok])
  refine ⟨⟨hd, (core_let hcore).1, g1, g2, st_bindRes hSt hres,
    ⟨bs, lits, prs, by rw [← argBad_let_gen hl hpr hc]; exact hb, envN_cons hN, liveL_let hL, livePN_cons (envN_cons hN) hPr⟩,
    loopPart_map (fun h => by simpa [noTailTo] using h) (fun h => loopQB_let (fun {vs dec nam tup guard} =>
      hsb x e d vs dec nam tup guard) h n.sig.2 ws) hlp⟩, ?_⟩
  have := fuelOf_let (cf := declFuel p) (self := d.name) (tbl := declTbl p d) (x := x) (e := e) hc (fun _ _ h => by cases h)
  simp only [segMu, this]
  omega

/-- **An own extern step** keeps `Inv` and lowers the measure. -/
theorem ext_dec {p : Prog} {th th' : TTh} {d : Decl} {c : Nat} {ds : List Fr} {x : String} {n : ExtName}
    {a : At} {e : Expr} {ws : List Word} (hI : Inv p th d c ds) (ht : th.term = .let_ x (.ext n a) e)
    (h1 : th'.term = e) (h2 : th'.env = (x, n.sig.2, ws) :: th.env) (h3 : th'.stack = th.stack) (h4 : th'.σs = th.σs) :
    Inv p th' d c ds ∧ mu p th' d c ds < mu p th d c ds := by
  obtain ⟨hS, hfr⟩ := hI
  rw [ht] at hS
  obtain ⟨hS', hlt⟩ := seg_plain hS ws
  refine ⟨⟨by rw [h1, h2, h4]; exact hS', h3 ▸ hfr⟩, ?_⟩
  simp only [mu, h1, h3, ht]
  omega

end S4Fuel

#print axioms S4Fuel.step_dec
#print axioms S4Fuel.ext_dec
#print axioms S4Fuel.seg_entry
