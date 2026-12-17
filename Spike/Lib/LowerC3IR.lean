/-
**`lowerIR` on an `Accepted3a` program**: `lowerIR_accepted2`'s twin, the IR the runtime
functions then `funcs2`, each compiled block from its closed form
`lowerC2`, tail calls included (`fnCode3_ofPlaceOKR`'s `hIR`).
-/
import Spike.Lib.Src.Walk3Of
import Spike.Lib.LowerSplitC3
import Spike.Lib.LowerProgC2Core

namespace Spike.Lib.LowerShape

open CoreLang CoreTerm
open Scc.IR
open Scc.Lower
open Scc.Lower.Inv
open Spike.Lib.LowerNode (lowerEnvs2 flatL IsReg)

theorem extCallsOk3_of_body3 (cx2 : Cx3) (isExt : String → Bool)
    (hU : ∀ g, callee2 cx2.toCx2 g = true → isExt g = false) :
    ∀ (e : Expr) (cs bufs : List (String × Nat)) (scope : List String), body3 cx2 cs bufs scope e = true →
      extCallsOk3 isExt cx2.ext e = true := by
  intro e
  induction e with
  | let_ x op e ih =>
    intro cs bufs scope hb
    cases op with
    | call g is a ts =>
      by_cases h : (cx2.ext && g == "print") = true
      · simp only [body3, h, ite_true, Bool.and_eq_true] at hb
        simp only [extCallsOk3, h, Bool.or_true, Bool.true_and]
        exact ih _ _ _ hb.2
      · rw [Bool.not_eq_true] at h
        simp only [body3, h, Bool.false_eq_true, ite_false, Bool.and_eq_true] at hb
        simp only [extCallsOk3, h, hU g hb.1.1.1.1, Bool.not_false, Bool.true_or, Bool.true_and]
        exact ih _ _ _ hb.2
    | newBuf c τ =>
      simp only [body3, Bool.and_eq_true] at hb
      obtain ⟨-, hm⟩ := hb
      split at hm
      · simp only [Bool.and_eq_true] at hm
        exact ih _ _ _ hm.2
      · cases hm
    | xchgAt b i v =>
      cases b <;> cases i <;> simp only [body3, Bool.and_eq_true, Bool.false_eq_true] at hb
      exact ih _ _ _ hb.2
    | _ =>
      first
      | (simp [body3] at hb; done)
      | (simp only [body3, Bool.and_eq_true] at hb; exact ih _ _ _ hb.2)
  | split a x y e ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    exact ih _ _ _ hb.2
  | unpack a i x e ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    exact ih _ _ _ hb.2
  | ifeq a b yes no ihy ihn =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    simp only [extCallsOk3, Bool.and_eq_true]
    exact ⟨ihy _ _ _ hb.1.2, ihn _ _ _ hb.2⟩
  | _ => intro cs bufs scope hb; first | rfl | simp [body3] at hb

theorem retLen_ofAccepted3a {p : Prog} (hp : Accepted3a p = true) {cx : Scc.Lower.Ctx} (hprog : cx.prog = p)
    (hext : ∀ d ∈ p, (cx.externs.find? (·.1 == d.name)).isSome = true → d.retTy = .unit)
    {d : Decl} (hd : d ∈ p) (hne : isPrintExt d = false) (hnl : ¬(hasPrint p = true ∧ d.name = "printL"))
    {nr : Nat} (hnr : Scc.Obj.valWords d.retTy = some nr)
    {ps : List Operand} (hps : ∀ o ∈ ps, IsReg o) (hpl : Scc.Obj.valWords d.argTy = some ps.length) (n : Nat) :
    ∀ q ∈ lowerEnvs2 cx [(d.arg, d.argTy, ps)] n d.body, ∀ a, q.1 = .ret a → ∀ t ws,
      atomV q.2.1 a = some (t, ws) → ws.length ≤ nr := by
  intro q hq a he t ws hv
  obtain ⟨hcx, hlay, href, hcalls, cx2, hb, harg⟩ := Spike.Lib.LowerNode.W3.decl2_setup hp hprog hext hd hne hnl
  obtain ⟨lits, _, _, scope, hm, hR, hb', _, _, _, hLi⟩ :=
    Spike.Lib.LowerNode.W3.walk_relB_decl hlay href hcx hd hb harg hps hpl n q hq
  have hs := (Spike.Lib.LowerNode.callsOk2_parts hcalls hd hm).2 a he
  rw [he] at hb'
  simp only [body3] at hb'
  obtain ⟨t', ws', hv', hi⟩ := Spike.Lib.LowerNode.atomV_inv hR hLi hb'
  rw [hv] at hv'
  cases hv'
  have hl := hi.2.length
  have hw := Spike.Lib.LowerNode.valWords_compat
    (Spike.Lib.LowerNode.compat_shapeOf d.retTy 0 0 (hcx.ret d hd) (Spike.Lib.LowerNode.slots_of_valWords hnr))
  rw [hnr, ← hs, flatL_erase_length] at hw
  have := Option.some.inj hw
  simp only at this
  omega

/-- **A compiled block of an `Accepted3a` program is neither the extern
nor its loop.** -/
theorem ne_nl3 {p : Prog} (hp : Accepted3a p = true) {d : Decl} (hd : d ∈ p)
    (hc : ((Scc.Frontend.externs p).any (·.1 == d.name)) = false) :
    isPrintExt d = false ∧ ¬(hasPrint p = true ∧ d.name = "printL") := by
  have hds := (acc3_parts hp).2.2.1
  have hne := Spike.Lib.LowerNode.isPrintExt_false_of_compiled hd hc
  refine ⟨hne, ?_⟩
  rintro ⟨hpr, hnm⟩
  obtain ⟨E, hE⟩ := decl3_of_decls3 hds d hd
  unfold decl3 at hE
  simp only [hne, hpr, hnm, Bool.false_eq_true, ↓reduceIte, Bool.true_and, beq_self_eq_true] at hE
  have hx : Scc.Frontend.externOf d = some .print := by
    unfold Scc.Frontend.externOf
    simp [hnm, hE]
  have : ((Scc.Frontend.externs p).any (·.1 == d.name)) = true :=
    List.any_eq_true.2 ⟨(d.name, .print), List.mem_filterMap.2 ⟨d, hd, by rw [hx]; rfl⟩, by simp⟩
  rw [hc] at this; cases this

/-- `blocksOk3` at a compiled block. -/
theorem blocksOk3_decl {p : Prog} (hp : Accepted3a p = true) {d : Decl} (hd : d ∈ p)
    (hne : isPrintExt d = false) (hnl : ¬(hasPrint p = true ∧ d.name = "printL")) :
    (decide ((Scc.Obj.valWords d.argTy).getD 0 + openW3 (hasPrint p) ((Scc.Obj.valWords d.retTy).getD 0) d.body ≤
        maxBlockLen) && decide (armsW3 (hasPrint p) ((Scc.Obj.valWords d.retTy).getD 0) d.body ≤ maxBlockLen))
      = true := by
  have h := List.all_eq_true.1 (acc3_parts hp).1 d hd
  have hnl' : (hasPrint p && d.name == "printL") = false := by
    cases hpr : hasPrint p <;> simp_all
  rw [hne, hnl', Bool.false_or, Bool.false_or] at h
  exact h

/-- **A tail call on the walk of a compiled block of an `Accepted3a` program
passes one word** (`tailsOk3`: its operand has its callee's parameter
layout, an `Int`). -/
theorem tailLen_ofAccepted3a {p : Prog} (hp : Accepted3a p = true) {cx : Scc.Lower.Ctx} (hprog : cx.prog = p)
    (hext : ∀ d ∈ p, (cx.externs.find? (·.1 == d.name)).isSome = true → d.retTy = .unit)
    {d : Decl} (hd : d ∈ p) (hne : isPrintExt d = false) (hnl : ¬(hasPrint p = true ∧ d.name = "printL"))
    {ps : List Operand} (hps : ∀ o ∈ ps, IsReg o) (hpl : Scc.Obj.valWords d.argTy = some ps.length) (n : Nat) :
    ∀ q ∈ lowerEnvs2 cx [(d.arg, d.argTy, ps)] n d.body, ∀ f is a ts, q.1 = .tail f is a ts → ∀ t ws,
      atomV q.2.1 a = some (t, ws) → ws.length ≤ 1 := by
  intro q hq f is a ts he t ws hv
  obtain ⟨-, hn, hds, hsp, hlay, -, htl, href, -, -, -⟩ := acc3_parts hp
  have hcx : Spike.Lib.LowerNode.CxOK cx p := ⟨hprog, fun d' hd' => by
    obtain ⟨E, hE⟩ := decl3_of_decls3 hds d' hd'
    exact retTy_decl3 hE, hext⟩
  obtain ⟨E, hE, hEn, -⟩ := decl3_nodup hds hn List.nodup_nil (by simp) d hd
  obtain ⟨cx2, hb, harg, -, -, -, -, htails⟩ := body_cx3 hE hEn hne hnl (setup_simple3 hds hsp)
  obtain ⟨lits, _, _, scope, hm, hR, hb', _, _, _, hLi⟩ :=
    Spike.Lib.LowerNode.W3.walk_relB_decl hlay href hcx hd hb harg hps hpl n q hq
  have htq := tailQ_of_tailsOk3 htl hd hm
  rw [he] at hb' htq
  simp only [body3, Bool.and_eq_true] at hb'
  obtain ⟨t', ws', hv', hi⟩ := Spike.Lib.LowerNode.atomV_inv hR hLi hb'.2
  rw [hv] at hv'
  cases hv'
  rw [htails] at hb'
  obtain ⟨-, dg, hdg, hat, -⟩ := tail_plain3 hn hds (List.contains_iff_mem.mp hb'.1.1.1)
  have hsh : (litAt lits a).erase = .leaf none := by
    simp only [tailQ, beq_iff_eq] at htq
    rw [htq]; simp [argShape, hdg, hat, shapeOf]
  obtain ⟨w, rfl⟩ := one_word hsh hi.2
  simp

/-- **The split leaves a compiled block of an `Accepted3a` program as it
is** (`splitFuncMarks_accepted2` at `blocksOk3`). -/
theorem splitFuncMarks_accepted3a {p : Prog} (hp : Accepted3a p = true) {d : Decl} (hd : d ∈ p)
    (hc : ((Scc.Frontend.externs p).any (·.1 == d.name)) = false) {obj : Scc.ObjLayout}
    {fm : Func × Array (Node × Point)} (hl : lowerDeclMarks p (Scc.Frontend.externs p) d obj = .ok fm) :
    splitFuncMarks fm = fm := by
  obtain ⟨na, nr, sc, hq, r, hna, ha, hnr, hr, hm, hlc⟩ := accepted3a_lowerC2 hp hd hc hl
  have h2 := lowerDeclMarks_lowerC2 p (Scc.Frontend.externs p) obj hna ha hnr hr hm hlc
  rw [hl] at h2
  cases h2
  have hn := (acc3_parts hp).2.1
  have hds := (acc3_parts hp).2.2.1
  have hsp := (acc3_parts hp).2.2.2.1
  obtain ⟨hne, hnl⟩ := ne_nl3 hp hd hc
  obtain ⟨E, hE, hEn, hEm⟩ := decl3_nodup hds hn List.nodup_nil (by simp) d hd
  obtain ⟨cx2, hb, -, hex, hext, hearl, -, -⟩ := body_cx3 hE hEn hne hnl (setup_simple3 hds hsp)
  have hearl' : ∀ g ∈ cx2.earlier, g ∈ p.map (·.name) := fun g hg => by
    rcases hEm g (hearl g hg) with h | h
    · cases h
    · exact h
  have hx : extCallsOk3 (fun g => ((Scc.Frontend.externs p).find? (·.1 == g)).isSome) (hasPrint p) d.body = true := by
    rw [← hext]
    exact extCallsOk3_of_body3 cx2 _ (fun g hg => by simp [(callee_plain3 hn hds hex hearl' hg).1]) d.body [] [] _ hb
  have hps : ∀ o ∈ (paramsR d na).map Operand.reg, IsReg o := fun o ho => by
    simp only [List.mem_map] at ho; obtain ⟨r, -, rfl⟩ := ho; exact ⟨r, rfl⟩
  have hpl : Scc.Obj.valWords d.argTy = some ((paramsR d na).map Operand.reg).length := by
    simp [hna, paramsR]
  have hR : RetsLe nr r :=
    retsLe_of_walk { prog := p, externs := Scc.Frontend.externs p, fn := d.name, obj } rfl nr d.body _ 0 "entry" 0
      r hlc (retLen_ofAccepted3a hp rfl (Spike.Lib.LowerNode.externs_unit hn) hd hne hnl hnr hps hpl 0)
  have hT : TailsLe r :=
    tailsLe_of_walk { prog := p, externs := Scc.Frontend.externs p, fn := d.name, obj } rfl d.body _ 0 "entry" 0
      r hlc (tailLen_ofAccepted3a hp rfl (Spike.Lib.LowerNode.externs_unit hn) hd hne hnl hps hpl 0)
  exact splitFuncMarks_func3 { prog := p, externs := Scc.Frontend.externs p, fn := d.name, obj } (hasPrint p)
    _ sc hq hna hnr (blocksOk3_decl hp hd hne hnl) hx hlc hR hT

end Spike.Lib.LowerShape

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm
open Scc Scc.IR
open Scc.Lower
open Scc.Lower.Inv
open Spike.Lib.LowerShape

/-- An `Accepted2` body spawns nothing. -/
theorem spawnedE_of_body3 (cx : Cx3) : ∀ (e : Expr) (cs bufs : List (String × Nat)) (scope : List String),
    body3 cx cs bufs scope e = true → spawnedE e = [] := by
  intro e
  induction e with
  | let_ x op e ih =>
    intro cs bufs scope hb
    cases op
    all_goals first
      | (simp [body3] at hb; done)
      | skip
    all_goals simp only [spawnedE]
    all_goals first
      | (simp only [body3, Bool.and_eq_true] at hb; exact ih _ _ _ hb.2)
      | skip
    · rename_i n τ
      simp only [body3, Bool.and_eq_true] at hb
      revert hb; split
      · intro hb; simp only [Bool.and_eq_true] at hb; exact ih _ _ _ hb.2.2
      · simp
    · rename_i b i v
      revert hb
      cases b <;> cases i <;> simp only [body3, Bool.and_eq_true, Bool.false_eq_true, false_implies]
      all_goals (intro hb; exact ih _ _ _ hb.2)
  | ifeq a b y n ihy ihn =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    simp only [spawnedE, ihy _ _ _ hb.1.2, ihn _ _ _ hb.2, List.append_nil]
  | split a x y e ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    exact ih _ _ _ hb.2
  | unpack a i x e ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    exact ih _ _ _ hb.2
  | ret a => intro _ _ _ _; rfl
  | _ => intro cs bufs scope hb; first | rfl | simp [body3] at hb

/-- **An `Accepted2` program spawns nothing**: the extern and its loop
spawn nothing either. -/
theorem spawned_accepted3a {p : Prog} (hp : Accepted3a p = true) : p.flatMap (fun d => spawnedE d.body) = [] := by
  have hds := (acc3_parts hp).2.2.1
  simp only [List.flatMap_eq_nil_iff]
  intro d hd
  obtain ⟨E, hE⟩ := decl3_of_decls3 hds d hd
  unfold decl3 at hE
  split at hE
  · simp only [Bool.and_eq_true] at hE
    rw [Frontend.declIs_eq hE.1]; rfl
  split at hE
  · rw [Frontend.declIs_eq hE]; rfl
  split at hE
  · unfold main2 at hE
    simp only [Bool.and_eq_true] at hE
    exact spawnedE_of_body3 _ d.body _ _ _ (body3_of_body2 _ [] _ _ _ _ hE.2)
  split at hE
  · split at hE
    · unfold setup2 at hE
      simp only [Bool.and_eq_true] at hE
      exact spawnedE_of_body3 _ d.body _ _ _ (body3_of_body2 _ [] _ _ _ _ hE.2)
    · unfold plain3 at hE
      simp only [Bool.and_eq_true] at hE
      exact spawnedE_of_body3 _ d.body _ _ _ hE.2
  · unfold plain3 at hE
    simp only [Bool.and_eq_true] at hE
    exact spawnedE_of_body3 _ d.body _ _ _ hE.2

/-- **The checked program of an `Accepted2` program**: entry `main` taking
`Unit`, or the setup result and its thread word; the frontend's externs. -/
theorem checkedOf_accepted3a {p : Prog} (hp : Accepted3a p = true) : checkedOf p = .ok (checked2 p) := by
  have hds := (acc3_parts hp).2.2.1
  have hsp := (acc3_parts hp).2.2.2.1
  have hm : p.any (·.name == "main") = true := by
    simp only [Accepted3a, Bool.and_eq_true] at hp; exact hp.1.1.1.1.1.1.1.1.1.1.2
  obtain ⟨dm, hf⟩ := Option.isSome_iff_exists.mp
    (List.find?_isSome.mpr (List.any_eq_true.mp hm) : (p.find? (·.name == "main")).isSome)
  have hn : dm.name = "main" := by simpa using List.find?_some hf
  obtain ⟨E, hE⟩ := decl3_of_decls3 hds dm (List.mem_of_find?_eq_some hf)
  have hpe : isPrintExt dm = false := by simp [isPrintExt, hn]
  have hnl : (hasPrint p && "main" == "printL") = false := by simp
  simp only [decl3, hpe, hn, hnl, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hE
  unfold main2 at hE
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hE
  obtain ⟨⟨⟨⟨ht, hi⟩, hr⟩, ha⟩, -⟩ := hE
  cases hs : setupOf p with
  | none =>
    simp only [hs] at ha
    rw [beq_iff_eq] at ha
    simp [checkedOf, Scc.Frontend.entryOf, hf, ht, hi, ha, hr, checked2, entry2, hs,
      Except.mapError, bind, Except.bind, pure, Except.pure]
  | some st =>
    simp only [hs] at ha
    rw [beq_iff_eq] at ha
    have hrm : p.any (·.name == "rodata") = true := by simpa [setupPresent, hs] using hsp
    obtain ⟨dr, hfr⟩ := Option.isSome_iff_exists.mp
      (List.find?_isSome.mpr (List.any_eq_true.mp hrm) : (p.find? (·.name == "rodata")).isSome)
    have hrn : dr.name = "rodata" := by simpa using List.find?_some hfr
    obtain ⟨E', hE'⟩ := decl3_of_decls3 hds dr (List.mem_of_find?_eq_some hfr)
    have hpe' : isPrintExt dr = false := by simp [isPrintExt, hrn]
    have hnl' : (hasPrint p && "rodata" == "printL") = false := by simp
    simp only [decl3, hpe', hrn, hnl', hs, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hE'
    have hmr : ("rodata" == "main") = false := by decide
    simp only [hmr, Bool.false_eq_true, ↓reduceIte] at hE'
    unfold setup2 at hE'
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hE'
    obtain ⟨⟨⟨⟨⟨⟨hrt, hri⟩, hra⟩, hrr⟩, -⟩, -⟩, -⟩ := hE'
    simp [checkedOf, Scc.Frontend.entryOf, hf, ht, hi, ha, hr, checked2, entry2, hs, hfr, hrt, hri, hra, hrr,
      Except.mapError, bind, Except.bind, pure, Except.pure]

/-- **Each compiled block's lowering is `func2` of its closed form**
(`accepted2_lowerC2`, `lowerDeclMarks_lowerC2`). -/
theorem lowerDeclMarks_low3 {p : Prog} (hp : Accepted3a p = true) (obj : ObjLayout) :
    ∀ d ∈ compiled2 p, ∀ fm, lowerDeclMarks p (Frontend.externs p) d obj = .ok fm →
      ∃ w, LowC2 p obj d w ∧ fm = (func2 (Names.user d.name) (paramsR d w.na) w.sc w.hp w.r, marks2 d w.na w.r) := by
  intro d hd fm hl
  obtain ⟨hdp, hc⟩ := List.mem_filter.1 hd
  have hc' : ((Frontend.externs p).any (·.1 == d.name)) = false := by simpa using hc
  obtain ⟨na, nr, sc, hq, r, hna, ha, hnr, hr, hm, hlc⟩ := accepted3a_lowerC2 hp hdp hc' hl
  have := lowerDeclMarks_lowerC2 p (Frontend.externs p) obj hna ha hnr hr hm hlc
  rw [hl] at this
  cases this
  exact ⟨⟨na, sc, hq, r⟩, ⟨hna, hm, hlc⟩, rfl⟩

/-- **Each compiled block's split lowering is `func2` of its closed form**:
the split leaves it as it is (`splitFuncMarks_accepted2`,
`lowerDeclMarks_low2`). -/
theorem splitLowerDeclMarks_low3 {p : Prog} (hp : Accepted3a p = true) (obj : ObjLayout) :
    ∀ d ∈ compiled2 p, ∀ fm, splitFuncMarks <$> lowerDeclMarks p (Frontend.externs p) d obj = .ok fm →
      ∃ w, LowC2 p obj d w ∧ fm = (func2 (Names.user d.name) (paramsR d w.na) w.sc w.hp w.r, marks2 d w.na w.r) := by
  intro d hd fm hl
  cases hl' : lowerDeclMarks p (Frontend.externs p) d obj with
  | error e => simp [hl', Functor.map, Except.map] at hl
  | ok fm' =>
    simp only [hl', Functor.map, Except.map, Except.ok.injEq] at hl
    obtain ⟨hdp, hc⟩ := List.mem_filter.1 hd
    have hc' : ((Frontend.externs p).any (·.1 == d.name)) = false := by simpa using hc
    rw [← hl, splitFuncMarks_accepted3a hp hdp hc' hl']
    exact lowerDeclMarks_low3 hp obj d hd fm' hl'

theorem lowerWithMarks_accepted3a_ok (cfg : Config) {p : Prog} (hp : Accepted3a p = true)
    {x : IR.Program × List (Sym × Array (Node × Point))}
    (h : lowerWithMarks cfg (checked2 p) = .ok x) :
    ∃ ws rt, Pairwise2 (LowC2 p cfg.layout.obj) (compiled2 p) ws ∧
      rtFuncs cfg.arch cfg.layout (entry2 p) (setupWords2 p) (setupMask2 p) = .ok rt ∧
      x = (progOf cfg.layout rt (funcs2 p ws), marksAll2 p ws) := by
  unfold lowerWithMarks at h
  simp only [checked2, bind, Except.bind, pure, Except.pure] at h
  split at h
  · cases h
  rename_i hh
  split at h
  · cases h
  rename_i um hum
  have hum' : (compiled2 p).mapM (fun d => splitFuncMarks <$> lowerDeclMarks p (Frontend.externs p) d cfg.layout.obj) =
      .ok um := hum
  obtain ⟨ws, hws, rfl⟩ := mapM_ok_inv hum' (splitLowerDeclMarks_low3 hp cfg.layout.obj)
  rw [spawned_accepted3a hp] at h
  simp only [List.eraseDups_nil, List.mapM_nil, List.isEmpty_nil, Bool.not_true, Bool.and_false, pure,
    Except.pure] at h
  unfold rtFuncs
  by_cases hs : (setupOf p).isSome = true
  · have harg : (entry2 p).arg = .setupTid := by simp [entry2, hs]
    rw [harg] at h
    cases hr : p.find? (·.name == "rodata") with
    | none => simp [hr, throw, throwThe] at h
    | some dr =>
      cases hn : Obj.valWords dr.retTy with
      | none => simp [hr, hn, throw, throwThe] at h
      | some n =>
        simp only [hr, hn] at h
        split at h
        · cases h
        rename_i v hv
        cases h
        have hsw : setupWords2 p = n := by simp [setupWords2, hs, hr, hn]
        have hsm : setupMask2 p = (Obj.traceMask dr.retTy).getD [] := by simp [setupMask2, hs, hr]
        refine ⟨ws, v, hws, by rw [hsw, hsm]; exact hv, ?_⟩
        simp [progOf, funcs2, marksAll2, List.map_zipWith, func2]
  · have harg : (entry2 p).arg = .unit := by simp [entry2, hs]
    have hsw : setupWords2 p = 0 := by simp [setupWords2, hs]
    have hsm : setupMask2 p = [] := by simp [setupMask2, hs]
    rw [harg] at h
    simp only at h
    repeat' (split at h)
    all_goals try cases h
    rename_i _ v hv
    refine ⟨ws, v, hws, by rw [hsw, hsm]; exact hv, ?_⟩
    simp [progOf, funcs2, marksAll2, List.map_zipWith, func2]

theorem lowerIR_accepted3a (cfg : Config) {p : Prog} (hp : Accepted3a p = true)
    {l : Lowered} (hl : lowerIR cfg p = .ok l) :
    ∃ ws rt, Pairwise2 (LowC2 p cfg.layout.obj) (compiled2 p) ws ∧
      rtFuncs cfg.arch cfg.layout (entry2 p) (setupWords2 p) (setupMask2 p) = .ok rt ∧ l.checked = checked2 p ∧
      l.ir = progOf cfg.layout rt (funcs2 p ws) ∧ l.marks = marksAll2 p ws := by
  unfold lowerIR at hl
  rw [checkedOf_accepted3a hp] at hl
  simp only [bind, Except.bind] at hl
  cases hb : stackBudget cfg (checked2 p) with
  | error e => rw [hb] at hl; cases hl
  | ok b =>
    rw [hb] at hl
    cases hw : lowerWithMarks cfg (checked2 p) with
    | error e => simp only [hw] at hl; cases hl
    | ok x =>
      obtain ⟨ws, rt, hws, hrt, rfl⟩ := lowerWithMarks_accepted3a_ok cfg hp hw
      simp only [hw, pure, Except.pure, Except.ok.injEq] at hl
      subst hl
      exact ⟨ws, rt, hws, hrt, rfl, rfl, rfl⟩

end Spike.Lib.LowerNode
