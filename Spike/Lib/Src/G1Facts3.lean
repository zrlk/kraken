/-
**The program facts the G1 producers read, for `Accepted3a`** (the
`Accepted2` lemmas of `RunOk2`, `CalleePlain2` and `G1LaneBuf` at the
fragment with tail calls): every compiled block's body is a `body3` body
(`body3_of_compiled3`), so

- `noS_zbad_of_body3`, `progNoS_zbad_of_accepted3a`: no `ZBad` operation;
- `elem2_of_tailOf3`: a buffer allocation has a one-word element type;
- `callee_nilIdx3`, `callee_int3`, `callee_argInt3`, `callee_noNewBuf3`:
  a plain callee (not an extern) has no indices or type arguments, is
  `Int → Int` and allocates no buffer;
- `decl3_of_split`, `callOrder3T`: a plain callee is an earlier compiled
  block;
- `hasPrint_of_externOf3`, `extern_call_print3`, `noS_cont3`,
  `printExt_mem3`, `printDecl_of_accepted3a`, `printL_of_accepted3a`: the
  output extern's facts;
- `PFacts`, `PFacts.ofAcc2`, `PFacts.ofAcc3a`: the plain calls' facts as one
  record, for either fragment.
-/
import Spike.Lib.LowerC3Accepted
import Spike.Lib.LowerC3IR
import Spike.Lib.Src.ImmsMeTail3
import Spike.Lib.Src.RunOk2
import Spike.Lib.Src.CalleePlain2
import Spike.Lib.Src.CallOrder2
import Spike.Lib.Src.PrintCallSrc

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm A9NoSpawn Scc.Sem
open Scc.Lower

/-- **An `Accepted3a` body is free of `ZBad`.** -/
theorem noS_zbad_of_body3 : ∀ (e : Expr) {cx : Cx3} {cs bufs : List (String × Nat)}
    {scope : List String}, body3 cx cs bufs scope e = true → NoS ZBad e := by
  intro e
  induction e with
  | let_ x op e ih =>
    intro cx cs bufs scope h
    cases op
    case newBuf n τ =>
      simp only [body3, Bool.and_eq_true] at h
      obtain ⟨⟨⟨-, -⟩, hτ⟩, hm⟩ := h
      refine ⟨fun hz => ?_, ?_⟩
      · simp only [ZBad] at hz
        rw [zeroOkTy_of_elem2 hτ] at hz; cases hz
      · split at hm
        · simp only [Bool.and_eq_true] at hm
          exact ih hm.2
        · simp at hm
    case xchgAt b i v =>
      cases b <;> cases i <;> simp only [body3, Bool.and_eq_true, Bool.false_eq_true] at h
      exact ⟨id, ih h.2⟩
    all_goals first
      | (simp [body3] at h; done)
      | (simp only [body3, Bool.and_eq_true] at h
         exact ⟨fun hz => by simp [ZBad] at hz <;> simp_all [body3], ih h.2⟩)
  | split a x y e ih =>
    intro cx cs bufs scope h
    simp only [body3, Bool.and_eq_true] at h
    exact ih h.2
  | unpack a i x e ih =>
    intro cx cs bufs scope h
    simp only [body3, Bool.and_eq_true] at h
    exact ih h.2
  | ifeq a b yes no ihy ihn =>
    intro cx cs bufs scope h
    simp only [body3, Bool.and_eq_true] at h
    exact ⟨ihy h.1.2, ihn h.2⟩
  | ret a => intro _ _ _ _ _; trivial
  | tail g is a ts => intro _ _ _ _ _; trivial
  | _ => intro _ _ _ _ h; simp [body3] at h

/-- **A compiled block's body is a `body3` body** with its context's
excluded names, extern flag, earlier names (all declared) and tail names
(`plainNames`). -/
theorem body3_of_compiled3 {p : Prog} (hp : Accepted3a p = true) {d : Decl} (hd : d ∈ compiled2 p) :
    ∃ cx : Cx3, body3 cx [] [] (params2 d) d.body = true ∧
      cx.excl = reserved (setupOf p) (hasPrint p) ∧ cx.ext = hasPrint p ∧
      (∀ g ∈ cx.earlier, g ∈ p.map (·.name)) ∧ cx.tails = plainNames p := by
  obtain ⟨hdp, hdc⟩ := List.mem_filter.1 hd
  have hdc' : ((Scc.Frontend.externs p).any (·.1 == d.name)) = false := by simpa using hdc
  obtain ⟨-, hn, hds, hsp, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨hne, hnl⟩ := Spike.Lib.LowerShape.ne_nl3 hp hdp hdc'
  obtain ⟨E, hE, hEn, hEm⟩ := Spike.Lib.LowerShape.decl3_nodup hds hn List.nodup_nil (by simp) d hdp
  obtain ⟨c, hb, -, hex, hext, hearl, -, htl⟩ :=
    Spike.Lib.LowerShape.body_cx3 hE hEn hne hnl (Spike.Lib.LowerShape.setup_simple3 hds hsp)
  refine ⟨c, hb, hex, hext, fun g hg => ?_, htl⟩
  rcases hEm g (hearl g hg) with h | h
  · simp at h
  · exact h

/-- **No block of an `Accepted3a` program has a `ZBad` operation.** -/
theorem progNoS_zbad_of_accepted3a {p : Prog} (hp : Accepted3a p = true) : ProgNoS ZBad p := by
  intro d hd
  obtain ⟨-, hn, hds, hsp, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨E, hE⟩ := Spike.Lib.LowerShape.decl3_of_decls3 hds d hd
  unfold decl3 at hE
  split at hE
  · simp only [Bool.and_eq_true] at hE
    rw [Scc.Frontend.declIs_eq hE.1]; exact printExt_noZBad
  · split at hE
    · rw [Scc.Frontend.declIs_eq hE]; exact printLoop_noZBad
    · split at hE
      · simp only [Scc.Lower.main2, Bool.and_eq_true] at hE
        exact noS_zbad_of_body2 _ hE.2
      · split at hE
        · split at hE
          · simp only [Scc.Lower.setup2, Bool.and_eq_true] at hE
            exact noS_zbad_of_body2 _ hE.2
          · simp only [plain3, Bool.and_eq_true] at hE
            exact noS_zbad_of_body3 _ hE.2
        · simp only [plain3, Bool.and_eq_true] at hE
          exact noS_zbad_of_body3 _ hE.2

/-- **A buffer allocation of a compiled block has a one-word element type**
(`body3`'s check at the allocation's `let`). -/
theorem elem2_of_tailOf3 {p : Prog} (hp : Accepted3a p = true) {j : Nat} {d : Decl}
    (hd : (compiled2 p)[j]? = some d) {x : String} {cn : At} {τ : Ty} {e : Expr}
    (ht : TailOf (.let_ x (.newBuf cn τ) e) d.body) : elem2 τ = true := by
  obtain ⟨c, hb, -⟩ := body3_of_compiled3 hp (List.mem_of_getElem? hd)
  obtain ⟨_, _, _, hb'⟩ := body3_tail ht hb
  simp only [body3, Bool.and_eq_true] at hb'
  exact hb'.1.2

/-- **A plain call's callee is a declared ordinary block**: at a call of
`g` (not an extern) at a `TailOf` a compiled block's body, `callee2`'s
check holds, with no indices or type arguments. -/
theorem callee2_of_tailOf3 {p : Prog} (hp : Accepted3a p = true) {j : Nat} {d : Decl}
    (hj : (compiled2 p)[j]? = some d) {x g : String} {is : List String} {a : At} {ts : List Ty} {e' : Expr}
    (ht : TailOf (.let_ x (.call g is a ts) e') d.body)
    (hx : (Scc.Frontend.externs p).find? (·.1 == g) = none) :
    ∃ cx : Cx3, callee2 cx.toCx2 g = true ∧ is = [] ∧ ts = [] ∧
      cx.excl = reserved (setupOf p) (hasPrint p) ∧ (∀ g ∈ cx.earlier, g ∈ p.map (·.name)) := by
  obtain ⟨-, hn, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨c, hb, hex, hext, hearl, -⟩ := body3_of_compiled3 hp (List.mem_of_getElem? hj)
  obtain ⟨_, _, _, hb'⟩ := body3_tail ht hb
  simp only [body3, Bool.and_eq_true] at hb'
  have hc := hb'.1.1
  revert hc
  split
  · rename_i hh
    intro _
    exfalso
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨hpe, rfl⟩ := hh
    have := (Spike.Lib.LowerShape.print_ext3 hn (hext ▸ hpe)).1
    rw [hx] at this; cases this
  · intro hc
    simp only [Bool.and_eq_true, List.isEmpty_iff] at hc
    exact ⟨c, hc.1.1, hc.1.2, hc.2, hex, hearl⟩

/-- **A plain call has no indices and no type arguments.** -/
theorem callee_nilIdx3 {p : Prog} (hp : Accepted3a p = true) {j : Nat} {d : Decl}
    (hj : (compiled2 p)[j]? = some d) {x g : String} {is : List String} {a : At} {ts : List Ty} {e' : Expr}
    (ht : TailOf (.let_ x (.call g is a ts) e') d.body)
    (hx : (Scc.Frontend.externs p).find? (·.1 == g) = none) : is = [] ∧ ts = [] :=
  let ⟨_, _, h1, h2, _⟩ := callee2_of_tailOf3 hp hj ht hx
  ⟨h1, h2⟩

/-- **A called block returns `Int`** (`callee_plain3`). -/
theorem callee_int3 {p : Prog} (hp : Accepted3a p = true) {j : Nat} {d : Decl}
    (hj : (compiled2 p)[j]? = some d) {x g : String} {is : List String} {a : At} {ts : List Ty} {e' : Expr}
    (ht : TailOf (.let_ x (.call g is a ts) e') d.body)
    (hx : (Scc.Frontend.externs p).find? (·.1 == g) = none)
    {dg : Decl} (hf : p.find? (·.name == g) = some dg) : dg.retTy = .int := by
  obtain ⟨-, hn, hds, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨c, hc, -, -, hex, hearl⟩ := callee2_of_tailOf3 hp hj ht hx
  obtain ⟨-, dg', hf', hr, -⟩ := Spike.Lib.LowerShape.callee_plain3 hn hds hex hearl hc
  rw [hf] at hf'; cases hf'; exact hr

/-- **A called block takes `Int`** (`callee_plain3`). -/
theorem callee_argInt3 {p : Prog} (hp : Accepted3a p = true) {j : Nat} {d : Decl}
    (hj : (compiled2 p)[j]? = some d) {x g : String} {is : List String} {a : At} {ts : List Ty} {e' : Expr}
    (ht : TailOf (.let_ x (.call g is a ts) e') d.body)
    (hx : (Scc.Frontend.externs p).find? (·.1 == g) = none)
    {dg : Decl} (hf : p.find? (·.name == g) = some dg) : dg.argTy = .int := by
  obtain ⟨-, hn, hds, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨c, hc, -, -, hex, hearl⟩ := callee2_of_tailOf3 hp hj ht hx
  obtain ⟨-, dg', hf', -, ha⟩ := Spike.Lib.LowerShape.callee_plain3 hn hds hex hearl hc
  rw [hf] at hf'; cases hf'; exact ha

/-- **A called block allocates no buffer on its walk**: the callee is an
ordinary block (`plainNames`), whose body's context has no allocations
(`tail_noAlloc3`, `body3_noNewBuf`). -/
theorem callee_noNewBuf3 {p : Prog} (hp : Accepted3a p = true) {j : Nat} {d : Decl}
    (hj : (compiled2 p)[j]? = some d) {x g : String} {is : List String} {a : At} {ts : List Ty} {e' : Expr}
    (ht : TailOf (.let_ x (.call g is a ts) e') d.body)
    (hx : (Scc.Frontend.externs p).find? (·.1 == g) = none)
    {dg : Decl} (hf : p.find? (·.name == g) = some dg)
    {y : String} {n : At} {τ : Ty} {e : Expr} (hn : TailOf (.let_ y (.newBuf n τ) e) dg.body) : False := by
  obtain ⟨-, hnd, hds, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨c, hc, -, -, hex, hearl⟩ := callee2_of_tailOf3 hp hj ht hx
  have hpn : g ∈ plainNames p := by
    simp only [callee2, callee1, Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq,
      Bool.not_eq_true', hex] at hc
    obtain ⟨⟨⟨-, hgm⟩, -⟩, hgx⟩ := hc
    have hdm := List.mem_of_find?_eq_some hf
    have hdn : dg.name = g := by simpa using List.find?_some hf
    have hres : ∀ s, s ∈ reserved (setupOf p) (hasPrint p) → g ≠ s := by
      intro s hs hgs
      subst hgs
      have : (reserved (setupOf p) (hasPrint p)).contains g = true := List.contains_iff_mem.2 hs
      rw [hgx] at this; cases this
    simp only [plainNames, List.mem_map, List.mem_filter]
    refine ⟨dg, ⟨hdm, ?_⟩, hdn⟩
    simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq]
    refine ⟨⟨⟨?_, ?_⟩, by rw [hdn]; exact hgm⟩, ?_⟩
    · cases hpe : isPrintExt dg
      · rfl
      · have hpr : hasPrint p = true := List.any_eq_true.2 ⟨dg, hdm, hpe⟩
        have hnm : dg.name = "print" := by
          simp only [isPrintExt, Bool.and_eq_true, beq_iff_eq] at hpe; exact hpe.1.1.1.1
        exact absurd (hdn ▸ hnm) (hres "print" (by simp [reserved, hpr]))
    · cases hpr : hasPrint p
      · rfl
      · simp only [Bool.true_and, beq_eq_false_iff_ne, ne_eq]
        intro hl
        exact hres "printL" (by simp [reserved, hpr]) (hdn ▸ hl)
    · cases hs : (setupOf p).isSome
      · rfl
      · simp only [Bool.true_and, beq_eq_false_iff_ne, ne_eq]
        intro hr
        exact hres "rodata" (by simp [reserved, hs]) (hdn ▸ hr)
  obtain ⟨c', hc', hb2⟩ := Spike.Lib.LowerShape.tail_noAlloc3 hnd hds hpn hf
  exact body3_noNewBuf hc' hn hb2

theorem decl3_of_split {s : Option Ty} {x : Bool} {T : List String} {d : Decl} {B : Prog} :
    ∀ (A : Prog) (E : List String), decls3 E s x T (A ++ d :: B) = true →
      decl3 ((A.map (·.name)).reverse ++ E) s x T d = true
  | [], E, h => by
    simp only [List.nil_append, decls3, Bool.and_eq_true] at h
    simpa using h.1
  | a :: A, E, h => by
    simp only [List.cons_append, decls3, Bool.and_eq_true] at h
    have := decl3_of_split A (a.name :: E) h.2
    simpa using this

/-- **The call order of an `Accepted3a` program** (`callOrder2T`): at a
call of `g` at a `TailOf` the `j`th compiled block's body, `g` not among
the frontend's externs, the block `dg` named `g` is the `j'`th compiled
block, `j' < j`. -/
theorem callOrder3T {p : Prog} (hp : Accepted3a p = true) {j : Nat} {d : Decl}
    (hj : (compiled2 p)[j]? = some d) {x g : String} {is : List String} {a : At} {ts : List Ty} {e' : Expr}
    (ht : TailOf (.let_ x (.call g is a ts) e') d.body)
    (hx : (Scc.Frontend.externs p).find? (·.1 == g) = none)
    {dg : Decl} (hf : p.find? (·.name == g) = some dg) :
    ∃ j', j' < j ∧ (compiled2 p)[j']? = some dg := by
  obtain ⟨-, hnd, hds, hsp, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  have hjm := List.mem_of_getElem? hj
  obtain ⟨hdp, hdc⟩ := List.mem_filter.1 hjm
  have hdc' : ((Scc.Frontend.externs p).any (·.1 == d.name)) = false := by simpa using hdc
  obtain ⟨A, B, hpAB⟩ := List.append_of_mem hdp
  have hds' : decls3 [] (setupOf p) (hasPrint p) (plainNames p) (A ++ d :: B) = true := by rw [← hpAB]; exact hds
  have hE := decl3_of_split A [] hds'
  simp only [List.append_nil] at hE
  have hpn : (p.map (·.name)) = (A.map (·.name)) ++ d.name :: (B.map (·.name)) := by rw [hpAB]; simp
  have hnd' : ((A.map (·.name)).reverse).Nodup := by
    rw [hpn] at hnd; exact (List.reverse_perm _).nodup_iff.2 (List.nodup_append.1 hnd).1
  obtain ⟨hne, hnl⟩ := Spike.Lib.LowerShape.ne_nl3 hp hdp hdc'
  obtain ⟨c, hb, -, hex, hext, hearl, -, -⟩ :=
    Spike.Lib.LowerShape.body_cx3 hE hnd' hne hnl (Spike.Lib.LowerShape.setup_simple3 hds hsp)
  obtain ⟨_, _, _, hb'⟩ := body3_tail ht hb
  simp only [body3, Bool.and_eq_true] at hb'
  have hc := hb'.1.1
  revert hc
  split
  · rename_i hh
    intro _
    exfalso
    simp only [Bool.and_eq_true, beq_iff_eq] at hh
    obtain ⟨hpe, rfl⟩ := hh
    have := externs_print (hext ▸ hpe)
    rw [hx] at this; cases this
  intro hc
  simp only [Bool.and_eq_true] at hc
  have hcl := hc.1.1
  simp only [callee2, Scc.Lower.callee1, Bool.and_eq_true, List.contains_iff_mem] at hcl
  have hgA : g ∈ A.map (·.name) := List.mem_reverse.1 (hearl g hcl.1.1.1)
  obtain ⟨ag, hag, hagn⟩ := List.mem_map.1 hgA
  have hdgm := List.mem_of_find?_eq_some hf
  have hdgn : dg.name = g := by simpa using List.find?_some hf
  have hagp : ag ∈ p := by rw [hpAB]; simp [hag]
  have hag' : ag = dg := eq_of_name_nodup hnd hagp hdgm (hagn.trans hdgn.symm)
  subst hag'
  have hgc : (!((Scc.Frontend.externs p).any (·.1 == ag.name))) = true := by
    have := List.find?_eq_none.1 hx
    simp only [Bool.not_eq_true', List.any_eq_false]
    intro y hy; have := this y hy; rw [hagn]; simpa using this
  have hP : compiled2 p = (A.filter fun d => !((Scc.Frontend.externs p).any (·.1 == d.name))) ++
      d :: (B.filter fun d => !((Scc.Frontend.externs p).any (·.1 == d.name))) := by
    unfold compiled2
    rw [congrArg (List.filter fun d => !((Scc.Frontend.externs p).any (·.1 == d.name))) hpAB,
      List.filter_append]
    congr 1
    exact List.filter_cons_of_pos hdc
  obtain ⟨j', hj'⟩ := List.getElem?_of_mem
    (List.mem_filter.2 ⟨hag, hgc⟩ : ag ∈ A.filter fun d => !((Scc.Frontend.externs p).any (·.1 == d.name)))
  have hlt : j' < (A.filter fun d => !((Scc.Frontend.externs p).any (·.1 == d.name))).length :=
    (List.getElem?_eq_some_iff.1 hj').1
  have hPn : ((compiled2 p).map (·.name)).Nodup := (List.filter_sublist.map _).nodup hnd
  have hjl : j = (A.filter fun d => !((Scc.Frontend.externs p).any (·.1 == d.name))).length := by
    have hjlt : j < (compiled2 p).length := (List.getElem?_eq_some_iff.1 hj).1
    have h1 : ((compiled2 p).map (·.name))[j]? = some d.name := by simp [hj]
    have h2 : ((compiled2 p).map (·.name))[(A.filter fun d =>
        !((Scc.Frontend.externs p).any (·.1 == d.name))).length]? = some d.name := by
      rw [hP]; simp
    exact (List.Nodup.getElem?_inj (by simpa using hjlt) hPn).1 (h1.trans h2.symm)
  refine ⟨j', hjl ▸ hlt, ?_⟩
  rw [hP, List.getElem?_append_left hlt]
  exact hj'

/-- **An extern block makes the program one with the output extern**
(`hasPrint_of_externOf` for `Accepted3a`). -/
theorem hasPrint_of_externOf3 {p : Prog} (hp : Accepted3a p = true) {d : Decl} (hd : d ∈ p)
    {x : Scc.Frontend.Extern} (hx : Scc.Frontend.externOf d = some x) : hasPrint p = true := by
  have hr := retTy_of_externOf hx
  have hn : d.name = "print" ∨ d.name = "printL" := by
    unfold Scc.Frontend.externOf at hx
    split at hx
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact .inl hc.1.1.1.1
    · split at hx
      · rename_i _ hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact .inr hc.1
      · cases hx
  obtain ⟨-, -, hds, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨E, hE⟩ := Spike.Lib.LowerShape.decl3_of_decls3 hds d hd
  unfold decl3 at hE
  split at hE
  · rename_i hpe; exact List.any_eq_true.2 ⟨d, hd, hpe⟩
  split at hE
  · rename_i hl; simp only [Bool.and_eq_true] at hl; exact hl.1
  have hm : d.name ≠ "main" := by rcases hn with h | h <;> rw [h] <;> decide
  have hro : d.name ≠ "rodata" := by rcases hn with h | h <;> rw [h] <;> decide
  simp only [beq_iff_eq, hm, hro, ↓reduceIte] at hE
  exfalso
  split at hE <;>
  · try simp only [plain3, Bool.and_eq_true, beq_iff_eq] at hE
    exact absurd (hr.symm.trans hE.1.1.2) (by simp)

/-- **An extern called at a point of a compiled block is `print`**, with no
type arguments (`extern_call_print` for `Accepted3a`). -/
theorem extern_call_print3 {p : Prog} (hp : Accepted3a p = true) {j : Nat} {d : Decl}
    (hj : (compiled2 p)[j]? = some d) {x g : String} {is : List String} {a : At} {ts : List Ty} {e : Expr}
    (ht : TailOf (.let_ x (.call g is a ts) e) d.body) {xe : String × Scc.Frontend.Extern}
    (hx : (Scc.Frontend.externs p).find? (·.1 == g) = some xe) : g = "print" ∧ ts = [] := by
  have hxm := List.mem_of_find?_eq_some hx
  have hxn : xe.1 = g := by simpa using List.find?_some hx
  obtain ⟨dx, hdx, hex⟩ := List.mem_filterMap.1 hxm
  obtain ⟨ex, hex', hxe⟩ := Option.map_eq_some_iff.1 hex
  have hP := hasPrint_of_externOf3 hp hdx hex'
  have hgn : g = "print" ∨ g = "printL" := by
    rw [← hxn, ← hxe]
    unfold Scc.Frontend.externOf at hex'
    split at hex'
    · rename_i hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact .inl hc.1.1.1.1
    · split at hex'
      · rename_i _ hc; simp only [Bool.and_eq_true, beq_iff_eq] at hc; exact .inr hc.1
      · cases hex'
  obtain ⟨c, hb, hexc, -⟩ := body3_of_compiled3 hp (List.mem_of_getElem? hj)
  obtain ⟨_, _, _, hb'⟩ := body3_tail ht hb
  simp only [body3, Bool.and_eq_true] at hb'
  have hc := hb'.1.1
  revert hc
  split
  · rename_i hh
    intro hc
    simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff] at hh hc
    exact ⟨hh.2, hc.2⟩
  · intro hc
    simp only [callee2, Bool.and_eq_true, Bool.not_eq_true'] at hc
    exfalso
    have hres : (reserved (setupOf p) (hasPrint p)).contains g = true := by
      rcases hgn with rfl | rfl <;> simp [reserved, hP]
    rw [← hexc, hc.1.1.2] at hres
    cases hres

/-- **A `let`'s continuation at a point of a compiled block is free of
`ZBad`** (`noS_cont` for `Accepted3a`). -/
theorem noS_cont3 {p : Prog} (hp : Accepted3a p = true) {j : Nat} {d : Decl} (hj : (compiled2 p)[j]? = some d)
    {x : String} {op : Op} {e : Expr} (ht : TailOf (.let_ x op e) d.body) : NoS ZBad e := by
  obtain ⟨c, hb, -⟩ := body3_of_compiled3 hp (List.mem_of_getElem? hj)
  obtain ⟨_, _, _, hb'⟩ := body3_tail ht hb
  obtain ⟨_, _, _, hb''⟩ := body3_let_tail hb'
  exact noS_zbad_of_body3 e hb''

/-- **The output extern's block is in the program** (`printExt_mem` for
`Accepted3a`). -/
theorem printExt_mem3 {p : Prog} (hp : Accepted3a p = true) (hP : hasPrint p = true) :
    Scc.Frontend.printExtD ∈ p := by
  obtain ⟨d, hd, hpe⟩ := List.any_eq_true.1 hP
  obtain ⟨-, -, hds, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨E, hE⟩ := Spike.Lib.LowerShape.decl3_of_decls3 hds d hd
  unfold decl3 at hE
  simp only [hpe, ite_true, Bool.and_eq_true] at hE
  rw [← Scc.Frontend.declIs_eq hE.1]
  exact hd

/-- **The output extern by name** (`printDecl_of_accepted2` for
`Accepted3a`). -/
theorem printDecl_of_accepted3a {p : Prog} (hp : Accepted3a p = true) (hP : hasPrint p = true) :
    p.find? (·.name == "print") = some Scc.Frontend.printExtD := by
  have hm := printExt_mem3 hp hP
  obtain ⟨-, hnd, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  cases h : p.find? (·.name == "print") with
  | none => exact absurd (List.find?_eq_none.1 h _ hm) (by decide)
  | some d =>
    have hd := List.mem_of_find?_eq_some h
    have hn : d.name = "print" := by simpa using List.find?_some h
    rw [eq_of_name_nodup hnd hd hm (by rw [hn]; rfl)]

/-- **The extern's loop by name** (`printL_of_accepted2` for
`Accepted3a`): `printL`, declared before the extern, is the loop
(`decl3` at a block named `printL` in a program with the extern). -/
theorem printL_of_accepted3a {p : Prog} (hp : Accepted3a p = true) (hP : hasPrint p = true) :
    p.find? (·.name == "printL") = some Spike.Lib.PrintSrc.printLD := by
  have hm := printExt_mem3 hp hP
  obtain ⟨-, hnd, hds, -⟩ := Spike.Lib.LowerShape.acc3_parts hp
  obtain ⟨E, hE, -, hEm⟩ := Spike.Lib.LowerShape.decl3_nodup hds hnd List.nodup_nil (by simp) _ hm
  unfold decl3 at hE
  simp only [show isPrintExt Scc.Frontend.printExtD = true by decide, ite_true, Bool.and_eq_true] at hE
  have hL : "printL" ∈ E := by simpa using hE.2
  obtain ⟨d', hd', hn⟩ := List.mem_map.1 ((hEm _ hL).resolve_left (by simp))
  cases h : p.find? (·.name == "printL") with
  | none => exact absurd (List.find?_eq_none.1 h d' hd') (by simp [hn])
  | some d =>
    have hd := List.mem_of_find?_eq_some h
    have hdn : d.name = "printL" := by simpa using List.find?_some h
    obtain ⟨E', hE'⟩ := Spike.Lib.LowerShape.decl3_of_decls3 hds d hd
    unfold decl3 at hE'
    have hpe : isPrintExt d = false := by
      cases hq : isPrintExt d
      · rfl
      · simp only [isPrintExt, Bool.and_eq_true, beq_iff_eq] at hq
        rw [hdn] at hq; exact absurd hq.1.1.1.1 (by decide)
    simp only [hpe, hP, hdn, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.and_self] at hE'
    rw [Scc.Frontend.declIs_eq hE']
    rfl

/-! ## The facts as one record -/

/-- **The program facts the G1 producers read** about the compiled blocks'
plain calls: no `ZBad` operation, and a plain callee (at a `TailOf` a
compiled block's body, not an extern) has no indices or type arguments, is
`Int → Int`, allocates no buffer and is an earlier compiled block. -/
structure PFacts (p : Prog) : Prop where
  zb : ProgNoS ZBad p
  cnil : ∀ {j : Nat} {d : Decl}, (compiled2 p)[j]? = some d → ∀ {x g : String} {is : List String} {a : At}
    {ts : List Ty} {e' : Expr}, TailOf (.let_ x (.call g is a ts) e') d.body →
    (Scc.Frontend.externs p).find? (·.1 == g) = none → is = [] ∧ ts = []
  cint : ∀ {j : Nat} {d : Decl}, (compiled2 p)[j]? = some d → ∀ {x g : String} {is : List String} {a : At}
    {ts : List Ty} {e' : Expr}, TailOf (.let_ x (.call g is a ts) e') d.body →
    (Scc.Frontend.externs p).find? (·.1 == g) = none → ∀ {dg : Decl}, p.find? (·.name == g) = some dg →
    dg.retTy = .int
  carg : ∀ {j : Nat} {d : Decl}, (compiled2 p)[j]? = some d → ∀ {x g : String} {is : List String} {a : At}
    {ts : List Ty} {e' : Expr}, TailOf (.let_ x (.call g is a ts) e') d.body →
    (Scc.Frontend.externs p).find? (·.1 == g) = none → ∀ {dg : Decl}, p.find? (·.name == g) = some dg →
    dg.argTy = .int
  cnb : ∀ {j : Nat} {d : Decl}, (compiled2 p)[j]? = some d → ∀ {x g : String} {is : List String} {a : At}
    {ts : List Ty} {e' : Expr}, TailOf (.let_ x (.call g is a ts) e') d.body →
    (Scc.Frontend.externs p).find? (·.1 == g) = none → ∀ {dg : Decl}, p.find? (·.name == g) = some dg →
    ∀ {y : String} {n : At} {τ : Ty} {e : Expr}, TailOf (.let_ y (.newBuf n τ) e) dg.body → False
  ord : ∀ {j : Nat} {d : Decl}, (compiled2 p)[j]? = some d → ∀ {x g : String} {is : List String} {a : At}
    {ts : List Ty} {e' : Expr}, TailOf (.let_ x (.call g is a ts) e') d.body →
    (Scc.Frontend.externs p).find? (·.1 == g) = none → ∀ {dg : Decl}, p.find? (·.name == g) = some dg →
    ∃ j', j' < j ∧ (compiled2 p)[j']? = some dg

/-- **`PFacts` of an `Accepted2` program.** -/
theorem PFacts.ofAcc2 {p : Prog} (hp : Accepted2 p = true) : PFacts p :=
  ⟨progNoS_zbad_of_accepted2 hp, fun hj => callee_nilIdx hp hj, fun hj => callee_int hp hj,
    fun hj => callee_argInt hp hj, fun hj => callee_noNewBuf hp hj, fun hj => callOrder2T hp hj⟩

/-- **`PFacts` of an `Accepted3a` program.** -/
theorem PFacts.ofAcc3a {p : Prog} (hp : Accepted3a p = true) : PFacts p :=
  ⟨progNoS_zbad_of_accepted3a hp, fun hj => callee_nilIdx3 hp hj, fun hj => callee_int3 hp hj,
    fun hj => callee_argInt3 hp hj, fun hj => callee_noNewBuf3 hp hj, fun hj => callOrder3T hp hj⟩

end Spike.Lib.LowerNode

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerNode.progNoS_zbad_of_accepted3a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.progNoS_zbad_of_accepted3a

/-- info: 'Spike.Lib.LowerNode.elem2_of_tailOf3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.elem2_of_tailOf3

/-- info: 'Spike.Lib.LowerNode.callee_noNewBuf3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.callee_noNewBuf3

/-- info: 'Spike.Lib.LowerNode.callOrder3T' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.callOrder3T

/-- info: 'Spike.Lib.LowerNode.extern_call_print3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.extern_call_print3

/-- info: 'Spike.Lib.LowerNode.noS_cont3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.noS_cont3

/-- info: 'Spike.Lib.LowerNode.printDecl_of_accepted3a' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.printDecl_of_accepted3a

/-- info: 'Spike.Lib.LowerNode.printL_of_accepted3a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.printL_of_accepted3a
