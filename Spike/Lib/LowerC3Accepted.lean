/-
**The closed form of every compiled block of an `Accepted3a` program**:
`accepted2_lowerC2`'s twin, from `lowerC2_ofBody3`.

- `acc3_parts`: the checks of `Accepted3a` used here;
- `body3_of_body2`: an `Accepted2` body is an `Accepted3a` body;
- `decl3_of_decls3`, `decl3_nodup`, `retTy_decl3`, `setup_simple3`,
  `body_cx3`: `decls3`'s blocks and a compiled block's body and context;
- `callee_plain3`, `print_ext3`, `tail_plain3`: plain callees, the extern
  and tail callees as the lowering expects;
- `tailQ_of_tailsOk3`; `accepted3a_lowerC2`.
-/
import Spike.Lib.LowerShapeC3Some
import Spike.Lib.LowerSplitC2Of

namespace Spike.Lib.LowerShape

open CoreLang CoreTerm
open Scc.IR
open Scc.Lower
open Scc.Lower.Inv
open Spike.Lib.LowerNode (Post Post.bind Post.bind' Post.pure Post.throw Post.mono Post.and post_needSome post_words
  post_lookupV post_one post_cellAddrs post_loadAt IsReg flatL Compat AgreeW AgreeW.length AgreeW.take_drop
  compat_prodOf valWords_compat Rel RelE BufInv bufTy find?_cons_name lookup_cons_name lookup_unbuf
  post_evalAt atom1_var let_step3 layQ CxOK OpQ bind_ok_inv)

open Scc.Lower (Cx3 body3 decl3 decls3 plain3 plainNames tailsOk3 rankOk3 blocksOk3 Accepted3a)

/-- **`Accepted3a`'s checks used below.** -/
theorem acc3_parts {p : Prog} (hp : Accepted3a p = true) :
    blocksOk3 p = true ∧ (p.map (·.name)).Nodup ∧ decls3 [] (setupOf p) (hasPrint p) (plainNames p) p = true ∧
      setupPresent p = true ∧ layoutOk2 p = true ∧ callsOk2 p = true ∧ tailsOk3 p = true ∧ refOk2 p = true ∧
      countsOk2 p = true ∧ rankOk3 p = true ∧ immsCoherent2 p = true := by
  simp only [Accepted3a, Bool.and_eq_true, decide_eq_true_eq] at hp
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hn⟩, -⟩, hds⟩, hsp⟩, hic⟩, hlay⟩, href⟩, hcalls⟩, htl⟩, hcnt⟩, -⟩, hrk⟩ := hp
  exact ⟨hb, hn, hds, hsp, hlay, hcalls, htl, href, hcnt, hrk, hic⟩

/-- **An `Accepted2` body is an `Accepted3a` body** at any tail callees. -/
theorem body3_of_body2 (cx : Cx2) (T : List String) :
    ∀ (e : Expr) (cs bufs : List (String × Nat)) (scope : List String),
      body2 cx cs bufs scope e = true → body3 ⟨cx, T⟩ cs bufs scope e = true := by
  intro e
  induction e with
  | let_ x op e ih =>
    intro cs bufs scope h
    cases op with
    | newBuf n τ =>
      simp only [body2, Bool.and_eq_true] at h
      simp only [body3, Bool.and_eq_true]
      refine ⟨h.1, ?_⟩
      have h2 := h.2
      split at h2
      · rename_i k hk
        rw [hk]
        simp only [Bool.and_eq_true] at h2 ⊢
        exact ⟨h2.1, ih _ _ _ h2.2⟩
      · cases h2
    | xchgAt b i v =>
      cases b <;> cases i <;> simp only [body2, body3, Bool.and_eq_true, Bool.false_eq_true] at h ⊢
      exact ⟨h.1, ih _ _ _ h.2⟩
    | call g is a ts =>
      simp only [body2, Bool.and_eq_true] at h
      simp only [body3, Bool.and_eq_true]
      exact ⟨h.1, ih _ _ _ h.2⟩
    | _ =>
      first
        | (simp only [body2, Bool.and_eq_true] at h; simp only [body3, Bool.and_eq_true]; exact ⟨h.1, ih _ _ _ h.2⟩)
        | (simp [body2] at h)
  | split a x y e ih =>
    intro cs bufs scope h
    simp only [body2, Bool.and_eq_true] at h
    simp only [body3, Bool.and_eq_true]
    exact ⟨h.1, ih _ _ _ h.2⟩
  | unpack a i x e ih =>
    intro cs bufs scope h
    simp only [body2, Bool.and_eq_true] at h
    simp only [body3, Bool.and_eq_true]
    exact ⟨h.1, ih _ _ _ h.2⟩
  | ifeq a b y n ihy ihn =>
    intro cs bufs scope h
    simp only [body2, Bool.and_eq_true] at h
    simp only [body3, Bool.and_eq_true]
    exact ⟨⟨h.1.1, ihy _ _ _ h.1.2⟩, ihn _ _ _ h.2⟩
  | ret a => intro cs bufs scope h; simpa [body2, body3] using h
  | _ => intro cs bufs scope h; simp [body2] at h

/-- `tailsOk3`'s check at a point of a block's walk gives `tailQ`. -/
theorem tailQ_of_tailsOk3 {p : Prog} (h : tailsOk3 p = true) {d : Decl} (hd : d ∈ p)
    {q : Expr × List (String × LitV)}
    (hq : q ∈ litWalk2 p ((params2 d).map (·, shapeOf d.argTy)) d.body) : tailQ p q = true := by
  have hq' := List.all_eq_true.mp (List.all_eq_true.mp h d hd) q hq
  obtain ⟨e, lits⟩ := q
  cases e <;> simp_all [tailQ]

theorem decl3_of_decls3 {s : Option Ty} {x : Bool} {T : List String} :
    ∀ {E : List String} {p : Prog}, decls3 E s x T p = true → ∀ d ∈ p, ∃ E', decl3 E' s x T d = true
  | _, [], _, d, hd => absurd hd List.not_mem_nil
  | E, d' :: ds, h, d, hd => by
    simp only [decls3, Bool.and_eq_true] at h
    rcases List.mem_cons.mp hd with rfl | hd
    · exact ⟨E, h.1⟩
    · exact decl3_of_decls3 h.2 d hd

theorem retTy_decl3 {E T : List String} {s : Option Ty} {x : Bool} {d : Decl} (h : decl3 E s x T d = true) :
    simpleTy d.retTy = true := by
  unfold decl3 at h
  split at h
  · rename_i hp
    simp only [Scc.Lower.isPrintExt, Bool.and_eq_true, beq_iff_eq] at hp
    rw [hp.2]; rfl
  · split at h
    · rw [Scc.Frontend.declIs_eq h]; rfl
    · split at h
      · simp only [Scc.Lower.main2, Bool.and_eq_true, beq_iff_eq] at h
        rw [h.1.1.2]; rfl
      · split at h
        · split at h
          · simp only [Scc.Lower.setup2, Bool.and_eq_true, beq_iff_eq] at h
            rw [h.1.1.1.2]; exact h.1.2.1
          · simp only [plain3, Bool.and_eq_true, beq_iff_eq] at h
            rw [h.1.1.2]; rfl
        · simp only [plain3, Bool.and_eq_true, beq_iff_eq] at h
          rw [h.1.1.2]; rfl

theorem setup_simple3 {p : Prog} {x : Bool} {T : List String} (hds : decls3 [] (setupOf p) x T p = true)
    (hsp : Scc.Lower.setupPresent p = true) : ∀ t, Scc.Lower.setupOf p = some t → simpleTy t = true := by
  intro t ht
  simp only [Scc.Lower.setupPresent, ht] at hsp
  obtain ⟨r, hr, hn⟩ := List.any_eq_true.1 hsp
  have hn' : r.name = "rodata" := by simpa using hn
  obtain ⟨E, hE⟩ := decl3_of_decls3 hds r hr
  rw [ht] at hE
  have h1 : Scc.Lower.isPrintExt r = false := by simp [Scc.Lower.isPrintExt, hn']
  unfold decl3 at hE
  simp only [h1, hn', Bool.false_eq_true, ↓reduceIte] at hE
  simp only [Scc.Lower.setup2, show ("rodata" == "printL") = false by decide,
    show ("rodata" == "main") = false by decide, show ("rodata" == "rodata") = true by decide, Bool.false_eq_true,
    and_false, ↓reduceIte, Bool.and_eq_true] at hE
  exact hE.1.2.1

theorem decl3_nodup {s : Option Ty} {x : Bool} {T : List String} :
    ∀ {E : List String} {ds : Prog}, decls3 E s x T ds = true → (ds.map (·.name)).Nodup → E.Nodup →
      (∀ g ∈ E, g ∉ ds.map (·.name)) →
      ∀ d ∈ ds, ∃ E', decl3 E' s x T d = true ∧ E'.Nodup ∧ ∀ g ∈ E', g ∈ E ∨ g ∈ ds.map (·.name)
  | _, [], _, _, _, _, d, hd => absurd hd List.not_mem_nil
  | E, d' :: ds, h, hn, hE, hd, d, hm => by
    simp only [decls3, Bool.and_eq_true] at h
    simp only [List.map_cons, List.nodup_cons] at hn
    rcases List.mem_cons.mp hm with rfl | hm
    · exact ⟨E, h.1, hE, fun g hg => .inl hg⟩
    · have hnE : d'.name ∉ E := fun hh => hd _ hh (List.mem_cons_self ..)
      obtain ⟨E', h1, h2, h3⟩ := decl3_nodup h.2 hn.2 (List.nodup_cons.2 ⟨hnE, hE⟩)
        (fun g hg => by
          rcases List.mem_cons.1 hg with rfl | hg
          · exact hn.1
          · exact fun hh => hd g hg (List.mem_cons_of_mem _ hh)) d hm
      refine ⟨E', h1, h2, fun g hg => ?_⟩
      rcases h3 g hg with hg | hg
      · rcases List.mem_cons.1 hg with rfl | hg
        · exact .inr (List.mem_cons_self ..)
        · exact .inl hg
      · exact .inr (List.mem_cons_of_mem _ hg)

/-- **A compiled block's body and its context** (`body_cx2` at `decl3`). -/
theorem body_cx3 {p : Prog} {E T : List String} {d : Decl}
    (h : decl3 E (setupOf p) (hasPrint p) T d = true) (hE : E.Nodup)
    (hne : isPrintExt d = false) (hnl : ¬(hasPrint p = true ∧ d.name = "printL"))
    (hs : ∀ t, setupOf p = some t → simpleTy t = true) :
    ∃ cx2 : Cx3, body3 cx2 [] [] (params2 d) d.body = true ∧ (d.argTy = .unit ∨ simpleTy d.argTy = true) ∧
      cx2.excl = reserved (setupOf p) (hasPrint p) ∧ cx2.ext = hasPrint p ∧ (∀ g ∈ cx2.earlier, g ∈ E) ∧
      (cx2.alloc = true → cx2.earlier.contains "print" = false) ∧ cx2.tails = T := by
  have hx : (hasPrint p && d.name == "printL") = false := by
    cases hp : hasPrint p <;> simp_all
  unfold decl3 at h
  simp only [hne, hx, Bool.false_eq_true, ↓reduceIte] at h
  split at h
  · simp only [main2, Bool.and_eq_true] at h
    refine ⟨⟨_, T⟩, body3_of_body2 _ T _ _ _ _ h.2, ?_, rfl, rfl, fun g hg => hg, fun h => (by cases h), rfl⟩
    have h1 := h.1.2
    rcases hsp : setupOf p with _ | t
    · simp only [hsp, beq_iff_eq] at h1; left; exact h1
    · simp only [hsp, beq_iff_eq] at h1; right; rw [h1]; simp [simpleTy, hs t hsp]
  · split at h
    · split at h
      · simp only [setup2, Bool.and_eq_true, beq_iff_eq] at h
        have hu : d.argTy = .unit := h.1.1.1.1.2
        have hp : params2 d = [] := by simp [params2, hu]
        refine ⟨⟨_, T⟩, by rw [hp]; exact body3_of_body2 _ T _ _ _ _ h.2, Or.inl hu, rfl, rfl,
          fun g hg => List.mem_of_mem_erase hg, fun _ => ?_, rfl⟩
        simp [hE.mem_erase_iff]
      · simp only [plain3, Bool.and_eq_true, beq_iff_eq] at h
        exact ⟨_, h.2, Or.inr (by rw [h.1.2]; rfl), rfl, rfl, fun g hg => hg, fun h => (by cases h), rfl⟩
    · simp only [plain3, Bool.and_eq_true, beq_iff_eq] at h
      exact ⟨_, h.2, Or.inr (by rw [h.1.2]; rfl), rfl, rfl, fun g hg => hg, fun h => (by cases h), rfl⟩

theorem callee_plain3 {p : Prog} {T : List String} (hn : (p.map (·.name)).Nodup)
    (hds : decls3 [] (setupOf p) (hasPrint p) T p = true) {cx2 : Cx3}
    (hex : cx2.excl = reserved (setupOf p) (hasPrint p)) (hearl : ∀ g ∈ cx2.earlier, g ∈ p.map (·.name))
    {g : String} (hg : callee2 cx2.toCx2 g = true) :
    (Scc.Frontend.externs p).find? (·.1 == g) = none ∧
      ∃ dg, p.find? (·.name == g) = some dg ∧ dg.retTy = .int ∧ dg.argTy = .int := by
  simp only [callee2, callee1, Bool.and_eq_true, List.contains_iff_mem, bne_iff_ne, ne_eq,
    Bool.not_eq_true', hex] at hg
  obtain ⟨⟨⟨hgE, hgm⟩, -⟩, hgx⟩ := hg
  obtain ⟨d0, hd0, hd0n⟩ := List.mem_map.1 (hearl g hgE)
  obtain ⟨dg, hdg⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨d0, hd0, by simp [hd0n]⟩ : (p.find? (·.name == g)).isSome = true)
  have hdm := List.mem_of_find?_eq_some hdg
  have hdn : dg.name = g := by simpa using List.find?_some hdg
  have hres : ∀ n, n ∈ reserved (setupOf p) (hasPrint p) → g ≠ n := by
    intro n hn' hgn
    subst hgn
    have : (reserved (setupOf p) (hasPrint p)).contains g = true := List.contains_iff_mem.2 hn'
    rw [hgx] at this; cases this
  obtain ⟨E, hE⟩ := decl3_of_decls3 hds dg hdm
  have hpl : plain3 E (reserved (setupOf p) (hasPrint p)) (hasPrint p) T dg = true := by
    unfold decl3 at hE
    split at hE
    · rename_i hpe
      have hpr : hasPrint p = true := List.any_eq_true.2 ⟨dg, hdm, hpe⟩
      have hnm : dg.name = "print" := by
        simp only [isPrintExt, Bool.and_eq_true, beq_iff_eq] at hpe; exact hpe.1.1.1.1
      exact absurd (hdn ▸ hnm) (hres "print" (by simp [reserved, hpr]))
    · split at hE
      · rename_i hpl
        simp only [Bool.and_eq_true, beq_iff_eq] at hpl
        exact absurd (hdn ▸ hpl.2) (hres "printL" (by simp [reserved, hpl.1]))
      · split at hE
        · rename_i hm
          exact absurd (hdn ▸ (by simpa using hm)) hgm
        · split at hE
          · rename_i t ht
            split at hE
            · rename_i hr
              exact absurd (hdn ▸ (by simpa using hr)) (hres "rodata" (by simp [reserved, ht]))
            · exact hE
          · exact hE
  simp only [plain3, Bool.and_eq_true, beq_iff_eq] at hpl
  refine ⟨?_, dg, hdg, hpl.1.1.2, hpl.1.2⟩
  cases hf : (Scc.Frontend.externs p).find? (·.1 == g) with
  | none => rfl
  | some _ =>
    have := Spike.Lib.LowerNode.externs_unit hn dg hdm (by rw [hdn, hf]; rfl)
    rw [hpl.1.1.2] at this; cases this

theorem print_ext3 {p : Prog} (hn : (p.map (·.name)).Nodup) (hpr : hasPrint p = true) :
    ((Scc.Frontend.externs p).find? (·.1 == "print")).isSome = true ∧
      ∃ dp, p.find? (·.name == "print") = some dp ∧ dp.retTy = .unit ∧ dp.argTy = Scc.Frontend.ownSliceTy := by
  obtain ⟨dp, hm, hi⟩ := List.any_eq_true.1 hpr
  have hi' := hi
  simp only [isPrintExt, Bool.and_eq_true, beq_iff_eq, printOwnSig_eq, Option.some.injEq] at hi'
  have hnm : dp.name = "print" := hi'.1.1.1.1
  refine ⟨List.find?_isSome.2 ⟨(dp.name, .print), List.mem_filterMap.2 ⟨dp, hm, by
    rw [Spike.Lib.LowerNode.externOf_of_isPrintExt hi]; rfl⟩, by simp [hnm]⟩, ?_⟩
  obtain ⟨dp', hdp'⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨dp, hm, by simp [hnm]⟩ : (p.find? (·.name == "print")).isSome = true)
  have hdm := List.mem_of_find?_eq_some hdp'
  have hdn : dp'.name = "print" := by simpa using List.find?_some hdp'
  have := Spike.Lib.LowerNode.eq_of_name_nodup hn hdm hm (hdn.trans hnm.symm)
  subst this
  exact ⟨dp', hdp', hi'.2, hi'.1.2⟩

/-- **A tail callee is a code block `Int → Int`**, not an extern (`plainNames`,
`decl3`'s `plain3`). -/
theorem tail_plain3 {p : Prog} {T : List String} (hn : (p.map (·.name)).Nodup)
    (hds : decls3 [] (setupOf p) (hasPrint p) T p = true) {g : String} (hg : g ∈ plainNames p) :
    (Scc.Frontend.externs p).find? (·.1 == g) = none ∧
      ∃ dg, p.find? (·.name == g) = some dg ∧ dg.argTy = .int ∧ dg.retTy = .int := by
  simp only [plainNames, List.mem_map, List.mem_filter] at hg
  obtain ⟨d0, ⟨hd0, hc0⟩, rfl⟩ := hg
  obtain ⟨dg, hdg⟩ := Option.isSome_iff_exists.1
    (List.find?_isSome.2 ⟨d0, hd0, by simp⟩ : (p.find? (·.name == d0.name)).isSome = true)
  have hdm := List.mem_of_find?_eq_some hdg
  have hdn : dg.name = d0.name := by simpa using List.find?_some hdg
  have := Spike.Lib.LowerNode.eq_of_name_nodup hn hdm hd0 hdn
  subst this
  obtain ⟨E, hE⟩ := decl3_of_decls3 hds dg hdm
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hc0
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc0
  have hpl : plain3 E (reserved (setupOf p) (hasPrint p)) (hasPrint p) T dg = true := by
    unfold decl3 at hE
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hE
    have hm : (dg.name == "main") = false := by simpa using h3
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at hE
    split at hE
    · rename_i s hs
      rw [hs] at h4
      have hr : (dg.name == "rodata") = false := by simpa using h4
      simpa [hr] using hE
    · exact hE
  simp only [plain3, Bool.and_eq_true, beq_iff_eq] at hpl
  refine ⟨?_, dg, hdg, hpl.1.2, hpl.1.1.2⟩
  cases hf : (Scc.Frontend.externs p).find? (·.1 == dg.name) with
  | none => rfl
  | some _ =>
    have := Spike.Lib.LowerNode.externs_unit hn dg hdm (by rw [hf]; rfl)
    rw [hpl.1.1.2] at this; cases this

/-- **A tail callee's body allocates no buffer**: the ordinary block named
`g` has a `body3` body at a context without allocations (`plain3`). -/
theorem tail_noAlloc3 {p : Prog} {T : List String} (hn : (p.map (·.name)).Nodup)
    (hds : decls3 [] (setupOf p) (hasPrint p) T p = true) {g : String} (hg : g ∈ plainNames p) {dg : Decl}
    (hdg : p.find? (·.name == g) = some dg) :
    ∃ c : Cx3, c.alloc = false ∧ body3 c [] [] (params2 dg) dg.body = true := by
  simp only [plainNames, List.mem_map, List.mem_filter] at hg
  obtain ⟨d0, ⟨hd0, hc0⟩, rfl⟩ := hg
  have hdm := List.mem_of_find?_eq_some hdg
  have hdn : dg.name = d0.name := by simpa using List.find?_some hdg
  have := Spike.Lib.LowerNode.eq_of_name_nodup hn hdm hd0 hdn
  subst this
  obtain ⟨E, hE⟩ := decl3_of_decls3 hds dg hdm
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, ne_eq] at hc0
  obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc0
  have hpl : plain3 E (reserved (setupOf p) (hasPrint p)) (hasPrint p) T dg = true := by
    unfold decl3 at hE
    simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hE
    have hm : (dg.name == "main") = false := by simpa using h3
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at hE
    split at hE
    · rename_i s hs
      rw [hs] at h4
      have hr : (dg.name == "rodata") = false := by simpa using h4
      simpa [hr] using hE
    · exact hE
  simp only [plain3, Bool.and_eq_true] at hpl
  exact ⟨_, rfl, hpl.2⟩

/-- **The closed form of a compiled block of an `Accepted3a` program**
(`accepted2_lowerC2` at `decl3`, from `lowerC2_ofBody3`). -/
theorem accepted3a_lowerC2 {p : Prog} (hp : Accepted3a p = true) {d : Decl} (hd : d ∈ p)
    (hc : ((Scc.Frontend.externs p).any (·.1 == d.name)) = false) {obj : Scc.ObjLayout}
    {fm : Func × Array (Node × Point)} (hl : lowerDeclMarks p (Scc.Frontend.externs p) d obj = .ok fm) :
    ∃ na nr sc hq r, Scc.Obj.valWords d.argTy = some na ∧ na ≤ maxArgs ∧ Scc.Obj.valWords d.retTy = some nr ∧
      nr ≤ maxRets ∧ markR d.argTy ((paramsR d na).map .reg) = some (sc, hq) ∧
      lowerC2 { prog := p, externs := Scc.Frontend.externs p, fn := d.name, obj } (env2 d na) 0 "entry" 0 d.body =
        some r := by
  obtain ⟨-, hn, hds, hsp, hlay, hcalls, htl, -, -, -, -⟩ := acc3_parts hp
  have hne := Spike.Lib.LowerNode.isPrintExt_false_of_compiled hd hc
  have hnl : ¬(hasPrint p = true ∧ d.name = "printL") := by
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
  obtain ⟨E, hE, hEn, hEm⟩ := decl3_nodup hds hn List.nodup_nil (by simp) d hd
  obtain ⟨cx2, hb, harg, hex, hext, hearl, halloc, htails⟩ :=
    body_cx3 hE hEn hne hnl (setup_simple3 hds hsp)
  have hearl' : ∀ g ∈ cx2.earlier, g ∈ p.map (·.name) := fun g hg => by
    rcases hEm g (hearl g hg) with h | h
    · cases h
    · exact h
  have hcx : CxOK { prog := p, externs := Scc.Frontend.externs p, fn := d.name, obj } p :=
    ⟨rfl, fun d' hd' => by
      obtain ⟨E', hE'⟩ := decl3_of_decls3 hds d' hd'
      exact retTy_decl3 hE', Spike.Lib.LowerNode.externs_unit hn⟩
  have hU := fun g hg => callee_plain3 hn hds hex hearl' (g := g) hg
  have hP : cx2.ext = true → cx2.earlier.contains "print" = true → cx2.alloc = false ∧
      ((Scc.Frontend.externs p).find? (·.1 == "print")).isSome = true ∧
      ∃ dp, p.find? (·.name == "print") = some dp ∧ dp.retTy = .unit ∧ dp.argTy = Scc.Frontend.ownSliceTy := by
    intro he hcp
    refine ⟨?_, print_ext3 hn (hext ▸ he)⟩
    cases ha : cx2.alloc
    · rfl
    · rw [halloc ha] at hcp; cases hcp
  have hTl : ∀ g, cx2.tails.contains g = true → (Scc.Frontend.externs p).find? (·.1 == g) = none ∧
      ∃ dg, p.find? (·.name == g) = some dg ∧ dg.argTy = .int := fun g hg => by
    rw [htails] at hg
    obtain ⟨h1, dg, h2, h3, -⟩ := tail_plain3 hn hds (List.contains_iff_mem.mp hg)
    exact ⟨h1, dg, h2, h3⟩
  have hW : ∀ q ∈ litWalk2 p ((params2 d).map (·, shapeOf d.argTy)) d.body,
      layQ q = true ∧ callQ p q = true ∧ tailQ p q = true := fun q hq =>
    ⟨List.all_eq_true.mp hlay q (List.mem_flatMap.2 ⟨d, hd, hq⟩), callQ_of_callsOk2 hcalls hd hq,
      tailQ_of_tailsOk3 htl hd hq⟩
  exact lowerC2_ofBody3 hcx hb harg hU hP hTl hW hl

end Spike.Lib.LowerShape
