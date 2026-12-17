/-
**`Accepted2` programs are `Accepted3a` programs** (`accepted3a_of_accepted2`):
an `Accepted2` body makes no tail call and calls only earlier blocks
(`body2_calls`); only the extern and its loop tail-call, to the loop
(`printL`), with its parameter layout (`extTailB`).

- `body2_calls`, `openW3_eq`, `litWalk2_noTail`: an `Accepted2` body's calls,
  weights and walk;
- `decl2_cases`, `decls2_at`: an `Accepted2` block is the extern, its loop,
  or an `Accepted2` body over the blocks before it;
- `rankF`, `rankF_stable`, `rankOk3_of_before`: the ranks settle within
  `|p| + 1` rounds when every callee is declared earlier (or is the block
  itself, tail-called only, with no plain call);
- `blocksOk3_of`, `decls3_of_decls2`, `tailsOk3_of`: the changed checks.
-/
import Spike.Lib.LowerC3Accepted
import Spike.Lib.Src.Rank3

namespace Spike.Lib.LowerNode

open CoreLang CoreTerm
open Scc.Lower
open Scc.Frontend (printLoopD printExtD printBody printLBody printLTy ownSliceTy declIs_eq)

/-! ## Bodies -/

/-- **An `Accepted2` body calls only blocks of `cx.earlier`** and makes no
tail call. -/
theorem body2_calls {cx : Cx2} : ∀ {e : Expr} {cs bufs : List (String × Nat)} {scope : List String},
    body2 cx cs bufs scope e = true → (∀ g ∈ plainCalls e, g ∈ cx.earlier) ∧ tailCalls e = [] := by
  intro e
  induction e with
  | let_ x op e ih =>
    intro cs bufs scope h
    obtain ⟨_, _, _, h'⟩ := body2_let_tail h
    have ih' := ih h'
    cases op with
    | call g is a ts =>
      simp only [body2, Bool.and_eq_true] at h
      refine ⟨fun g' hg' => ?_, by simpa [tailCalls] using ih'.2⟩
      simp only [plainCalls, List.mem_cons] at hg'
      rcases hg' with rfl | hg'
      · have h1 := h.1.1
        split at h1
        · rename_i hc
          simp only [Bool.and_eq_true, beq_iff_eq] at hc h1
          rw [hc.2]
          simpa using h1.1.1
        · simp only [callee2, callee1, Bool.and_eq_true] at h1
          simpa using h1.1.1.1.1.1
      · exact ih'.1 g' hg'
    | _ => exact ⟨by simpa [plainCalls] using ih'.1, by simpa [tailCalls] using ih'.2⟩
  | split a x y e ih =>
    intro cs bufs scope h
    simp only [body2, Bool.and_eq_true] at h
    have := ih h.2
    exact ⟨by simpa [plainCalls] using this.1, by simpa [tailCalls] using this.2⟩
  | unpack a i x e ih =>
    intro cs bufs scope h
    simp only [body2, Bool.and_eq_true] at h
    have := ih h.2
    exact ⟨by simpa [plainCalls] using this.1, by simpa [tailCalls] using this.2⟩
  | ifeq a b y n ihy ihn =>
    intro cs bufs scope h
    simp only [body2, Bool.and_eq_true] at h
    have hy := ihy h.1.2
    have hn := ihn h.2
    refine ⟨fun g hg => ?_, by simp [tailCalls, hy.2, hn.2]⟩
    simp only [plainCalls, List.mem_append] at hg
    exact hg.elim (hy.1 g) (hn.1 g)
  | ret a => intro _ _ _ _; exact ⟨by simp [plainCalls], by simp [tailCalls]⟩
  | _ => intro cs bufs scope h; simp [body2] at h

/-- **Without tail calls the weights are `Accepted2`'s.** -/
theorem openW3_eq {ext : Bool} {rw : Nat} : ∀ {e : Expr}, tailCalls e = [] →
    openW3 ext rw e = openW2 ext rw e ∧ armsW3 ext rw e = armsW2 ext rw e := by
  intro e
  induction e with
  | let_ x op e ih =>
    intro h
    have := ih (by simpa [tailCalls] using h)
    cases op <;> simp [openW3, openW2, armsW3, armsW2, this.1, this.2]
  | split a x y e ih =>
    intro h
    have := ih (by simpa [tailCalls] using h)
    simp [openW3, openW2, armsW3, armsW2, this.1, this.2]
  | unpack a i x e ih =>
    intro h
    have := ih (by simpa [tailCalls] using h)
    simp [openW3, openW2, armsW3, armsW2, this.1, this.2]
  | ifeq a b y n ihy ihn =>
    intro h
    simp [tailCalls] at h
    have hy := ihy h.1
    have hn := ihn h.2
    simp [openW3, openW2, armsW3, armsW2, hy.1, hy.2, hn.1, hn.2]
  | tail g is a ts => intro h; simp [tailCalls] at h
  | _ => intro _; simp [openW3, openW2, armsW3, armsW2]

/-- **Without tail calls no point of the walk is one.** -/
theorem litWalk2_noTail {p : Prog} : ∀ {e : Expr} {lits : List (String × LitV)}, tailCalls e = [] →
    ∀ q ∈ litWalk2 p lits e, ∀ g is a ts, q.1 ≠ .tail g is a ts := by
  intro e
  induction e with
  | let_ x op e ih =>
    intro lits h q hq g is a ts
    simp only [litWalk2, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp
    · exact ih (by simpa [tailCalls] using h) q hq g is a ts
  | split a x y e ih =>
    intro lits h q hq g is a' ts
    simp only [litWalk2, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp
    · exact ih (by simpa [tailCalls] using h) q hq g is a' ts
  | unpack a i x e ih =>
    intro lits h q hq g is a' ts
    simp only [litWalk2, List.mem_cons] at hq
    rcases hq with rfl | hq
    · simp
    · exact ih (by simpa [tailCalls] using h) q hq g is a' ts
  | ifeq a b y n ihy ihn =>
    intro lits h q hq g is a' ts
    simp [tailCalls] at h
    simp only [litWalk2, List.mem_cons, List.mem_append] at hq
    rcases hq with rfl | hq | hq
    · simp
    · exact ihy h.1 q hq g is a' ts
    · exact ihn h.2 q hq g is a' ts
  | tail g is a ts => intro _ h; simp [tailCalls] at h
  | _ => intro lits h q hq g is a' ts; simp only [litWalk2, List.mem_singleton] at hq; subst hq; simp

/-! ## Blocks -/

/-- **An `Accepted2` block** is the extern (after its loop), the loop (with
the extern), or an `Accepted2` body over blocks of `E`. -/
theorem decl2_cases {E : List String} {s : Option Ty} {x : Bool} {d : Decl} (h : decl2 E s x d = true) :
    (isPrintExt d = true ∧ d = printExtD ∧ "printL" ∈ E) ∨ (x = true ∧ d.name = "printL" ∧ d = printLoopD) ∨
    (isPrintExt d = false ∧ ¬ (x = true ∧ d.name = "printL") ∧
      ∃ cx cs bufs sc, body2 cx cs bufs sc d.body = true ∧ ∀ g ∈ cx.earlier, g ∈ E) := by
  simp only [decl2] at h
  split at h
  · rename_i hp
    simp only [Bool.and_eq_true] at h
    exact .inl ⟨hp, declIs_eq h.1, by simpa using h.2⟩
  · rename_i hp
    split at h
    · rename_i hx
      simp only [Bool.and_eq_true, beq_iff_eq] at hx
      exact .inr (.inl ⟨hx.1, hx.2, declIs_eq h⟩)
    · rename_i hx
      refine .inr (.inr ⟨by simpa using hp, by simpa using hx, ?_⟩)
      split at h
      · simp only [main2, Bool.and_eq_true] at h
        exact ⟨_, _, _, _, h.2, fun g hg => hg⟩
      · cases s with
        | none =>
          simp only [plain2, Bool.and_eq_true] at h
          exact ⟨_, _, _, _, h.2, fun g hg => hg⟩
        | some s =>
          simp only at h
          split at h
          · simp only [setup2, Bool.and_eq_true] at h
            exact ⟨_, _, _, _, h.2, fun g hg => List.mem_of_mem_erase hg⟩
          · simp only [plain2, Bool.and_eq_true] at h
            exact ⟨_, _, _, _, h.2, fun g hg => hg⟩

/-- **Each block of an `Accepted2` program is `decl2` over `E` and the
blocks before it.** -/
theorem decls2_at {s : Option Ty} {x : Bool} : ∀ {E : List String} {p : Prog}, decls2 E s x p = true →
    ∀ i (hi : i < p.length), ∃ E', decl2 E' s x p[i] = true ∧
      ∀ g ∈ E', g ∈ E ∨ ∃ j < i, ∃ hj : j < p.length, p[j].name = g
  | _, [], _, i, hi => absurd hi (by simp)
  | E, d :: ds, h, i, hi => by
    simp only [decls2, Bool.and_eq_true] at h
    cases i with
    | zero => exact ⟨E, h.1, fun g hg => .inl hg⟩
    | succ i =>
      obtain ⟨E', hd, hE⟩ := decls2_at h.2 i (by simpa using hi)
      refine ⟨E', hd, fun g hg => ?_⟩
      rcases hE g hg with hg | ⟨j, hj, hjl, he⟩
      · rcases List.mem_cons.mp hg with rfl | hg
        · exact .inr ⟨0, by omega, by simp, rfl⟩
        · exact .inl hg
      · exact .inr ⟨j + 1, by omega, by simpa using hjl, by simpa using he⟩

/-- `plain3` from `plain2`, at any tail callees. -/
theorem plain3_of_plain2 {E excl : List String} {x : Bool} (T : List String) {d : Decl}
    (h : plain2 E excl x d = true) : plain3 E excl x T d = true := by
  simp only [plain2, plain3, Bool.and_eq_true] at h ⊢
  exact ⟨h.1, Spike.Lib.LowerShape.body3_of_body2 _ T _ _ _ _ h.2⟩

/-- `decl3` from `decl2`, at any tail callees. -/
theorem decl3_of_decl2 {E : List String} {s : Option Ty} {x : Bool} (T : List String) {d : Decl}
    (h : decl2 E s x d = true) : decl3 E s x T d = true := by
  simp only [decl2] at h
  simp only [decl3]
  by_cases h1 : isPrintExt d = true
  · rwa [if_pos h1] at h ⊢
  rw [if_neg h1] at h ⊢
  by_cases h2 : (x && d.name == "printL") = true
  · rwa [if_pos h2] at h ⊢
  rw [if_neg h2] at h ⊢
  by_cases h3 : (d.name == "main") = true
  · rwa [if_pos h3] at h ⊢
  rw [if_neg h3] at h ⊢
  cases s with
  | none => exact plain3_of_plain2 T h
  | some s =>
    simp only at h ⊢
    by_cases h4 : (d.name == "rodata") = true
    · rwa [if_pos h4] at h ⊢
    rw [if_neg h4] at h ⊢
    exact plain3_of_plain2 T h

theorem decls3_of_decls2 {s : Option Ty} {x : Bool} (T : List String) :
    ∀ {E : List String} {p : Prog}, decls2 E s x p = true → decls3 E s x T p = true
  | _, [], _ => rfl
  | E, d :: ds, h => by
    simp only [decls2, Bool.and_eq_true] at h
    simp only [decls3, Bool.and_eq_true]
    exact ⟨decl3_of_decl2 T h.1, decls3_of_decls2 T h.2⟩

/-- **Bounded blocks**: `blocksOk2`'s bounds, the weights unchanged without
tail calls (`openW3_eq`). -/
theorem blocksOk3_of {p : Prog} (hb : blocksOk2 p = true) (h : decls2 [] (setupOf p) (hasPrint p) p = true) :
    blocksOk3 p = true := by
  unfold blocksOk3
  unfold blocksOk2 at hb
  refine List.all_eq_true.mpr fun d hd => ?_
  have hb' := List.all_eq_true.mp hb d hd
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  obtain ⟨E, hdE, -⟩ := decls2_at h i hi
  rcases decl2_cases hdE with ⟨hpe, -, -⟩ | ⟨hx, hn, -⟩ | ⟨-, -, cx, cs, bufs, sc, hbd, -⟩
  · simp [hpe]
  · simp [hx, hn]
  · obtain ⟨h1, h2⟩ := openW3_eq (ext := hasPrint p) (rw := (Scc.Obj.valWords p[i].retTy).getD 0)
      (body2_calls hbd).2
    rw [h1, h2]
    exact hb'

/-! ## Tail calls -/

/-- **The extern's tail-call check**: to `printL`, with its parameter layout. -/
def extTailB (q : Expr × List (String × LitV)) : Bool :=
  match q.1 with
  | .tail g _ a _ => g == "printL" && (litAt q.2 a).erase == shapeOf printLTy
  | _ => true

theorem extTail_loop : (litWalk2 [] [("a", shapeOf printLTy)] printLBody).all extTailB = true := by decide

theorem extTail_ext : (litWalk2 [] [("a", shapeOf ownSliceTy)] printBody).all extTailB = true := by decide

/-- **`printL` is found as the extern's loop.** -/
theorem find_printL {p : Prog} (hex : ∃ d ∈ p, d.name = "printL")
    (hall : ∀ d ∈ p, d.name = "printL" → d = printLoopD) : p.find? (·.name == "printL") = some printLoopD := by
  cases hf : p.find? (·.name == "printL") with
  | none =>
    obtain ⟨d, hd, hn⟩ := hex
    have := List.find?_eq_none.mp hf d hd
    simp [hn] at this
  | some d =>
    rw [hall d (List.mem_of_find?_eq_some hf) (by simpa using List.find?_some hf)]

/-- **A block named `printL` is the extern's loop** in a program with the extern. -/
theorem printL_eq {p : Prog} (h : decls2 [] (setupOf p) (hasPrint p) p = true) (hP : hasPrint p = true) :
    ∀ d ∈ p, d.name = "printL" → d = printLoopD := by
  intro d hd hn
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  obtain ⟨E, hdE, -⟩ := decls2_at h i hi
  rcases decl2_cases hdE with ⟨hpe, -, -⟩ | ⟨-, -, he⟩ | ⟨-, hx, -⟩
  · simp only [isPrintExt, Bool.and_eq_true, beq_iff_eq] at hpe
    rw [hpe.1.1.1.1] at hn
    exact absurd hn (by decide)
  · exact he
  · exact absurd ⟨hP, hn⟩ hx

/-- **Tail calls agree with the walk**: none outside the extern and its
loop, whose tail calls go to the loop with its layout. -/
theorem tailsOk3_of {p : Prog} (h : decls2 [] (setupOf p) (hasPrint p) p = true) : tailsOk3 p = true := by
  unfold tailsOk3
  refine List.all_eq_true.mpr fun d hd => List.all_eq_true.mpr fun q hq => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  obtain ⟨E, hdE, hE⟩ := decls2_at h i hi
  have hcase : (p.find? (·.name == "printL") = some printLoopD ∧ p[i].retTy = .unit ∧
      (litWalk2 p ((params2 p[i]).map (·, shapeOf p[i].argTy)) p[i].body).all extTailB = true) ∨
      tailCalls p[i].body = [] := by
    rcases decl2_cases hdE with ⟨hpe, he, hpl⟩ | ⟨hx, hn, he⟩ | ⟨-, -, cx, cs, bufs, sc, hb, -⟩
    · obtain ⟨j, -, hj, hjn⟩ := (hE _ hpl).resolve_left (by simp)
      have hfind := find_printL ⟨p[j], List.getElem_mem hj, hjn⟩
        (printL_eq h (List.any_eq_true.mpr ⟨_, hd, hpe⟩))
      rw [he]
      exact .inl ⟨hfind, rfl, extTail_ext⟩
    · have hfind := find_printL ⟨p[i], hd, hn⟩ (printL_eq h hx)
      rw [he]
      exact .inl ⟨hfind, rfl, extTail_loop⟩
    · exact .inr (body2_calls hb).2
  rcases hcase with ⟨hfind, hret, hW⟩ | hnt
  · have hq' := List.all_eq_true.mp hW q hq
    rcases q with ⟨t, lits⟩
    cases t <;> try rfl
    rename_i g is a ts
    simp only [extTailB, Bool.and_eq_true, beq_iff_eq] at hq' ⊢
    obtain ⟨rfl, h2⟩ := hq'
    refine ⟨?_, ?_⟩
    · rw [h2]
      unfold argShape
      rw [hfind]
      rfl
    · rw [hfind, hret]
      rfl
  · have hno := litWalk2_noTail (p := p) hnt q hq
    rcases q with ⟨t, lits⟩
    cases t <;> try rfl
    exact absurd rfl (hno _ _ _ _)

/-! ## Call ranks -/

/-- **The ranks after `k` rounds**, as a function of the block. -/
def rankF (p : Prog) : Nat → Decl → Nat
  | 0, _ => 0
  | k + 1, d =>
    max ((plainCalls d.body).foldl (fun a g => max a (rankIn (p.map fun d' => (d'.name, rankF p k d')) g + 1)) 0)
      ((tailCalls d.body).foldl (fun a g => max a (rankIn (p.map fun d' => (d'.name, rankF p k d')) g)) 0)

theorem rankF_succ (p : Prog) (k : Nat) (d : Decl) : rankF p (k + 1) d =
    max ((plainCalls d.body).foldl (fun a g => max a (rankIn (p.map fun d' => (d'.name, rankF p k d')) g + 1)) 0)
      ((tailCalls d.body).foldl (fun a g => max a (rankIn (p.map fun d' => (d'.name, rankF p k d')) g)) 0) := rfl

theorem ranks_iter (p : Prog) :
    ∀ n, (List.range n).foldl (fun m _ => rankStep p m) (p.map (·.name, 0)) =
      p.map fun d => (d.name, rankF p n d)
  | 0 => rfl
  | n + 1 => by
    rw [List.range_succ, List.foldl_append, ranks_iter p n]
    rfl

theorem rankIn_map {p : Prog} (hn : (p.map (·.name)).Nodup) (v : Decl → Nat) {d : Decl} (hd : d ∈ p) :
    rankIn (p.map fun d => (d.name, v d)) d.name = v d := by
  unfold rankIn
  rw [lookup_map_name hn hd]
  rfl

theorem foldl_max_congr {l : List String} {f g : String → Nat} (h : ∀ x ∈ l, f x = g x) :
    ∀ b, l.foldl (fun a x => max a (f x)) b = l.foldl (fun a x => max a (g x)) b := by
  induction l with
  | nil => intro b; rfl
  | cons y l ih =>
    intro b
    simp only [List.foldl_cons]
    rw [h y (by simp)]
    exact ih (fun x hx => h x (by simp [hx])) _

/-- **The ranks settle by position**: when every callee of the `i`th block
is declared before it, or the block only tail-calls itself and calls
nothing, its rank is the same from round `i` on. -/
theorem rankF_stable {p : Prog} (hn : (p.map (·.name)).Nodup)
    (H : ∀ i (hi : i < p.length), (plainCalls p[i].body = [] ∧ ∀ g ∈ tailCalls p[i].body, g = p[i].name) ∨
      ∀ g ∈ plainCalls p[i].body ++ tailCalls p[i].body, ∃ j < i, ∃ hj : j < p.length, p[j].name = g) :
    ∀ i (hi : i < p.length) k, i ≤ k → rankF p (k + 1) p[i] = rankF p k p[i] := by
  intro i
  induction i using Nat.strongRecOn with
  | _ i ih =>
  intro hi k hk
  rcases H i hi with ⟨hpl, htl⟩ | hc
  · have h0 : ∀ k, rankF p k p[i] = 0 := by
      intro k
      induction k with
      | zero => rfl
      | succ k ihk =>
        have hz : ∀ l : List String, (∀ g ∈ l, g = p[i].name) →
            l.foldl (fun a g => max a (rankIn (p.map fun d' => (d'.name, rankF p k d')) g)) 0 = 0 := by
          intro l hl
          induction l with
          | nil => rfl
          | cons g l ihl =>
            rw [List.foldl_cons, hl g (by simp), rankIn_map hn _ (List.getElem_mem hi), ihk, Nat.max_self]
            exact ihl fun g' hg' => hl g' (by simp [hg'])
        rw [rankF_succ, hpl, hz _ htl]
        rfl
    rw [h0, h0]
  · rcases k with _ | k
    · have hi0 : i = 0 := by omega
      have hnil : ∀ g, g ∈ plainCalls p[i].body ++ tailCalls p[i].body → False := fun g hg => by
        obtain ⟨j, hj, -⟩ := hc g hg
        omega
      have hpl : plainCalls p[i].body = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun g hg => hnil g (List.mem_append_left _ hg)
      have htl : tailCalls p[i].body = [] :=
        List.eq_nil_iff_forall_not_mem.mpr fun g hg => hnil g (List.mem_append_right _ hg)
      rw [rankF_succ, hpl, htl]
      rfl
    · have he : ∀ g ∈ plainCalls p[i].body ++ tailCalls p[i].body,
          rankIn (p.map fun d' => (d'.name, rankF p (k + 1) d')) g =
            rankIn (p.map fun d' => (d'.name, rankF p k d')) g := by
        intro g hg
        obtain ⟨j, hj, hjl, rfl⟩ := hc g hg
        rw [rankIn_map hn _ (List.getElem_mem hjl), rankIn_map hn _ (List.getElem_mem hjl)]
        exact ih j hj hjl k (by omega)
      rw [rankF_succ p (k + 1), rankF_succ p k]
      congr 1
      · exact foldl_max_congr (f := fun g => rankIn (p.map fun d' => (d'.name, rankF p (k + 1) d')) g + 1)
          (g := fun g => rankIn (p.map fun d' => (d'.name, rankF p k d')) g + 1)
          (fun g hg => by rw [he g (List.mem_append_left _ hg)]) 0
      · exact foldl_max_congr (fun g hg => he g (List.mem_append_right _ hg)) 0

/-- **The ranks are finite** (`rankOk3`) when every callee is declared
earlier, or the block only tail-calls itself and calls nothing. -/
theorem rankOk3_of_before {p : Prog} (hn : (p.map (·.name)).Nodup)
    (H : ∀ i (hi : i < p.length), (plainCalls p[i].body = [] ∧ ∀ g ∈ tailCalls p[i].body, g = p[i].name) ∨
      ∀ g ∈ plainCalls p[i].body ++ tailCalls p[i].body, ∃ j < i, ∃ hj : j < p.length, p[j].name = g) :
    rankOk3 p = true := by
  have hr : ranks p = p.map fun d => (d.name, rankF p (p.length + 1) d) := by
    unfold ranks
    rw [ranks_iter]
  unfold rankOk3
  rw [hr, show rankStep p (p.map fun d => (d.name, rankF p (p.length + 1) d)) =
    p.map (fun d => (d.name, rankF p (p.length + 1 + 1) d)) from rfl, beq_iff_eq]
  refine List.map_congr_left fun d hd => ?_
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  rw [rankF_stable hn H i hi (p.length + 1) (by omega)]

/-- **An `Accepted2` program's callees come first**: the extern's loop
tail-calls only itself; every other callee is declared earlier. -/
theorem callsBefore_of_decls2 {p : Prog} (h : decls2 [] (setupOf p) (hasPrint p) p = true) :
    ∀ i (hi : i < p.length), (plainCalls p[i].body = [] ∧ ∀ g ∈ tailCalls p[i].body, g = p[i].name) ∨
      ∀ g ∈ plainCalls p[i].body ++ tailCalls p[i].body, ∃ j < i, ∃ hj : j < p.length, p[j].name = g := by
  intro i hi
  obtain ⟨E, hd, hE⟩ := decls2_at h i hi
  have hE' : ∀ g ∈ E, ∃ j < i, ∃ hj : j < p.length, p[j].name = g :=
    fun g hg => (hE g hg).resolve_left (by simp)
  rcases decl2_cases hd with ⟨-, he, hpl⟩ | ⟨-, -, he⟩ | ⟨-, -, cx, cs, bufs, sc, hb, hcx⟩
  · right
    rw [he]
    intro g hg
    rw [show plainCalls printExtD.body ++ tailCalls printExtD.body = ["printL"] from rfl, List.mem_singleton] at hg
    subst hg
    exact hE' _ hpl
  · left
    rw [he]
    refine ⟨rfl, fun g hg => ?_⟩
    rw [show tailCalls printLoopD.body = ["printL", "printL"] from rfl] at hg
    simp only [List.mem_cons, List.not_mem_nil, or_false, or_self] at hg
    exact hg
  · right
    have hc := body2_calls hb
    intro g hg
    rw [List.mem_append, hc.2] at hg
    exact hE' g (hcx g (hc.1 g (hg.resolve_right (by simp))))

/-! ## The fragment -/

/-- **`Accepted2` programs are `Accepted3a` programs.** -/
theorem accepted3a_of_accepted2 {p : Prog} (h : Accepted2 p = true) : Accepted3a p = true := by
  simp only [Accepted2, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hb, hn⟩, hm⟩, hds⟩, hsp⟩, hic⟩, hlay⟩, href⟩, hcalls⟩, hcnt⟩, hsa⟩ := h
  have hn' : (p.map (·.name)).Nodup := by simpa using hn
  simp only [Accepted3a, Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨blocksOk3_of hb hds, hn⟩, hm⟩, decls3_of_decls2 _ hds⟩, hsp⟩, hic⟩, hlay⟩, href⟩, hcalls⟩,
    tailsOk3_of hds⟩, hcnt⟩, hsa⟩, rankOk3_of_before hn' (callsBefore_of_decls2 hds)⟩

end Spike.Lib.LowerNode

-- No axioms beyond Lean's.

/-- info: 'Spike.Lib.LowerNode.accepted3a_of_accepted2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms Spike.Lib.LowerNode.accepted3a_of_accepted2
