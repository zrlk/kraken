/-
**An `Accepted3a` program's user functions are user segments with tail
calls** (x86-64; the twin of `Spike/Lib/LowerX64/G1TgUser.lean`): scc's code
for each user function of an `Accepted3a` program (`funcs2`) is a
`UserPart3` whose tail targets are the user names of the program's ordinary
blocks (`plainNames`).

- `tails_of_tailOf3`: a tail call at a point of a `body3` body is to one of
  its context's tail names;
- `usrN_user`, `user_not_abLabs`: a user name is `UsrN`, none of the write
  abort's;
- `funcs3_c2`: a user function's name, blocks, branches and tail calls;
- `emitFunc_second`: a function's name is followed by its `push`;
- `userPart3_of`: a user function's directives form a `UserPart3`.
-/
import Spike.Lib.LowerX64.G1TgUser
import Spike.Lib.LowerX64.G1TgTgt3
import Spike.Lib.LowerShapeC2Tails
import Spike.Lib.Src.G1Facts3

namespace Spike.Lib.LowerX64

open Kraken
open Scc.Emit.X64
open CoreLang CoreTerm
open Spike.Lib.LowerShape (BlockC2 termTgts func2_brClosed lowerC2_brClosed lowerC2_resC2)
open Spike.Lib.LowerNode (Pairwise2 LowC2 compiled2 funcs2 TailOf)
open Spike.Lib.X64.AllocG (abLabs)
open Scc.Lower (Cx3 body3 plainNames Accepted3a)

/-- **A tail call at a point of a `body3` body is to one of its context's
tail names.** -/
theorem tails_of_tailOf3 {cx : Cx3} {g : String} {is : List String} {a : At} {ts : List Ty} :
    ∀ {e : Expr}, TailOf (.tail g is a ts) e →
      ∀ {cs bufs : List (String × Nat)} {scope : List String}, body3 cx cs bufs scope e = true → g ∈ cx.tails := by
  intro e h
  induction h with
  | refl =>
    intro _ _ _ hb
    simp only [body3, Bool.and_eq_true, List.contains_iff_mem] at hb
    exact hb.1.1.1
  | let_ x op _ ih =>
    intro cs bufs scope hb
    cases op with
    | newBuf n τ =>
      simp only [body3, Bool.and_eq_true] at hb
      have h2 := hb.2
      split at h2
      · simp only [Bool.and_eq_true] at h2; exact ih h2.2
      · cases h2
    | xchgAt b i v =>
      cases b <;> cases i <;> simp only [body3, Bool.and_eq_true, Bool.false_eq_true] at hb
      exact ih hb.2
    | call g' is' a' ts' =>
      simp only [body3, Bool.and_eq_true] at hb
      exact ih hb.2
    | _ =>
      first
        | (simp only [body3, Bool.and_eq_true] at hb; exact ih hb.2)
        | (simp [body3] at hb)
  | split a x y _ ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    exact ih hb.2
  | unpack a i x _ ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    exact ih hb.2
  | yes a b no _ ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    exact ih hb.1.2
  | no a b yes _ ih =>
    intro cs bufs scope hb
    simp only [body3, Bool.and_eq_true] at hb
    exact ih hb.2
  | _ => intro cs bufs scope hb; simp [body3] at hb

/-- **A user name is `UsrN`**: it starts `wc_`. -/
theorem usrN_user (g : String) : UsrN (Scc.Lower.Names.user g) := by
  show (Scc.Lower.Names.user g).toList.take 3 = "wc_".toList
  unfold Scc.Lower.Names.user
  rw [String.toList_append, List.take_append_of_le_length (by decide)]
  decide

/-- No label of `abLabs` starts `wc_`. -/
theorem abLabs_take3 : abLabs.all (fun a => a.toList.take 3 != "wc_".toList) = true := by decide

/-- **A user name is none of the write abort's labels.** -/
theorem usrN_not_abLabs {T : String} (h : UsrN T) : T ∉ abLabs := by
  intro hm
  have := List.all_eq_true.mp abLabs_take3 _ hm
  unfold UsrN at h
  rw [h] at this
  simp at this

/-- **A user function of an `Accepted3a` program**: a user name, every
block of `lowerC2`'s shape, every branch to one of its blocks, every tail
call to the user name of an ordinary block. -/
theorem funcs3_c2 {p : Prog} (hp : Accepted3a p = true) {obj : Scc.ObjLayout}
    {ws : List Spike.Lib.LowerNode.Low2}
    (hws : Pairwise2 (LowC2 p obj) (compiled2 p) ws) {f : Scc.IR.Func} (hf : f ∈ funcs2 p ws) :
    (∃ g, f.name = Scc.Lower.Names.user g) ∧ (∀ b ∈ f.blocks, BlockC2 b) ∧
      (∀ b ∈ f.blocks, ∀ L ∈ termTgts b.term, ∃ b' ∈ f.blocks, b'.label = L) ∧
      ∀ b ∈ f.blocks, ∀ g ws, b.term = .tail g ws → g ∈ (plainNames p).map Scc.Lower.Names.user := by
  unfold funcs2 at hf
  rw [← List.map_uncurry_zip_eq_zipWith, List.mem_map] at hf
  obtain ⟨⟨d, w⟩, hdw, rfl⟩ := hf
  simp only [Function.uncurry]
  obtain ⟨-, -, hlow⟩ := hws.2 _ hdw
  have hres := lowerC2_resC2 _ _ _ _ _ _ _ hlow
  have hbr := lowerC2_brClosed _ _ _ _ _ _ _ hlow
  obtain ⟨cx, hb, -, -, -, htl⟩ := Spike.Lib.LowerNode.body3_of_compiled3 hp (List.of_mem_zip hdw).1
  have hnt := Spike.Lib.LowerShape.lowerC2_tails _ _ _ _ _ _ _ hlow (· ∈ plainNames p)
    (fun f' _ _ _ ht => htl ▸ tails_of_tailOf3 ht hb)
  have hQ : ∀ g, (∃ f', g = Scc.Lower.Names.user f' ∧ f' ∈ plainNames p) →
      g ∈ (plainNames p).map Scc.Lower.Names.user := by
    rintro g ⟨f', rfl, hf'⟩
    exact List.mem_map.mpr ⟨f', hf', rfl⟩
  refine ⟨⟨_, rfl⟩, fun b hb => ?_, func2_brClosed hbr, fun b hb g ws e => ?_⟩
  · simp only [Spike.Lib.LowerShape.func2, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact ⟨hres.1, hres.2.1⟩
    · exact hres.2.2 b hb
  · simp only [Spike.Lib.LowerShape.func2, List.mem_cons] at hb
    rcases hb with rfl | hb
    · exact hQ g (hnt.1 g ws e)
    · exact hQ g (hnt.2 b hb g ws e)

/-- **A function's name is followed by its `push`**: `emitFunc`'s
directives from an empty output end with the name's label then a
non-label. -/
theorem emitFunc_second {a g ar} {f : Scc.IR.Func} {s s' : S} {u : Unit}
    (h : emitFunc a g ar f s = .ok (u, s')) (hs : dOf s.out = []) :
    ∃ c d, dOf s'.out = c ++ [d, .label f.name] ∧ nLab d = true := by
  unfold emitFunc at h
  split at h
  · obtain ⟨_, _, h1, -⟩ := bind_inv_E h
    cases h1
  · obtain ⟨_, s1, h1, h⟩ := bind_inv_E h
    obtain ⟨_, s2, h2, h⟩ := bind_inv_E h
    obtain ⟨_, s3, h3, h⟩ := bind_inv_E h
    obtain ⟨_, s4, h4, h⟩ := bind_inv_E h
    obtain ⟨_, s5, c, h5, hc⟩ := PreP.out_bind (P := textN) (fun _ => by repeat prep_fn_step) h
    cases h1; cases h2; cases h3; cases h4; cases h5
    refine ⟨dOf c, i64 (.push (or_ .rbp)), ?_, rfl⟩
    · rw [hc]
      simp only [dOf, List.filterMap_append, List.filterMap_cons] at hs ⊢
      rw [hs]

/-- **A user function's directives form a `UserPart3`**, from its blocks'
shape and its direct jumps' targets. -/
theorem userPart3_of {P : Scc.IR.Program} {areas} {f : Scc.IR.Func} {n : Nat} {r}
    (h : emitFuncAt P areas f n = .ok r) {g : String} (hname : f.name = Scc.Lower.Names.user g)
    (hblk : ∀ b ∈ f.blocks, BlockC2 b) (Ns : List Label)
    (htg : ∀ d ∈ dOf r.1, ∀ T, dirTgt d = some T → T ∉ abLabs ∧
      ((WcL T ∧ Directive.label T ∈ dOf r.1) ∨ (UsrN T ∧ T ∈ Ns))) :
    UserPart3 Ns (dOf r.1) := by
  obtain ⟨P', hP, hlf, hlast⟩ := emitFuncAt_lf h hblk
  have hnw : ¬ WcL f.name := by rw [hname]; exact not_wcL_user g
  have hhead : ∃ d, P'.head? = some d ∧ nLab d = true := by
    unfold emitFuncAt at h
    cases hr : (emitFunc P.abortFn P.growth areas f).run {} with
    | error e => rw [hr] at h; cases h
    | ok v =>
      obtain ⟨⟨⟩, s⟩ := v
      rw [hr] at h
      cases h
      have h' : emitFunc P.abortFn P.growth areas f {} = .ok ((), s) := hr
      obtain ⟨c, d, hc, hd⟩ := emitFunc_second h' rfl
      have hrev : dOf s.out.reverse = (dOf s.out).reverse := by
        simp only [dOf, List.filterMap_reverse]
      rw [hrev, hc] at hP
      simp only [List.reverse_append, List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.cons.injEq] at hP
      exact ⟨d, by rw [← hP.2]; rfl, hd⟩
  refine ⟨f.name, P', hP, hnw, hname ▸ usrN_user g, hlf, hhead, hlast, fun d hd T hT => ?_⟩
  obtain ⟨hab, ⟨hw, hm⟩ | hN⟩ := htg d (by rw [hP]; exact List.mem_cons_of_mem _ hd) T hT
  · refine ⟨hab, .inl ⟨hw, ?_⟩⟩
    rw [hP] at hm
    rcases List.mem_cons.mp hm with e | hm
    · cases e
      exact absurd hw hnw
    · exact hm
  · exact ⟨hab, .inr hN⟩

/-- info: 'Spike.Lib.LowerX64.userPart3_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms userPart3_of

end Spike.Lib.LowerX64
