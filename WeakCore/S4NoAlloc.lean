import WeakCore.S4Fuel
import WeakCore.TermNallocF
import WeakCore.S4OwnSteps
/-! No allocation: under the arm rule (a `restrictedCoreOK` conjunct: a variable bound by `inl`/`inr`/`case`
has only `armOK` table entries), a thread inside a restricted invocation never allocates: every own thread step keeps
the allocation count `nalloc`.  `inl`/`inr`/`case` ARE admitted; the run-time type built is not boxed because it agrees
(up to `cs`) with an `armOK` checker type, and `armOK` holds for every instance (`RSkel.armOK_close`). -/
namespace S4NoAlloc
open CoreLang CoreTerm CoreTyping TermRun TermSound RCoarse RSkel S4Fuel TermNallocF

/-- The table entry of a `let`-bound variable whose op binds it with `Cx.bind`: the run-time type agrees with it. -/
theorem let_tbl {p : Prog} {g : G} {tbl : Tbl} {σs : List Ty} {env : Env} {x : String} {op : Op} {e : Expr}
    {s s' : TermRun.St} {t : Ty} {ws : List Word} (hP : ProgT p) (hg : g.p = p) (hSt : RSkel.St p tbl σs (.let_ x op e) env)
    (hna : opAllocates op = false) (hb : ∀ cx cx1, OpT p cx x op cx1 → ∃ (c1 : Cx) (T : Ty), c1.bind x T = .ok cx1)
    (hm : (s', t, ws) ∈ evalOp g env σs s op) : ∃ T, (x, T) ∈ tbl ∧ cs t = cs (close σs T) := by
  obtain ⟨cx, l, hc, hl, hS, -, hK, -⟩ := hSt
  simp only [checkBinders, bind_ok_iff] at hc
  obtain ⟨cx1, h1, l1, -, hl1⟩ := hc
  have hT := checkOp_sound p cx x op cx1 h1
  obtain ⟨c0, -, hnv, -, hr⟩ := op_res hT hS hK hP hg hna hm
  obtain ⟨c1, T1, hbd⟩ := hb cx cx1 hT
  have hv1 := (bind_inv hbd).1
  rcases hr with ⟨T, hv, -, hcs⟩ | ⟨tn, -, hv, -, -⟩
  · refine ⟨T, hl _ ?_, hcs⟩
    have hl2 : l = bindersOf cx1 x ++ l1 := by simpa [pure, Except.pure] using hl1.symm
    rw [hl2]
    simp [bindersOf, hv]
  · have : (x, T1, true) ∈ c0.vars := by rw [← hv, hv1]; simp
    exact absurd rfl (hnv _ _ _ this)

theorem inl_bind {p : Prog} {x : String} {τ : Ty} {a : At} :
    ∀ cx cx1, OpT p cx x (.inl τ a) cx1 → ∃ (c1 : Cx) (T : Ty), c1.bind x T = .ok cx1 := by
  intro cx cx1 hT; cases hT; exact ⟨_, _, by assumption⟩

theorem inr_bind {p : Prog} {x : String} {τ : Ty} {a : At} :
    ∀ cx cx1, OpT p cx x (.inr τ a) cx1 → ∃ (c1 : Cx) (T : Ty), c1.bind x T = .ok cx1 := by
  intro cx cx1 hT; cases hT; exact ⟨_, _, by assumption⟩

/-- `injM` into a type that is not boxed allocates nothing. -/
theorem injM_nalloc {g : G} {s : TermRun.St} {ty : Ty} {j : Nat} {pw : List Word} {r : TermRun.St × List Word}
    (h : r ∈ injM g s ty j pw) (hb : isBoxed ty = false) : r.1.nalloc = s.nalloc := by
  unfold injM at h
  rw [hb] at h
  simp only [Bool.false_eq_true, ↓reduceIte, ol, Option.mem_toList, Option.map_eq_some_iff] at h
  obtain ⟨_, -, rfl⟩ := h
  rfl

theorem evalOp_sum_nalloc {g : G} {env : Env} {σs : List Ty} {s s' : TermRun.St} {op : Op} {t : Ty} {ws : List Word}
    (h : (s', t, ws) ∈ evalOp g env σs s op) (hop : (∃ τ a, op = .inl τ a) ∨ (∃ τ a, op = .inr τ a))
    (hb : isBoxed t = false) : s'.nalloc = s.nalloc := by
  rcases hop with ⟨τ, a, rfl⟩ | ⟨τ, a, rfl⟩ <;>
  · simp only [evalOp] at h
    split at h
    · simp only [List.mem_flatMap, List.mem_map] at h
      obtain ⟨⟨s1, j, pw⟩, h1, ⟨s2, q⟩, h2, he⟩ := h
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl, rfl⟩ := he
      exact (injM_nalloc h2 hb).trans (projM_nallocF h1)
    · simp at h

/-- The arms of a scrutinee: both are table entries of the `case` binders, and agree with the run-time arms. -/
theorem case_arms {p : Prog} {tbl : Tbl} {σs : List Ty} {env : Env} {a : At} {x y : String} {e₁ e₂ : Expr}
    {u w : Ty} {ws : List Word} (hSt : RSkel.St p tbl σs (.case a x e₁ y e₂) env)
    (hea : evalAt env a = some (.sum u w, ws)) (hx : entriesOK tbl x = true) (hy : entriesOK tbl y = true) :
    isBoxed u = false ∧ isBoxed w = false := by
  obtain ⟨cx, l, hc, hl, hS, -⟩ := hSt
  simp only [checkBinders, bind_ok_iff] at hc
  obtain ⟨⟨T, c1⟩, hu, hc⟩ := hc
  obtain ⟨rt, ws1, hev, hcs⟩ := use_ag hS hu
  rw [hea] at hev
  cases hev
  dsimp only at hc
  split at hc
  · rename_i U V
    simp only [bind_ok_iff] at hc
    obtain ⟨cx2, -, l1, -, cx3, -, l2, -, hl2⟩ := hc
    have hl3 : l = (x, U) :: l1 ++ (y, V) :: l2 := by simpa [pure, Except.pure] using hl2.symm
    have hxU : (x, U) ∈ tbl := hl _ (by rw [hl3]; simp)
    have hyV : (y, V) ∈ tbl := hl _ (by rw [hl3]; simp)
    obtain ⟨ra, rb, he, hua, hwb⟩ := cs_sum_sum (show cs (Ty.sum u w) = cs (.sum (close σs U) (close σs V)) from hcs)
    cases he
    exact ⟨notBoxed_of_cs (entriesOK_mem hx hxU) hua, notBoxed_of_cs (entriesOK_mem hy hyV) hwb⟩
  · simp at hc

/-- **No allocation, step level.** Every `tstep` successor of a thread in a restricted segment keeps `nalloc`. -/
theorem seg_tstep_nalloc {p : Prog} {d : Decl} {c : Nat} {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts}
    {th : TTh} (hP : ProgT p) (hg : g.p = p) (hS : Seg p d c th.σs th.term th.env) :
    ∀ r ∈ tstep g mem pairs th, r.2.2.nalloc = th.nalloc := by
  intro r h
  have hcore := hS.2.1
  have hSt := hS.2.2.2.2.1
  generalize ht : th.term = t at hcore hSt
  cases t with
  | let_ x op e =>
      cases op with
      | new a T => simp [restrictedCoreOK, opAllocates] at hcore
      | newBuf n τ => simp [restrictedCoreOK, opAllocates] at hcore
      | devNew hd l τ => simp [restrictedCoreOK, opAllocates] at hcore
      | inl τ a =>
          have hx : entriesOK (declTbl p d) x = true := by simp [restrictedCoreOK] at hcore; exact hcore.1.2
          simp only [tstep, ht, List.mem_map] at h
          obtain ⟨⟨s', t, ws⟩, hy, rfl⟩ := h
          obtain ⟨T, hT, hcs⟩ := let_tbl hP hg hSt rfl inl_bind hy
          exact evalOp_sum_nalloc hy (.inl ⟨_, _, rfl⟩) (notBoxed_of_cs (entriesOK_mem hx hT) hcs)
      | inr τ a =>
          have hx : entriesOK (declTbl p d) x = true := by simp [restrictedCoreOK] at hcore; exact hcore.1.2
          simp only [tstep, ht, List.mem_map] at h
          obtain ⟨⟨s', t, ws⟩, hy, rfl⟩ := h
          obtain ⟨T, hT, hcs⟩ := let_tbl hP hg hSt rfl inr_bind hy
          exact evalOp_sum_nalloc hy (.inr ⟨_, _, rfl⟩) (notBoxed_of_cs (entriesOK_mem hx hT) hcs)
      | _ => exact tstep_nallocEq h (by rw [ht]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp)
  | case a x e₁ y e₂ =>
      have hxy : entriesOK (declTbl p d) x = true ∧ entriesOK (declTbl p d) y = true := by
        simp [restrictedCoreOK] at hcore; exact hcore.1.1
      simp only [tstep, ht] at h
      split at h
      · rename_i u w ws hea
        obtain ⟨hbu, hbw⟩ := case_arms hSt hea hxy.1 hxy.2
        obtain ⟨⟨s1, j, pw⟩, h1, h2⟩ := List.mem_flatMap.1 h
        rcases Nat.lt_or_ge j (armsOf u).length with hj | hj
        · simp only [hj, ↓reduceIte, List.mem_map] at h2
          obtain ⟨⟨s2, q⟩, h3, rfl⟩ := h2
          exact (injM_nalloc h3 hbu).trans (projM_nallocF h1)
        · simp only [Nat.not_lt.2 hj, ↓reduceIte, List.mem_map] at h2
          obtain ⟨⟨s2, q⟩, h3, rfl⟩ := h2
          exact (injM_nalloc h3 hbw).trans (projM_nallocF h1)
      · simp at h
  | _ => exact tstep_nallocEq h (by rw [ht]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intros <;> simp)

/-- **No allocation, extern steps.** A thread in a restricted segment is never at `current()`. -/
theorem seg_not_current {p : Prog} {d : Decl} {c : Nat} {σs : List Ty} {e : Expr} {env : Env}
    (hS : Seg p d c σs e env) : ∀ x a e', e ≠ .let_ x (.ext .current a) e' := by
  rintro x a e' rfl
  have h := hS.2.1
  simp [restrictedCoreOK] at h

open TermSpawnStep TermExtStep TermLiveMach TermLiveL3 TermLiveCert TermMain S4Run in
/-- **No allocation, machine level.** An own move of thread `i` (thread step, spawn or extern) from a state where `i`
is inside a restricted segment keeps `i`'s `nalloc`. -/
theorem own_move_nalloc {p : Prog} {k : Promises.Knobs} {arch : WeakMem.Arch} {c c' : Cfg} {i : Nat} {th : TTh}
    {d : Decl} {cc : Nat} (hP : ProgT p) (hth : c.ths[i]? = some th) (hS : Seg p d cc th.σs th.term th.env)
    (hm : mstepE p k arch c (i, .thr) c') : ∃ th', c'.ths[i]? = some th' ∧ th'.nalloc = th.nalloc := by
  have hcore := hS.2.1
  rcases hm with ⟨h1, -⟩ | (⟨x, f, a, T, ts, e, th0, rt, ws, h1, h2, -⟩ | ⟨x, f, is, a, T, ts, e, th0, d0, rt, ws, h1, h2, -⟩) |
      ⟨x, nn, a, e, th0, rt, ws, rs, h1, h2, -, -, -, -, -, rfl⟩
  · obtain ⟨rr, hrr, -, hget⟩ := TermLiveRel.threadSteps_rec hth h1
    exact ⟨rr.2.2, hget, seg_tstep_nalloc hP rfl hS rr hrr⟩
  all_goals rw [hth] at h1; cases h1; rw [h2] at hcore
  · simp [restrictedCoreOK, opAllocates] at hcore
  · simp [restrictedCoreOK, opAllocates] at hcore
  have hcur : nn ≠ .current := by rintro rfl; simp [restrictedCoreOK] at hcore
  rcases wake_get (extCfg c i th x nn e ws rs) i (relView th.vs) nn ws i with hw | ⟨th1, u, hw1, hw2⟩
  · rw [extCfg_ths_self hth x nn e ws rs hcur] at hw
    exact ⟨_, hw, rfl⟩
  · rw [extCfg_ths_self hth x nn e ws rs hcur] at hw1
    cases hw1
    exact ⟨_, hw2, rfl⟩

end S4NoAlloc

#print axioms S4NoAlloc.let_tbl
#print axioms S4NoAlloc.evalOp_sum_nalloc
#print axioms S4NoAlloc.case_arms
#print axioms S4NoAlloc.seg_tstep_nalloc
#print axioms S4NoAlloc.own_move_nalloc
