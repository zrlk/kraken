import WeakCore.S4Base
/-! An env-level loop coherence survives every non-call `let` step, read off `th.env` alone. -/
namespace TermSound
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv

/-- a word list holding exactly the number `n`. -/
def NumW (ws : List Word) (n : Nat) : Prop := ws.map (·.val) = [.num n]

/-- **Env-level loop coherence**: `dec`, `tup` and `vs` facts stated on the runtime env's words. -/
def LoopCohE (d : Decl) (B j : Nat) (qc : Pos) (env : Env) (vs : List (String × Pos))
    (dec : List (String × String)) (tup : List (String × List (Option Pos) × List String)) : Prop :=
  (∀ x k, (dec.find? (·.1 == x)).map (·.2) = some k → ∃ rk wk rx wx, lookupE env k = some (rk, wk) ∧
    lookupE env x = some (rx, wx) ∧ wx.length = 1 ∧ ∀ n, NumW wx n → ∃ m, NumW wk m ∧ n = m - 1) ∧
  (∀ x e, tup.find? (·.1 == x) = some e → ∀ a b, e.2.2 = [a, b] → ∃ rx wx ra wa rb wb,
    lookupE env x = some (rx, wx) ∧ lookupE env a = some (ra, wa) ∧ lookupE env b = some (rb, wb) ∧ rx = .prod ra rb ∧ wx = wa ++ wb ∧
    (shp ra).wc = some wa.length) ∧
  (∀ k q, argPosOf vs k = some q → ∃ rk wk, lookupE env k = some (rk, wk) ∧ ∀ q' w n, q ++ q' = qc →
    tyAt d.argTy qc = some (.intS (.var (d.idx.length - 1 - j))) → wordsAt (shp rk) wk q' = some w →
    NumW w n → n ≤ B)

/-- the names a `LoopCohE` reads. -/
def cohNames (vs : List (String × Pos)) (dec : List (String × String))
    (tup : List (String × List (Option Pos) × List String)) : List String :=
  vs.map (·.1) ++ dec.map (·.1) ++ dec.map (·.2) ++ tup.map (·.1) ++ tup.flatMap (·.2.2)

theorem lookupE_cons_ne {x k : String} {t : Ty} {ws : List Word} {env : Env} (h : x ≠ k) :
    lookupE ((x, t, ws) :: env) k = lookupE env k := by
  have h2 : (x == k) = false := by simpa using h
  simp [lookupE, List.find?, h2]

/-- **Checkpoint 1**: binding a name the coherence does not read keeps it. -/
theorem loopCohE_cons {d : Decl} {B j : Nat} {qc : Pos} {env : Env} {vs dec tup} {x : String} {t : Ty} {ws : List Word}
    (hfr : x ∉ cohNames vs dec tup) (h : LoopCohE d B j qc env vs dec tup) :
    LoopCohE d B j qc ((x, t, ws) :: env) vs dec tup := by
  have ne : ∀ k, k ∈ cohNames vs dec tup → x ≠ k := fun k hk he => hfr (he ▸ hk)
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun y k hk => ?_, fun y e he a b hab => ?_, fun k q hq => ?_⟩
  · obtain ⟨⟨y', k'⟩, hf, rfl⟩ := Option.map_eq_some_iff.1 hk
    have hy : y' = y := by simpa using List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    obtain ⟨rk, wk, rx, wx, a1, a3, a4⟩ := h1 y k' hk
    refine ⟨rk, wk, rx, wx, ?_, ?_, a4⟩
    · rw [lookupE_cons_ne (ne _ (by simp only [cohNames, List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inr ⟨_, hm, rfl⟩))))]; exact a1
    · rw [lookupE_cons_ne (ne _ (by simp only [cohNames, List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inl (Or.inr ⟨_, hm, hy⟩)))))]; exact a3
  · have hy : e.1 = y := by simpa using List.find?_some he
    have hm := List.mem_of_find?_eq_some he
    obtain ⟨rx, wx, ra, wa, rb, wb, a1, a2, a3, a4⟩ := h2 y e he a b hab
    have hT : ∀ z ∈ e.2.2, x ≠ z := fun z hz =>
      ne _ (by simp only [cohNames, List.mem_append, List.mem_flatMap]; exact Or.inr ⟨e, hm, hz⟩)
    refine ⟨rx, wx, ra, wa, rb, wb, ?_, ?_, ?_, a4⟩
    · rw [lookupE_cons_ne (ne _ (by simp only [cohNames, List.mem_append, List.mem_map]; exact Or.inl (Or.inr ⟨e, hm, hy⟩)))]; exact a1
    · rw [lookupE_cons_ne (hT a (by simp [hab]))]; exact a2
    · rw [lookupE_cons_ne (hT b (by simp [hab]))]; exact a3
  · obtain ⟨e, hf, -⟩ := Option.map_eq_some_iff.1 hq
    have hy : e.1 = k := by simpa using List.find?_some hf
    have hm := List.mem_of_find?_eq_some hf
    rw [lookupE_cons_ne (ne _ (by simp only [cohNames, List.mem_append, List.mem_map]; exact Or.inl (Or.inl (Or.inl (Or.inl ⟨e, hm, hy⟩)))))]
    exact h3 k q hq

/-- **Checkpoint 2**: every non-call `let` step — loads, stores, fences, xchg, fetch, borrow, … — only conses onto `th.env`. -/
theorem tstep_let_env {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {x : String} {op : Op} {e : Expr}
    (hterm : th.term = .let_ x op e) (hc : ∀ f is a ts, op ≠ .call f is a ts) (hcc : ∀ f a, op ≠ .callc f a) :
    ∀ r ∈ tstep g mem pairs th, r.2.2.term = e ∧ ∃ t ws, r.2.2.env = (x, t, ws) :: th.env := by
  intro r hr
  cases op <;> first
    | exact absurd rfl (hc _ _ _ _) | exact absurd rfl (hcc _ _)
    | (simp only [tstep, hterm, List.mem_map] at hr
       obtain ⟨⟨s', t, ws⟩, -, rfl⟩ := hr
       first | exact ⟨rfl, t, ws, rfl⟩ | (split <;> exact ⟨rfl, t, ws, rfl⟩))

/-- **Checkpoint 3**: so, beside the base layer's `ThInvRE` output, the env coherence survives any non-call `let` (fresh `x`). -/
theorem loopCohE_let {g : G} {mem : WeakMem.Memory} {pairs : List WeakMem.Ts} {th : TTh} {x : String} {op : Op} {e : Expr}
    {d : Decl} {B j : Nat} {qc : Pos} {vs dec tup} (hterm : th.term = .let_ x op e) (hc : ∀ f is a ts, op ≠ .call f is a ts)
    (hcc : ∀ f a, op ≠ .callc f a) (hfr : x ∉ cohNames vs dec tup) (h : LoopCohE d B j qc th.env vs dec tup) :
    ∀ r ∈ tstep g mem pairs th, LoopCohE d B j qc r.2.2.env vs dec tup := by
  intro r hr
  obtain ⟨-, t, ws, he⟩ := tstep_let_env hterm hc hcc r hr
  rw [he]; exact loopCohE_cons hfr h


end TermSound

#print axioms TermSound.loopCohE_let
#print axioms TermSound.tstep_let_env
