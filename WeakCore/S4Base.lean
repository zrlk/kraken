import WeakCore.TermStep
import WeakCore.S4Core
/-! Positional word readout and the self-tail shape. -/
namespace TermSound
open CoreLang CoreTerm CoreTyping TermRun TermClose TermTv

theorem shp_wc_prod {a b : Shp} (h : (Shp.prod a b).wc ≠ none) : ∃ n, a.wc = some n ∧ b.wc ≠ none := by
  cases ha : a.wc with
  | none => simp [Shp.wc, ha] at h
  | some n =>
    refine ⟨n, rfl, fun hb => ?_⟩
    simp [Shp.wc, ha, hb] at h

/-- The words at component position `q` of a value of shape `rt`. -/
def wordsAt : Shp → List Word → Pos → Option (List Word)
  | _, ws, [] => some ws
  | .prod ra _, ws, 0 :: q => ra.wc.bind fun n => wordsAt ra (ws.take n) q
  | .prod ra rb, ws, 1 :: q => ra.wc.bind fun n => wordsAt rb (ws.drop n) q
  | _, _, _ => none

/-- **Positional word readout**: an integer component of `t` at `q` is the value of the words at `q`. -/
theorem vr_wordsAt {η : TEnv} {ρ : Nat → Nat} {i : Idx} : ∀ (q : Pos) (t u : Ty) (rt : Shp) (ws : List Word),
    tyAt t q = some u → intOf u = some (some i) → rt.wc ≠ none → VR ρ η t rt ws →
    ∃ w, wordsAt rt ws q = some w ∧ w.map (·.val) = [.num (ev ρ i)]
  | [], t, u, rt, ws, hq, hi, _, h1 => by
    cases t <;> simp only [tyAt, Option.some.injEq] at hq <;> subst hq <;>
    exact ⟨ws, by cases rt <;> rfl, VR_intS hi h1⟩
  | c :: q, t, u, rt, ws, hq, hi, hw, h1 => by
    induction t generalizing rt ws
    all_goals first
      | (simp [tyAt] at hq; done)
      | skip
    case prod a b _ _ =>
      obtain ⟨ra, rb, hr, h1⟩ := h1
      subst hr
      obtain ⟨n, hn, hb⟩ := shp_wc_prod hw
      match c, hq with
      | 0, hq => simpa [wordsAt, hn] using vr_wordsAt q a u ra _ hq hi (by rw [hn]; simp) (h1 n hn).2.1
      | 1, hq => simpa [wordsAt, hn] using vr_wordsAt q b u rb _ hq hi hb (h1 n hn).2.2
      | _ + 2, hq => simp [tyAt] at hq
    case refine t ψ iht => exact iht rt ws (by simpa only [tyAt] using hq) hw h1.1


theorem sbw_tail {d : Decl} {vs : List (String × Pos)} {dec nam : List (String × String)}
    {tup : List (String × List (Option Pos) × List String)} {guard : List String} {is : List String} {a : String}
    {ts : List Ty} {q : Pos} {j : Nat}
    (h : selfBoundW d vs dec nam tup guard (.tail d.name is (.var a) ts) = .bounded q j) :
    ∃ k' k, (dec.find? (·.1 == k')).map (·.2) = some k ∧ idxArgOf nam is 0 = some (j, k') ∧
      k ∈ guard ∧ argPosOf vs k = some q ∧ tyAt d.argTy q = some (.intS (.var (d.idx.length - 1 - j))) ∧
      ((k' = a ∧ q = []) ∨ (∃ x' ps s, tup.find? (·.1 == a) = some (x', ps, [k', s]) ∧ q = [0]) ∨
        (∃ x' ps s, tup.find? (·.1 == a) = some (x', ps, [s, k']) ∧ q = [1])) := by
  simp only [selfBoundW, bne_self_eq_false, Bool.false_eq_true, ite_false] at h
  repeat' split at h
  all_goals first
    | (cases h; done)
    | skip
  all_goals
    rename_i hk hidx hc
    cases h
    simp only [Bool.and_eq_true, beq_iff_eq] at hc
    obtain ⟨⟨⟨rfl, hg⟩, hpos⟩, hty⟩ := hc
    refine ⟨_, _, hk, hidx, by simpa using hg, hpos, hty, ?_⟩
    first
      | exact Or.inl ⟨rfl, rfl⟩
      | exact Or.inr (Or.inl ⟨_, _, _, by assumption, rfl⟩)
      | exact Or.inr (Or.inr ⟨_, _, _, by assumption, rfl⟩)

end TermSound

#print axioms TermSound.vr_wordsAt
#print axioms TermSound.sbw_tail
