import WeakCore.TermLiveCert
/-! # TermLiveCertMoves — `movesPF` is exactly `machineE`'s thread-label moves

From a configuration whose thread `i` has no promise out, `movesPF … c i` contains every `mstepE … c (i, .thr)`
successor (`movesPF_complete`), and each of its elements with no promise of `i` out is one (`movesPF_sound`: a
promise-free successor is certified by `Solo.refl`). No bounded certification is involved. -/

namespace TermLiveCert
open CoreLang CoreTerm TermRun TermLiveMach TermLiveL3 TermProgress TermLiveProps TermSpawnStep TermExtStep
open WeakMem (Arch Address Val)

/-- A missing thread has no move. -/
theorem movesPF_none {p : Prog} {k : Promises.Knobs} {arch : Arch} {V : List Nat} {c : Cfg} {i : Nat} (h : c.ths[i]? = none) :
    movesPF p k arch V c i = [] := by
  simp [movesPF, threadSteps, extSuccs, TermSpawnSuccs.spawnSuccsAt, havocSuccs, h]

theorem movesPF_out {p : Prog} {k : Promises.Knobs} {arch : Arch} {V : List Nat} {c : Cfg} {i : Nat} (h : c.ths.size ≤ i) :
    movesPF p k arch V c i = [] :=
  movesPF_none (Array.getElem?_eq_none h)

/-- An extern move of `extSuccs` at certification fuel `0` is an `ExtBy` move of the same thread. -/
theorem extSuccs0_extBy {p : Prog} {k : Promises.Knobs} {arch : Arch} {c e : Cfg} {i : Nat}
    {V : List Nat} (h : e ∈ extSuccs p k arch { solo := 0, io := V } c i) : ExtBy p k arch c i e := by
  unfold extSuccs at h
  cases hth : c.ths[i]? with
  | none => simp [hth] at h
  | some th =>
    simp only [hth] at h
    cases hterm : th.term with
    | let_ x op e' =>
      simp only [hterm] at h
      cases op with
      | ext n a =>
        simp only at h
        split at h
        · simp at h
        · rename_i hg
          cases hev : evalAt th.env a with
          | none => simp [hev] at h
          | some rw =>
            obtain ⟨rt, ws⟩ := rw
            simp only [hev, List.mem_map, List.mem_filter] at h
            obtain ⟨rs, ⟨hm, hc⟩, rfl⟩ := h
            refine ⟨x, n, a, e', th, rt, ws, rs, hth, hterm, fun hn => ?_, ?_, hev, extRs_admits hm,
              certB_sound _ _ _ hc, rfl⟩
            · cases hp : th.promises with
              | nil => rfl
              | cons t ts => exact absurd (by simp [hp, decide_eq_true hn]) hg
            · cases hd : decide (ExtEnabled n th) with
              | true => exact of_decide_eq_true hd
              | false => exact absurd (by simp [hd]) hg
      | _ => simp at h
    | _ => simp [hterm] at h

/-- A spawn move of `spawnSuccsAt` is a `SpawnBy` move of the same thread. -/
theorem spawnSuccsAt_spawnBy {p : Prog} {c e : Cfg} {i : Nat} (h : e ∈ TermSpawnSuccs.spawnSuccsAt p c i) :
    SpawnBy p c i e := by
  unfold TermSpawnSuccs.spawnSuccsAt at h
  split at h
  · rename_i th hth
    split at h
    · rename_i x f a T ts e' hterm
      split at h
      · rename_i hc
        simp only [List.isEmpty_iff] at hc
        split at h
        · rename_i rt ws hev
          simp only [List.mem_singleton] at h
          subst h
          exact .inl ⟨x, f, a, T, ts, e', th, rt, ws, hth, hterm, hc, hev, rfl⟩
        · cases h
      · cases h
    · rename_i x f is a T ts e' hterm
      split at h
      · rename_i hc
        simp only [List.isEmpty_iff] at hc
        split at h
        · rename_i d hd
          split at h
          · rename_i rt ws hev
            simp only [List.mem_singleton] at h
            subst h
            exact .inr ⟨x, f, is, a, T, ts, e', th, d, rt, ws, hth, hterm, hc, hd, hev, rfl⟩
          · cases h
        · cases h
      · cases h
    · cases h
  · cases h

/-- (Dev, R5) A word list of `havocVals V u` is a havoc read of type `u` whose words are values of `V`. -/
theorem havocVals_sound {V : List Nat} (u : Ty) : ∀ (ws : List Word), ws ∈ havocVals V u →
    HavocW u ws ∧ ∀ w ∈ ws, ∃ n, n ∈ V ∧ w = ⟨.num n, 0, 0⟩ := by
  induction u with
  | fix sg w =>
      intro ws h
      simp only [havocVals, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
      obtain ⟨n, ⟨hn, hlt⟩, rfl⟩ := h
      exact ⟨⟨n, hlt, rfl⟩, fun w hw => ⟨n, hn, by simpa using hw⟩⟩
  | prod a b iha ihb =>
      intro ws h
      simp only [havocVals, List.mem_flatMap, List.mem_map] at h
      obtain ⟨ws1, h1, ws2, h2, rfl⟩ := h
      obtain ⟨a1, a2⟩ := iha ws1 h1
      obtain ⟨b1, b2⟩ := ihb ws2 h2
      refine ⟨⟨ws1, ws2, rfl, a1, b1⟩, fun w hw => ?_⟩
      rcases List.mem_append.1 hw with hw | hw
      · exact a2 w hw
      · exact b2 w hw
  | _ => intro ws h; simp [havocVals] at h

/-- (Dev, R5) A havoc read of type `u` whose words are values of `V` is in `havocVals V u`. -/
theorem havocVals_complete {V : List Nat} (u : Ty) : ∀ (ws : List Word), HavocW u ws →
    (∀ w ∈ ws, ∃ n, n ∈ V ∧ w = ⟨.num n, 0, 0⟩) → ws ∈ havocVals V u := by
  induction u with
  | fix sg w =>
      intro ws h hv
      obtain ⟨n, hlt, rfl⟩ := h
      obtain ⟨m, hm, he⟩ := hv _ (List.mem_singleton_self _)
      have hmn : m = n := by injection he with h1; injection h1 with h2; exact h2.symm
      subst hmn
      simp only [havocVals, List.mem_map, List.mem_filter, decide_eq_true_eq]
      exact ⟨m, ⟨hm, hlt⟩, rfl⟩
  | prod a b iha ihb =>
      intro ws h hv
      obtain ⟨ws1, ws2, rfl, h1, h2⟩ := h
      simp only [havocVals, List.mem_flatMap, List.mem_map]
      exact ⟨ws1, iha ws1 h1 (fun w hw => hv w (List.mem_append_left _ hw)), ws2,
        ihb ws2 h2 (fun w hw => hv w (List.mem_append_right _ hw)), rfl⟩
  | _ => intro ws h; simp [HavocW] at h

/-- (Dev, R5) Every move of `havocSuccs` is a havoc move. -/
theorem havocSuccs_sound {k : Promises.Knobs} {arch : Arch} {V : List Nat} {c e : Cfg} {i : Nat}
    (h : e ∈ havocSuccs k arch V c i) : HavocStep k arch c i e := by
  unfold havocSuccs at h
  split at h
  · simp at h
  next th hth =>
    split at h
    next x acq a e0 hterm =>
      split at h
      next t pw ha =>
        split at h
        next b u hb hu =>
          split at h
          next hok =>
            simp only [List.mem_map] at h
            obtain ⟨ws, hws, rfl⟩ := h
            exact .load hth hterm ha hb hu hok (havocVals_sound u ws hws).1
          next => simp at h
        next => simp at h
      next => simp at h
    next acq rel w ea v tv ok fail hterm =>
      split at h
      next t pw te ew tn nw hw hea hv =>
        split at h
        next b sg wd hb hu =>
          split at h
          next hwd =>
            rcases List.mem_append.1 h with h | h
            · simp only [List.mem_flatMap, List.mem_filter, List.mem_map, Bool.and_eq_true, decide_eq_true_eq] at h
              obtain ⟨n, ⟨-, hlt, hn⟩, mt, hmt, rfl⟩ := h
              exact .casEq hth hterm hw hea hv hb hu hwd hlt hn hmt
            · split at h
              next hany =>
                simp only [List.any_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hany
                obtain ⟨n, -, hlt, hn⟩ := hany
                simp only [List.mem_singleton] at h
                subst h
                exact .casNe hth hterm hw hea hv hb hu hwd hlt hn
              next => simp at h
          next => simp at h
        next => simp at h
      next => simp at h
    next x o acq rel a v e0 hterm =>
      split at h
      next t pw tn nw ha hv =>
        split at h
        next b sg wd hb hu =>
          split at h
          next hwd =>
            simp only [List.mem_flatMap, List.mem_filter, List.mem_map, decide_eq_true_eq] at h
            obtain ⟨n, ⟨-, hlt⟩, mt, hmt, rfl⟩ := h
            exact .fetch hth hterm ha hv hb hu hwd hlt hmt
          next => simp at h
        next => simp at h
      next => simp at h
    next => simp at h

/-- **Soundness.** A move of `movesPF` after which thread `i` has no promise out is a `machineH` thread move. -/
theorem movesPF_sound {p : Prog} {k : Promises.Knobs} {arch : Arch} {V : List Nat} {c e : Cfg} {i : Nat}
    (h : e ∈ movesPF p k arch V c i) (he : noPromises e i = true) : mstepH p k arch c (i, .thr) e := by
  simp only [movesPF, List.mem_append] at h
  rcases h with ((h | h) | h) | h
  · exact Or.inl (Or.inl ⟨h, e, Solo.refl _, he⟩)
  · exact Or.inl (Or.inr (Or.inr (extSuccs0_extBy h)))
  · exact Or.inl (Or.inr (Or.inl (spawnSuccsAt_spawnBy h)))
  · exact Or.inr ⟨havocSuccs_sound h, e, Solo.refl _, he⟩

/-- **Completeness.** From a configuration where thread `i` has no promise out, every `machineE` thread move of
`i` is in `movesPF`. -/
theorem movesPF_complete {p : Prog} {k : Promises.Knobs} {arch : Arch} {V : List Nat} {c e : Cfg} {i : Nat}
    (hc : noPromises c i = true) (h : mstepE p k arch c (i, .thr) e)
    (hV : ∀ th x w a e', c.ths[i]? = some th → th.term = .let_ x (.ext (.devChoice w) a) e' →
      ∃ v, v ∈ V ∧ (e.ths[i]?).bind (·.env.head?) = some (x, (ExtName.devChoice w).sig.2, [cst (.num v)]))
    (hVm : ∀ th x d τ kq a e', c.ths[i]? = some th → th.term = .let_ x (.ext (.devMap d τ kq) a) e' →
      ∃ v, (v = 0 ∨ v ∈ V ∧ v < 2 ^ 64) ∧
        (e.ths[i]?).bind (·.env.head?) = some (x, (ExtName.devMap d τ kq).sig.2, [cst (.num v)])) :
    e ∈ movesPF p k arch V c i := by
  refine List.mem_append.2 (Or.inl ?_)
  simp only [List.mem_append]
  rcases h with ⟨h1, -⟩ | (⟨x, f, a, T, ts, e', th, rt, ws, h1, h2, h3, h5, rfl⟩ |
      ⟨x, f, is, a, T, ts, e', th, d, rt, ws, h1, h2, h3, h5, h6, rfl⟩) |
      ⟨x, n, a, e', th, rt, ws, rs, h1, h2, h3, hen, h4, hadm, h5, rfl⟩
  · exact Or.inl (Or.inl h1)
  · right
    simp [TermSpawnSuccs.spawnSuccsAt, h1, h2, h3, h5]
  · right
    simp [TermSpawnSuccs.spawnSuccsAt, h1, h2, h3, h5, h6]
  · left; right
    have hp : th.promises = [] := by simpa [noPromises, h1] using hc
    have hrs : rs ∈ extRs { solo := 0, io := V } n i ws c.trace := by
      cases n
      case devChoice w =>
        obtain ⟨v, hv, rfl⟩ := hadm
        obtain ⟨v', hv', hhd⟩ := hV th x w a e' h1 h2
        have hi : i < c.ths.size := (Array.getElem?_eq_some_iff.mp h1).1
        simp [wake, extCfg, hi, cst, Promises.TVal.mk0] at hhd
        subst hhd
        simp only [extRs, List.mem_map, List.mem_filter]
        exact ⟨v, ⟨hv', by simpa using hv⟩, rfl⟩
      case devMap d τ kq =>
        -- [K-el] the devChoice case's shape: the run's value is 0 (the head of the list) or a nonzero member of V
        obtain ⟨v, -, rfl⟩ := hadm
        obtain ⟨v', hv', hhd⟩ := hVm th x d τ kq a e' h1 h2
        have hi : i < c.ths.size := (Array.getElem?_eq_some_iff.mp h1).1
        simp [wake, extCfg, hi, cst, Promises.TVal.mk0] at hhd
        subst hhd
        simp only [extRs, List.mem_append, List.mem_singleton, List.mem_map, List.mem_filter]
        rcases hv' with rfl | ⟨hvV, hvlt⟩
        · exact Or.inl rfl
        · by_cases h0 : v = 0
          · subst h0; exact Or.inl rfl
          · exact Or.inr ⟨v, ⟨hvV, by simp [h0, hvlt]⟩, rfl⟩
      all_goals exact (mem_resultsL _ _ _ _ _).2 hadm
    unfold extSuccs
    simp only [h1, h2, hp, List.isEmpty_nil, Bool.not_true, Bool.and_false, decide_eq_true hen, Bool.or_false,
      Bool.false_eq_true, ↓reduceIte, h4]
    exact List.mem_map.mpr ⟨rs, List.mem_filter.mpr ⟨hrs, by simp [certB, extCfg_noPromises h1, hp]⟩, rfl⟩

/-- (Dev, R5) **Completeness with havoc moves.** From a configuration where thread `i` has no promise out, every
`machineH` thread move of `i` whose `devChoice` value and havoc read values lie in `V` is in `movesPF`. -/
theorem movesPF_completeH {p : Prog} {k : Promises.Knobs} {arch : Arch} {V : List Nat} {c e : Cfg} {i : Nat}
    (hc : noPromises c i = true) (h : mstepH p k arch c (i, .thr) e)
    (hV : ∀ th x w a e', c.ths[i]? = some th → th.term = .let_ x (.ext (.devChoice w) a) e' →
      ∃ v, v ∈ V ∧ (e.ths[i]?).bind (·.env.head?) = some (x, (ExtName.devChoice w).sig.2, [cst (.num v)]))
    (hVm : ∀ th x d τ kq a e', c.ths[i]? = some th → th.term = .let_ x (.ext (.devMap d τ kq) a) e' →
      ∃ v, (v = 0 ∨ v ∈ V ∧ v < 2 ^ 64) ∧
        (e.ths[i]?).bind (·.env.head?) = some (x, (ExtName.devMap d τ kq).sig.2, [cst (.num v)]))
    (hH : HavocStep k arch c i e → mstepE p k arch c (i, .thr) e ∨ e ∈ havocSuccs k arch V c i) :
    e ∈ movesPF p k arch V c i := by
  rcases h with h | ⟨hh, -⟩
  · exact movesPF_complete hc h hV hVm
  · rcases hH hh with h | h
    · exact movesPF_complete hc h hV hVm
    · exact List.mem_append.2 (Or.inr h)

/-- (D4) **Env soundness.** A move of `wakesPF` from a configuration where thread `i` has no promise out is a
`machineE` environment move (a spurious wake). -/
theorem wakesPF_sound {p : Prog} {k : Promises.Knobs} {arch : Arch} {c e : Cfg} {i : Nat}
    (hc : noPromises c i = true) (h : e ∈ wakesPF p k arch c i) : mstepE p k arch c (i, .env) e := by
  unfold wakesPF wakeSuccs at h
  cases hth : c.ths[i]? with
  | none => simp [hth] at h
  | some th =>
    have hp : th.promises = [] := by simpa [noPromises, hth] using hc
    simp only [hth] at h
    cases hterm : th.term with
    | let_ x op e' =>
      simp only [hterm] at h
      cases op with
      | ext n a =>
        clear hp
        cases n
        case park =>
          simp only at h
          cases hpm : th.permit
          · simp only [hpm, Bool.false_eq_true, ↓reduceIte] at h
            cases hev : evalAt th.env a with
            | none => simp [hev] at h
            | some rw =>
              obtain ⟨rt, ws⟩ := rw
              rw [hev] at h
              dsimp only at h
              obtain ⟨hm, hcB⟩ := List.mem_filter.mp h
              rw [List.mem_singleton] at hm
              subst hm
              exact ⟨x, a, e', th, rt, ws, hth, hterm, hpm, hev, certB_sound _ _ _ hcB, rfl⟩
          · simp [hpm] at h
        all_goals simp at h
      | _ => simp at h
    | _ => simp [hterm] at h

/-- (D4) **Env completeness.** From a configuration where thread `i` has no promise out, every `machineE`
environment move of `i` is in `wakesPF`. -/
theorem wakesPF_complete {p : Prog} {k : Promises.Knobs} {arch : Arch} {c e : Cfg} {i : Nat}
    (hc : noPromises c i = true) (h : mstepE p k arch c (i, .env) e) : e ∈ wakesPF p k arch c i := by
  obtain ⟨x, a, e', th, rt, ws, h1, h2, hpm, h4, -, rfl⟩ := h
  have hp : th.promises = [] := by simpa [noPromises, h1] using hc
  unfold wakesPF wakeSuccs
  simp only [h1, h2, hpm, Bool.false_eq_true, ↓reduceIte, h4]
  simp [certB, extCfg_noPromises h1, hp]

end TermLiveCert

#print axioms TermLiveCert.movesPF_sound
#print axioms TermLiveCert.movesPF_complete
#print axioms TermLiveCert.movesPF_out
#print axioms TermLiveCert.wakesPF_sound
#print axioms TermLiveCert.wakesPF_complete
