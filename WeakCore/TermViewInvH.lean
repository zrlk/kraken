import WeakCore.TermViewInvG
import WeakCore.TermStep

/-!
# TermViewInvH: the view invariant along every run

`ViewInv c`: every message's view is at most its timestamp, and every thread's words
(environment and saved frames) have view at most their read timestamp, which is below
the memory size, as are its scalar views.  It is preserved by every machine step
(`viewInv_step`), hence along every run (`viewInv_run`), and gives `EnvVR`
(`envVR_of_run`, stated unfolded so that this module need not import `TermSeenHid`).
-/

namespace TermViewInv
open CoreLang CoreTerm TermRun
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)

/-- The run invariant. -/
def ViewInv (c : Cfg) : Prop :=
  MsgV c.mem ∧ ∀ (i : Nat) (th : TTh), c.ths[i]? = some th → ThV c.mem.size th

theorem getElem?_set!_cases {ths : Array TTh} {i j : Nat} {th' th : TTh}
    (h : (ths.set! i th')[j]? = some th) : th = th' ∨ ths[j]? = some th := by
  rw [Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds] at h
  split at h
  · split at h
    · left; exact (Option.some.inj h).symm
    · simp at h
  · right; exact h

theorem viewInv_thread {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {i : Nat}
    (hv : ViewInv c) (h : c' ∈ threadSteps p k arch c i) : ViewInv c' := by
  unfold threadSteps at h
  cases hth : c.ths[i]? with
  | none => rw [hth] at h; cases h
  | some th =>
    rw [hth] at h
    simp only [List.mem_map] at h
    obtain ⟨⟨mem', pairs', th'⟩, hr, rfl⟩ := h
    obtain ⟨h1, h2, h3⟩ := tstep_V evalOp_V hr hv.1 (hv.2 i th hth)
    refine ⟨h1, fun j th0 hj => ?_⟩
    rcases getElem?_set!_cases hj with rfl | hj
    · exact h3
    · exact (hv.2 j th0 hj).mono h2

theorem viewInv_prom {c : Cfg} {i : Nat} {a : Address} {v : Val} {w : Ts}
    (hv : ViewInv c) (hw : w < c.mem.size) : ViewInv (promise c i a v w) := by
  unfold promise
  cases hth : c.ths[i]? with
  | none => exact hv
  | some th =>
    have hle : c.mem.size ≤ (c.mem.push ⟨a, v, w⟩).size := by simp
    refine ⟨MsgV_push hv.1 (Nat.le_of_lt hw), fun j th0 hj => ?_⟩
    rcases getElem?_set!_cases hj with rfl | hj
    · have := hv.2 i th hth
      exact ⟨this.1.mono hle, fun fr hf => (this.2.1 fr hf).mono hle, this.2.2.mono hle⟩
    · exact (hv.2 j th0 hj).mono hle

/-- (Dev) Havoc words are constants (view and read timestamp `0`). -/
theorem havocW_V {n : Nat} {u : Ty} {ws : List Word} (h : HavocW u ws) : WsV n ws := by
  induction u generalizing ws with
  | fix _ _ =>
      obtain ⟨m, -, rfl⟩ := h
      intro w hw
      rw [List.mem_singleton.1 hw]
      exact ⟨Nat.le_refl _, Nat.zero_le _⟩
  | prod a b iha ihb =>
      obtain ⟨w1, w2, rfl, h1, h2⟩ := h
      intro w hw
      rcases List.mem_append.1 hw with hw | hw
      · exact iha h1 w hw
      · exact ihb h2 w hw
  | _ => exact h.elim

/-- (Dev) Thread `i` replaced by `th2` (whose words and views are bounded) over a `MsgV` memory that grew. -/
theorem viewInv_upd {c : Cfg} {i : Nat} {th2 : TTh} {mem' : Memory} (hv : ViewInv c) (hm : MsgV mem')
    (hle : c.mem.size ≤ mem'.size) (h2 : ThV mem'.size th2) :
    ViewInv { c with mem := mem', ths := c.ths.set! i th2 } := by
  refine ⟨hm, fun j t hj => ?_⟩
  rcases getElem?_set!_cases hj with rfl | hj
  · exact h2
  · exact (hv.2 j t hj).mono hle

theorem envV_bind {n : Nat} {env : Env} {x : String} {u : Ty} {ws : List Word} (he : EnvV n env)
    (hw : WsV n ws) : EnvV n ((x, u, ws) :: env) := fun e h => by
  rcases List.mem_cons.1 h with rfl | h
  · exact hw
  · exact he e h

/-- (Lend) `allocBuf_V` for `allocBufL` (per-cell values; the pushed messages have view `0`). -/
theorem allocBufL_V {lbl : AllocLabel} {n : Nat} {vals : List Val} {s : St} (hs : StV s) :
    StV (allocBufL lbl n vals s).1 ∧ s.mem.size ≤ (allocBufL lbl n vals s).1.mem.size ∧
      WV (allocBufL lbl n vals s).1.mem.size (allocBufL lbl n vals s).2 := by
  have hfp := foldl_push_V (fun j => (⟨offs ⟨lbl, 0⟩ j, vals.getD j .undef, 0⟩ : Msg)) (fun _ => rfl)
    (List.range n) s.mem hs.1
  rw [List.length_range] at hfp
  have em : (allocBufL lbl n vals s).1.mem =
      (List.range n).foldl (fun m j => m.push ⟨offs ⟨lbl, 0⟩ j, vals.getD j .undef, 0⟩) s.mem := rfl
  rw [← em] at hfp
  have hle : s.mem.size ≤ s.mem.size + n := Nat.le_add_right _ _
  obtain ⟨h1, h2, h3, h4, h5⟩ := hs.2
  have e1 : (allocBufL lbl n vals s).1.vs.vRd = s.vs.vRd := rfl
  have e2 : (allocBufL lbl n vals s).1.vs.vWr = max s.vs.vWr (s.mem.size + n - 1) := rfl
  have e3 : (allocBufL lbl n vals s).1.vs.vCtrl = s.vs.vCtrl := rfl
  have e4 : (allocBufL lbl n vals s).1.vs.vPreBase = s.vs.vPreBase := rfl
  have e5 : (allocBufL lbl n vals s).1.vs.vRelSt = s.vs.vRelSt := rfl
  have e6 : (allocBufL lbl n vals s).2 = cst (.loc ⟨lbl, 0⟩ 0) := rfl
  refine ⟨⟨hfp.1, ?_⟩, by rw [hfp.2]; exact hle, by rw [e6]; exact WV_cst _ _⟩
  rw [hfp.2]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [e1]; exact Nat.le_trans h1 hle
  · rw [e2]; exact Nat.max_le.2 ⟨Nat.le_trans h2 hle, Nat.sub_le _ _⟩
  · rw [e3]; exact Nat.le_trans h3 hle
  · rw [e4]; exact Nat.le_trans h4 hle
  · rw [e5]; exact Nat.le_trans h5 hle

/-- (Dev) A havoc move keeps `ViewInv`: its bound words are constants, and its store (`casEq`, `fetch`) is a
`stepStore` of `mth` over the thread's own words (`stepStore_V`). -/
theorem viewInv_havoc {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {i : Nat}
    (hv : ViewInv c) (h : HavocStep k arch c i c') : ViewInv c' := by
  have hst : ∀ {th : TTh} {pw nw : Word} {mem' : Memory} {th' : Promises.Thread} {b ex rel},
      c.ths[i]? = some th → WV c.mem.size pw → WV c.mem.size nw →
      (mem', th') ∈ Promises.stepStore k arch c.mem (mth (stOf c.mem c.pairs th) pw nw nw) b ex [0] rel →
      MsgV mem' ∧ c.mem.size ≤ mem'.size ∧ VSB mem'.size th'.vs := fun hth hp hn hs =>
    let r := stepStore_V hv.1 (hv.2 _ _ hth).2.2 (mth_regs hp hn hn) hs
    ⟨r.1, r.2.1, r.2.2.1⟩
  have hw : ∀ {th : TTh} {a : At} {t : Ty} {w : Word}, c.ths[i]? = some th →
      evalAt th.env a = some (t, [w]) → WV c.mem.size w := fun hth hea =>
    evalAt_V (hv.2 _ _ hth).1 hea _ (List.mem_singleton_self _)
  cases h with
  | load hth _ _ _ _ _ hW =>
      have T := hv.2 _ _ hth
      exact viewInv_upd hv hv.1 (Nat.le_refl _) ⟨envV_bind T.1 (havocW_V hW), T.2.1, T.2.2⟩
  | casNe hth =>
      have T := hv.2 _ _ hth
      exact viewInv_upd hv hv.1 (Nat.le_refl _) ⟨T.1, T.2.1, T.2.2⟩
  | casEq hth _ h1 _ h3 _ _ _ _ _ hs =>
      have T := hv.2 _ _ hth
      obtain ⟨hm, hle, hvs⟩ := hst hth (hw hth h1) (hw hth h3) hs
      exact viewInv_upd hv hm hle
        ⟨envV_bind (T.1.mono hle) (fun w hw => by cases hw), fun fr hf => (T.2.1 fr hf).mono hle, hvs⟩
  | fetch hth _ h1 h2 _ _ _ _ hs =>
      have T := hv.2 _ _ hth
      obtain ⟨hm, hle, hvs⟩ := hst hth (hw hth h1) (hw hth h2) hs
      exact viewInv_upd hv hm hle
        ⟨envV_bind (T.1.mono hle) (fun w hw => by
          rw [List.mem_singleton.1 hw]; exact ⟨Nat.le_refl _, Nat.zero_le _⟩),
         fun fr hf => (T.2.1 fr hf).mono hle, hvs⟩
  | alloc hth _ _ _ _ _ _ _ _ =>
      have T := hv.2 _ _ hth
      obtain ⟨⟨hm, hvs⟩, hle, hw1⟩ := allocBufL_V (lbl := freshLabel c.lbase c.n i _) (n := _) (vals := _)
        (s := stOf c.mem c.pairs _) ⟨hv.1, T.2.2⟩
      exact viewInv_upd hv hm hle
        ⟨envV_bind (T.1.mono hle) (fun w hw => by rw [List.mem_singleton.1 hw]; exact hw1),
         fun fr hf => (T.2.1 fr hf).mono hle, hvs⟩

theorem viewInv_step {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg}
    (hv : ViewInv c) (h : Step p k arch c c') : ViewInv c' := by
  cases h with
  | thread i hc _ => exact viewInv_thread hv hc
  | prom i a v w _ hw _ => exact viewInv_prom hv hw
  | havoc i _ hs _ => exact viewInv_havoc hv hs

/-- (spawn, run-closed) **`ViewInv` at every configuration reachable from `cs`** by machine steps and
`Sp` steps. -/
def ViewInvR (p : Prog) (k : Promises.Knobs) (arch : Arch) (Sp : Cfg → Cfg → Prop) (cs : Cfg) : Prop :=
  ∀ {c : Cfg}, TermSpawnStep.StepsG p k arch Sp cs c → ViewInv c

/-- **`ViewInv` along every run** (the generic induction; the `Sp` arm is the caller's). -/
theorem viewInvR_of {p : Prog} {k : Promises.Knobs} {arch : Arch} {Sp : Cfg → Cfg → Prop} {cs : Cfg}
    (hSp : ∀ c c', Sp c c' → ViewInv c → ViewInv c') (h : ViewInv cs) : ViewInvR p k arch Sp cs :=
  fun hr => TermSpawnStep.stepsG_pres (fun _ _ hs hv => viewInv_step hv hs) hSp hr h

/-- `ViewInvR` at `Sp := ⊥` from `ViewInv` at the start (no premise beyond it). -/
theorem viewInvR_bot {p : Prog} {k : Promises.Knobs} {arch : Arch} {cs : Cfg} (h : ViewInv cs) :
    ViewInvR p k arch (fun _ _ => False) cs :=
  viewInvR_of (fun _ _ hf _ => hf.elim) h

#print axioms viewInvR_of
#print axioms viewInvR_bot

/-- **`ViewInv` along every run.** -/
theorem viewInv_run {p : Prog} {k : Promises.Knobs} {arch : Arch} {Sp : Cfg → Cfg → Prop} {c0 c : Cfg}
    (h0 : ViewInvR p k arch Sp c0) (hr : TermSpawnStep.StepsG p k arch Sp c0 c) : ViewInv c := h0 hr

/-- `EnvVR` (unfolded) of every thread of every configuration reachable from a `ViewInv` one. -/
theorem envVR_of_run {p : Prog} {k : Promises.Knobs} {arch : Arch} {Sp : Cfg → Cfg → Prop} {c0 c : Cfg}
    (h0 : ViewInvR p k arch Sp c0)
    (hr : TermSpawnStep.StepsG p k arch Sp c0 c) {i : Nat} {th : TTh} (hth : c.ths[i]? = some th) :
    ∀ (a : At) (rt : Ty) (ws : List Word) (w : Word), evalAt th.env a = some (rt, ws) → w ∈ ws →
      w.view ≤ w.rts :=
  fun _ _ _ w hev hw => (evalAt_V ((viewInv_run h0 hr).2 i th hth).1 hev w hw).1

/-- (D4, T4(A) B1 (i)) `park`'s acquired view is capped at the memory size, so it keeps `VSB`. -/
theorem parkVs_vsb {n : Nat} {th : TTh} (h : VSB n th.vs) : VSB n (parkVs n th) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  unfold parkVs
  split
  · exact ⟨Nat.max_le.2 ⟨h1, Nat.min_le_right _ _⟩, h2, h3, Nat.max_le.2 ⟨h4, Nat.min_le_right _ _⟩, h5⟩
  · exact ⟨h1, h2, h3, h4, h5⟩

theorem parkVs_vsb_if {n : Nat} {th : TTh} (m : ExtName) (h : VSB n th.vs) :
    VSB n (if m = .park then parkVs n th else th.vs) := by
  split
  · exact parkVs_vsb h
  · exact h

/-- The extern move keeps `ViewInv` (the new binding's words are constants; (D4) `park`'s capped view, `parkVs_vsb`). -/
theorem viewInv_extS {c c' : Cfg} {i : Nat} (hv : ViewInv c) (hs : c' ∈ extSteps c i) : ViewInv c' := by
  rcases extSteps_shape hs with ⟨th, hth, ⟨x, n, a, e, evs, rs, -, -, hrs, rfl⟩ | ⟨x, a, e, l, -, -, rfl⟩⟩ <;>
  · refine ⟨hv.1, fun j t hj => ?_⟩
    rcases set_get_cases hj with ⟨rfl, rfl⟩ | ⟨-, hj'⟩
    · obtain ⟨h1, h2, h3⟩ := hv.2 _ th hth
      refine ⟨?_, h2, by first | exact parkVs_vsb_if _ h3 | exact h3⟩
      intro en hen
      rcases List.mem_cons.1 hen with rfl | hen
      · intro w hw
        first
          | (cases hw; done)
          | (rw [List.mem_singleton.1 hw]; exact WV_cst _ _)
          | (obtain ⟨m, rfl⟩ := hrs w hw; exact WV_cst _ _)
      · exact h1 en hen
    · exact hv.2 j t hj'

/-- `ViewInv` along a solo run. -/
theorem viewInv_solo {p : Prog} {k : Promises.Knobs} {arch : Arch} {i : Nat} {c c' : Cfg}
    (hv : ViewInv c) (h : Solo p k arch i c c') : ViewInv c' := by
  induction h with
  | refl => exact hv
  | thread hs _ ih => exact ih (viewInv_thread hv hs)
  | prom a v w hw _ ih => exact ih (viewInv_prom hv hw)
  | ext hs _ ih => exact ih (viewInv_extS hv hs)
  | havoc hs _ ih => exact ih (viewInv_havoc hv hs)

/-- `EnvVR` (unfolded) of thread `i` along a solo run from a `ViewInv` configuration. -/
theorem envVR_solo {p : Prog} {k : Promises.Knobs} {arch : Arch} {i : Nat} {c c' : Cfg}
    (hv : ViewInv c) (h : Solo p k arch i c c') {th : TTh} (hth : c'.ths[i]? = some th) :
    ∀ (a : At) (rt : Ty) (ws : List Word) (w : Word), evalAt th.env a = some (rt, ws) → w ∈ ws →
      w.view ≤ w.rts :=
  envVR_of_run (p := p) (k := k) (arch := arch) (viewInvR_bot (viewInv_solo hv h)) (.refl _) hth

/-- `ViewInv` at an initial configuration of the `TermInit.InitShape` kind: empty memory, empty
stacks, zero scalar views, and argument words with zero view and read timestamp (e.g. `cst`). -/
theorem viewInv_init {c0 : Cfg} (hm : c0.mem = #[])
    (h : ∀ (i : Nat) (th : TTh), c0.ths[i]? = some th →
      th.stack = [] ∧ VSB 0 th.vs ∧ ∀ e ∈ th.env, ∀ w ∈ e.2.2, w.view = 0 ∧ w.rts = 0) :
    ViewInv c0 := by
  refine ⟨fun t m ht => by rw [hm] at ht; simp at ht, fun i th hth => ?_⟩
  obtain ⟨h1, h2, h3⟩ := h i th hth
  rw [hm]; unfold ThV
  refine ⟨fun e he w hw => ?_, fun fr hf => (by rw [h1] at hf; cases hf), h2⟩
  obtain ⟨a, b⟩ := h3 e he w hw
  exact ⟨by rw [a, b]; exact Nat.le_refl _, by rw [b]; exact Nat.le_refl _⟩

end TermViewInv

#print axioms TermViewInv.viewInv_step
#print axioms TermViewInv.viewInv_run
#print axioms TermViewInv.envVR_of_run
#print axioms TermViewInv.viewInv_init
#print axioms TermViewInv.viewInv_extS
