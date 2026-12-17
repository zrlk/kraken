import WeakCore.S4Fuel
import WeakCore.S4OwnSteps
import WeakCore.S4NoAlloc
/-! The run-level fuel bound for restricted functions. From the step-level decrease (`S4Fuel.step_dec`,
`S4Fuel.ext_dec`) and the run invariants (`S4Run.thInvRE_machine`, `S4Run.gq_runH`): inside an invocation of a
restricted `h` (declared fuel `f`), the invoking thread's own moves plus the measure stay at most `f`. -/

namespace HandlerS4
open CoreLang CoreTerm TermRun TermSpawnStep TermExtStep TermLiveMach TermLiveL3 TermLiveCert
open WeakMem (Arch)

def depthAt (c : Cfg) (i : Nat) : Nat := ((c.ths[i]?).map (·.stack.length)).getD 0
def doneAt (c : Cfg) (i : Nat) : Prop := ∃ th, c.ths[i]? = some th ∧ isDone th = true
def CallsDecl (p : Prog) (c : Cfg) (i : Nat) (h : Decl) : Prop :=
  ∃ th, c.ths[i]? = some th ∧
    ((∃ x is a ts e, th.term = .let_ x (.call h.name is a ts) e) ∨
     (∃ x f a e tf w ca t, th.term = .let_ x (.callc f a) e ∧ evalAt th.env f = some (tf, [w]) ∧
        w.val = .loc ca t ∧ p[ca.label]? = some h))
def TailsDecl (c : Cfg) (i : Nat) (h : Decl) : Prop :=
  ∃ th, c.ths[i]? = some th ∧ ∃ is a ts, th.term = .tail h.name is a ts
def InvokesH (p : Prog) {k : Promises.Knobs} {arch : Arch} (r : LRun (machineH p k arch).L) (i : Nat) (h : Decl)
    (n : Nat) : Prop :=
  r.lbl n = some (i, .thr) ∧
    ((CallsDecl p (r.cfg n) i h ∧ depthAt (r.cfg (n + 1)) i = depthAt (r.cfg n) i + 1) ∨
     ((∃ f s ro, h.kind = .restricted f s ro none) ∧ TailsDecl (r.cfg n) i h ∧
        depthAt (r.cfg (n + 1)) i = depthAt (r.cfg n) i))
def Invokes (p : Prog) {k : Promises.Knobs} {arch : Arch} (r : LRun (machineE p k arch).L) (i : Nat) (h : Decl)
    (n : Nat) : Prop :=
  r.lbl n = some (i, .thr) ∧
    ((CallsDecl p (r.cfg n) i h ∧ depthAt (r.cfg (n + 1)) i = depthAt (r.cfg n) i + 1) ∨
     ((∃ f s ro, h.kind = .restricted f s ro none) ∧ TailsDecl (r.cfg n) i h ∧
        depthAt (r.cfg (n + 1)) i = depthAt (r.cfg n) i))
def OverAt {L : Type} (r : LRun L) (i n u : Nat) : Prop :=
  depthAt (r.cfg u) i < depthAt (r.cfg (n + 1)) i ∨ doneAt (r.cfg u) i
def InsideUntil {L : Type} (r : LRun L) (i n m : Nat) : Prop := ∀ u, n < u → u < m → ¬ OverAt r i n u
def ReturnsAt {L : Type} (r : LRun L) (i n m : Nat) : Prop := n < m ∧ InsideUntil r i n m ∧ OverAt r i n m

end HandlerS4

namespace TermLiveRel
open CoreLang CoreTerm CoreTyping TermRun TermLiveMach TermLiveL3 TermLiveCert TermLiveProps TermLiveC
open TermClose TermTv TermSound TermMem TermStep TermCut TermSys TermMain TermSpawn TermSpawnStep TermExtStep
open TermLiveHeld
open WeakMem (Arch Address Ts Val Msg Memory)
variable {p : Prog} {k : Promises.Knobs} {arch : Arch}

/-- `mstepE_get_other` plus preservation of the type stack `σs`. -/
theorem mstepE_get_other_nalloc {c c' : Cfg} {l : Nat × Lbl} (h : mstepE p k arch c l c') {j : Nat} {th : TTh}
    (hth : c.ths[j]? = some th) (hne : l.1 ≠ j) :
    ∃ th', c'.ths[j]? = some th' ∧ th'.term = th.term ∧ th'.env = th.env ∧ th'.stack = th.stack ∧
      th'.promises = th.promises ∧ th'.σs = th.σs ∧ th'.nalloc = th.nalloc := by
  have hj : j < c.ths.size := TermLiveProps.lt_of_get hth
  obtain ⟨i, lb⟩ := l
  have hij : i ≠ j := hne
  cases lb with
  | thr =>
    rcases h with ⟨h1, -⟩ | (⟨x, f, a, T, ts, e, th0, rt, ws, h1, -, -, -, -, rfl⟩ |
        ⟨x, f, is, a, T, ts, e, th0, d, rt, ws, h1, -, -, -, -, -, rfl⟩) |
        ⟨x, n, a, e, th0, rt, ws, rs, h1, -, -, -, -, -, -, rfl⟩
    · exact ⟨th, by rw [threadSteps_get_ne h1 (Ne.symm hij)]; exact hth, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · have hi : i < c.ths.size := TermLiveProps.lt_of_get h1
      refine ⟨th, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [TermLiveX.spawnCfg_get hi]
      have hjs : j ≠ c.ths.size := Nat.ne_of_lt hj
      simp [hjs, hij, hth]
    · have hi : i < c.ths.size := TermLiveProps.lt_of_get h1
      refine ⟨th, ?_, rfl, rfl, rfl, rfl, rfl, rfl⟩
      rw [TermLiveX.spawnTI_get hi]
      have hjs : j ≠ c.ths.size := Nat.ne_of_lt hj
      simp [hjs, hij, hth]
    · rcases wake_get (extCfg c i th0 x n e ws rs) i (relView th0.vs) n ws j with h2 | ⟨th1, u, h2, h3⟩
      · exact ⟨th, by rw [h2, extCfg_ths_ne c th0 x n e ws rs (Ne.symm hij)]; exact hth, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · rw [extCfg_ths_ne c th0 x n e ws rs (Ne.symm hij), hth] at h2
        cases h2
        exact ⟨_, h3, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | prom =>
    obtain ⟨a, v, w, -, -, -, rfl⟩ := h
    exact ⟨th, by rw [promise_get_ne (Ne.symm hij)]; exact hth, rfl, rfl, rfl, rfl, rfl, rfl⟩
  | env =>
    obtain ⟨x, a, e, th0, rt, ws, -, -, -, -, rfl⟩ := spuriousWake_elim h
    exact ⟨th, by rw [extCfg_ths_ne c th0 x .park e ws [] (Ne.symm hij)]; exact hth, rfl, rfl, rfl, rfl, rfl, rfl⟩

end TermLiveRel

namespace S4Fuel
open CoreLang CoreTerm CoreTyping TermRun TermSound TermClose TermTv RCoarse RSkel

/-- (Dev) A word reference is not a device cell of a device-memory cell type. -/
theorem word_dev {t u : Ty} {μ : Mode} {wr : Idx × Proto} (hw : wordOf t = some wr) (hc : cellOf t = some (μ, u))
    (hok : u.devMemCellOK = true) : False := by
  cases t with
  | ptr μ0 v =>
      simp only [cellOf, Option.some.injEq, Prod.mk.injEq] at hc; obtain ⟨-, rfl⟩ := hc
      cases v <;> simp_all [wordOf, Ty.devMemCellOK]
  | loc μ0 v =>
      simp only [cellOf, Option.some.injEq, Prod.mk.injEq] at hc; obtain ⟨-, rfl⟩ := hc
      cases v <;> simp_all [wordOf, Ty.devMemCellOK]
  | _ => simp [wordOf] at hw

/-- (Dev) Every checked form of a havoc `.dev` load binds `x` at the havoc cell type (`OpRes`). -/
theorem havoc_res {p : Prog} {σs : List Ty} {env : Env} {x : String} {acq : Bool} {a : At} {t uh : Ty} {pw : Word}
    (hea : evalAt env a = some (t, [pw])) (hcell : cellOf t = some (.dev, uh)) (hok : uh.devMemCellOK = true) :
    ∀ cx cx', OpT p cx x (.load acq a) cx' → SkC cx σs env → KindsOK cx.ke σs → OpRes cx cx' σs x uh := by
  intro cx cx' hT hSk hK
  cases hT with
  | loadWord hp hw _ hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hSk hp
      obtain ⟨r', hwr⟩ := word_rt hw hca
      rw [hea] at he; cases he
      exact (word_dev hwr hcell hok).elim
  | loadOwn hp hw hc haf hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hSk hp
      obtain ⟨μ', u', h1, -, hu'⟩ := load_rt hK hc hca rfl haf
      rw [hea] at he; cases he; rw [hcell] at h1; cases h1
      exact opRes_bind (sim_refl _) hb hu'
  | loadPub hp hw hc haf _ hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hSk hp
      obtain ⟨μ', u', h1, -, hu'⟩ := load_rt hK hc hca rfl haf
      rw [hea] at he; cases he; rw [hcell] at h1; cases h1
      exact opRes_bind (sim_refl _) hb hu'
  | loadDev hp hw hc haf _ hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hSk hp
      obtain ⟨μ', u', h1, -, hu'⟩ := load_rt hK hc hca rfl haf
      rw [hea] at he; cases he; rw [hcell] at h1; cases h1
      exact opRes_bind (sim_refl _) hb hu'
  | loadRgn hp hw hc _ haf hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hSk hp
      obtain ⟨μ', u', h1, -, hu'⟩ := load_rt hK hc hca (cs_close_congr σs (cs_adapt _ _)) haf
      rw [hea] at he; cases he; rw [hcell] at h1; cases h1
      exact opRes_bind (sim_refl _) hb hu'
  | loadCap hp hw hc _ _ haf hb =>
      obtain ⟨ra, wa, he, hca⟩ := at_ag hSk hp
      obtain ⟨μ', u', h1, -, hu'⟩ := load_rt hK hc hca (cs_close_congr σs (cs_adapt _ _)) haf
      rw [hea] at he; cases he; rw [hcell] at h1; cases h1
      exact opRes_bind (sim_refl _) hb hu'
  | loadTorn hp hw hc _ hx1 hx2 =>
      rename_i u r _ _
      obtain ⟨ra, wa, he, hca⟩ := at_ag hSk hp
      obtain ⟨μ', u', h1, hu', -⟩ := cell_rt hc hca
      rw [hea] at he; cases he; rw [hcell] at h1; cases h1
      have hfr : ∀ y T b, (y, T, b) ∈ cx.vars → y ≠ x := by
        intro y T b hm' he'; subst he'
        simp only [List.any_eq_false, beq_iff_eq] at hx1; exact hx1 _ hm' rfl
      have hft : ∀ tn ∈ cx.torn, tn.x ≠ x := by
        intro tn hm' he'
        simp only [List.any_eq_false, beq_iff_eq] at hx2; exact hx2 _ hm' he'
      refine ⟨cx, sim_refl _, hfr, hft, .inr ⟨_, rfl, rfl, rfl, ?_⟩⟩
      have had : cs (close σs (adapt r u)) = cs (close σs u) := cs_close_congr σs (cs_adapt _ _)
      exact .inl (hu'.trans had.symm)

/-- (Dev) Past a havoc `.dev` load, the segment continues one fuel lower, `x` bound at the havoc cell type. -/
theorem seg_havoc {p : Prog} {d : Decl} {c : Nat} {σs : List Ty} {x : String} {acq : Bool} {a : At} {e : Expr}
    {env : Env} {t uh : Ty} {pw : Word} (hS : Seg p d c σs (.let_ x (.load acq a) e) env)
    (hea : evalAt env a = some (t, [pw])) (hcell : cellOf t = some (.dev, uh)) (hok : uh.devMemCellOK = true)
    (ws : List Word) :
    Seg p d c σs e ((x, uh, ws) :: env) ∧ segMu p d c e < segMu p d c (.let_ x (.load acq a) e) := by
  obtain ⟨hl, hn, hpr, hc, hsb⟩ := S4Run.plainOp_load acq a
  obtain ⟨hd, hcore, hnd, hfr, hSt, ⟨bs, lits, prs, hb, hN, hL, hPr⟩, hlp⟩ := hS
  obtain ⟨g1, g2, -⟩ := fresh_ext (new := [(x, uh, ws)]) (e' := e) (List.Sublist.refl _) hnd hfr
  refine ⟨⟨hd, (core_let hcore).1, g1, g2, st_bindRes hSt (havoc_res hea hcell hok),
    ⟨bs, lits, prs, by rw [← argBad_let_gen hl hpr hc]; exact hb, envN_cons hN, liveL_let hL, livePN_cons (envN_cons hN) hPr⟩,
    loopPart_map (fun h => by simpa [noTailTo] using h) (fun h => loopQB_let (fun {vs dec nam tup guard} =>
      hsb x e d vs dec nam tup guard) h uh ws) hlp⟩, ?_⟩
  have := fuelOf_let (cf := declFuel p) (self := d.name) (tbl := declTbl p d) (x := x) (e := e) hc (fun _ _ h => by cases h)
  simp only [segMu, this]
  omega

end S4Fuel

namespace S4Hand
open CoreLang CoreTerm CoreTyping TermRun TermSound TermClose TermTv TermSpawnStep TermExtStep TermLiveMach
open TermLiveL3 TermLiveCert TermMain S4Fuel S4Run HandlerS4
open S4Fuel (kindOfP noTailTo LoopPart)
open WeakMem (Arch)

variable {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : Res} {c0 : Cfg}


def InvP (p : Prog) (th : TTh) (d : Decl) (cp : Nat) (ds : List Fr) : Prop := Inv p th d cp ds
def muP (p : Prog) (th : TTh) (d : Decl) (cp : Nat) (ds : List Fr) : Nat := mu p th d cp ds

theorem own_thr {r : LRun (machineH p k arch).L} {i a t : Nat} (hat : a ≤ t) (h : r.lbl t = some (i, .thr)) :
    TermLiveRel.ownStepsH r i a (t + 1) = TermLiveRel.ownStepsH r i a t + 1 := by
  unfold TermLiveRel.ownStepsH
  rw [show t + 1 - a = (t - a) + 1 by omega]
  exact TermLiveRel.ownStepsD_succ_thr (by rw [show a + (t - a) = t by omega]; exact h)

theorem own_other {r : LRun (machineH p k arch).L} {i a t : Nat} (hat : a ≤ t) (h : r.lbl t ≠ some (i, .thr)) :
    TermLiveRel.ownStepsH r i a (t + 1) = TermLiveRel.ownStepsH r i a t := by
  unfold TermLiveRel.ownStepsH
  rw [show t + 1 - a = (t - a) + 1 by omega]
  exact TermLiveRel.ownStepsD_succ_other (by rw [show a + (t - a) = t by omega]; exact h)

theorem depthAt_of {c : Cfg} {i : Nat} {th : TTh} (h : c.ths[i]? = some th) : depthAt c i = th.stack.length := by
  simp [depthAt, h]

theorem lbl_dec (l : Nat × Lbl) (i : Nat) : l = (i, .thr) ∨ l ≠ (i, .thr) :=
  match decEq l (i, .thr) with
  | isTrue h => .inl h
  | isFalse h => .inr h

/-! ### One move of the machine, seen from thread `i` -/

/-- A move that is not `i`'s own thread move keeps `i`'s term, environment and stack (`i` not parked). -/
theorem other_move {c c' : Cfg} {l : Nat × Lbl} {i : Nat} {th : TTh} (hm : mstepE p k arch c l c')
    (hth : c.ths[i]? = some th) (hl : l ≠ (i, .thr)) (hpk : ∀ x a e, th.term ≠ .let_ x (.ext .park a) e) :
    ∃ th', c'.ths[i]? = some th' ∧ th'.term = th.term ∧ th'.env = th.env ∧ th'.stack = th.stack ∧
      th'.σs = th.σs ∧ th'.nalloc = th.nalloc := by
  obtain ⟨j, lb⟩ := l
  match Nat.decEq j i with
  | isFalse hj =>
    obtain ⟨th', h1, h2, h3, h4, -, h5, h6⟩ := TermLiveRel.mstepE_get_other_nalloc hm hth hj
    exact ⟨th', h1, h2, h3, h4, h5, h6⟩
  | isTrue hj =>
    subst hj
    cases lb with
    | thr => exact absurd rfl hl
    | prom =>
      obtain ⟨a, v, w, -, -, -, rfl⟩ := hm
      exact ⟨_, promise_ths hth a v w, rfl, rfl, rfl, rfl, rfl⟩
    | env =>
      obtain ⟨x, a, e, th0, rt, ws, h1, h2, -⟩ := spuriousWake_elim hm
      rw [hth] at h1; cases h1; exact absurd h2 (hpk x a e)

/-- `other_move` for `machineH` moves: a havoc move of another thread keeps thread `i`. -/
theorem other_moveH {c c' : Cfg} {l : Nat × Lbl} {i : Nat} {th : TTh} (hm : mstepH p k arch c l c')
    (hth : c.ths[i]? = some th) (hl : l ≠ (i, .thr)) (hpk : ∀ x a e, th.term ≠ .let_ x (.ext .park a) e) :
    ∃ th', c'.ths[i]? = some th' ∧ th'.term = th.term ∧ th'.env = th.env ∧ th'.stack = th.stack ∧
      th'.σs = th.σs ∧ th'.nalloc = th.nalloc := by
  rcases mstepH_cases hm with hm | ⟨hl2, hh, -⟩
  · exact other_move hm hth hl hpk
  · obtain ⟨j, lb⟩ := l
    have hj : i ≠ j := by
      rintro rfl
      have hlb : lb = .thr := hl2
      subst hlb
      exact hl rfl
    obtain ⟨_, _, -, -, -, -, ho, -⟩ := hh.stF
    exact ⟨th, by rw [ho i hj]; exact hth, rfl, rfl, rfl, rfl, rfl⟩

/-- The invoking term: a call of `h`, a `callc` of a code word naming `h` (any code reference whose label selects `h`,
as the step does), or a tail call of a loop-free `h`. -/
def EntryTerm (p : Prog) (th : TTh) (h : Decl) (lp : Option Nat) : Prop :=
  ((∃ x is a ts e, th.term = .let_ x (.call h.name is a ts) e) ∨
   (∃ x fa a e tf w ca t, th.term = .let_ x (.callc fa a) e ∧ evalAt th.env fa = some (tf, [w]) ∧
      w.val = .loc ca t ∧ p[ca.label]? = some h)) ∨
  (lp = none ∧ ∃ is a ts, th.term = .tail h.name is a ts)

/-- A thread move from a call, `callc` or tail term is a thread step (no spawn, no extern). -/
theorem thr_steps {c c' : Cfg} {i : Nat} {th : TTh} (hm : mstepE p k arch c (i, .thr) c') (hth : c.ths[i]? = some th)
    (hn : ∀ x op e, th.term = .let_ x op e → (∃ g is a ts, op = .call g is a ts) ∨ ∃ g a, op = .callc g a) :
    c' ∈ threadSteps p k arch c i := by
  rcases hm with ⟨h1, -⟩ | (⟨x, f, a, T, ts, e, th0, rt, ws, h1, h2, -⟩ | ⟨x, f, is, a, T, ts, e, th0, d, rt, ws, h1, h2, -⟩) |
      ⟨x, n, a, e, th0, rt, ws, rs, h1, h2, -⟩
  · exact h1
  all_goals (rw [hth] at h1; cases h1; rcases hn _ _ _ h2 with ⟨_, _, _, _, h⟩ | ⟨_, _, h⟩ <;> cases h)

/-- A `machineH` thread move from a term that is not a havoc term is a `machineE` move. -/
theorem mstepE_of_H {c c' : Cfg} {i : Nat} {th : TTh} (hm : mstepH p k arch c (i, .thr) c')
    (hth : c.ths[i]? = some th) (hn : ¬ HavocT th.term) (hna : ¬ AllocT th.term) :
    mstepE p k arch c (i, .thr) c' := by
  rcases mstepH_cases hm with h | ⟨-, hh, -⟩
  · exact h
  · have hh' : HavocStep k arch c i c' := hh
    rcases hh'.havocT hth with h | h
    · exact absurd h hn
    · exact absurd h.1 hna

theorem entry_notHavoc {th : TTh} {h : Decl} {lp : Option Nat} (hc : EntryTerm p th h lp) : ¬ HavocT th.term := by
  unfold EntryTerm at hc
  rcases hc with (⟨_, _, _, _, _, ht⟩ | ⟨_, _, _, _, _, _, _, _, ht, -⟩) | ⟨-, _, _, _, ht⟩ <;> rw [ht] <;>
    intro hx <;> exact hx

/-- (Lend) An invoking term is not an allocating extern. -/
theorem entry_notAlloc {th : TTh} {h : Decl} {lp : Option Nat} (hc : EntryTerm p th h lp) : ¬ AllocT th.term := by
  unfold EntryTerm at hc
  rintro ⟨_, _, _, _, hA, -⟩
  rcases hc with (⟨_, _, _, _, _, ht⟩ | ⟨_, _, _, _, _, _, _, _, ht, -⟩) | ⟨-, _, _, _, ht⟩ <;> rw [ht] at hA <;>
    cases hA

theorem fuelOf_pos (cf : String → Nat) (self : String) (tbl : RSkel.Tbl) (e : Expr) : 1 ≤ fuelOf cf self tbl e := by
  cases e <;> simp only [fuelOf] <;> (try split) <;> omega

theorem mu_pos (th : TTh) (d : Decl) (cp : Nat) (ds : List Fr) : 1 ≤ muP p th d cp ds := by
  have := fuelOf_pos (declFuel p) d.name (declTbl p d) th.term
  simp only [muP, mu, segMu]; omega

/-- Each pending frame of the invocation costs at least one fuel. -/
theorem frames_len : ∀ (ds : List Fr) (st : List Frame), FramesOK p ds st → ds.length ≤ framesMu p ds st
  | [], _, _ => Nat.zero_le _
  | (d, c) :: ds, fr :: frs, h => by
      have h1 := frames_len ds frs h.2
      have h2 := fuelOf_pos (declFuel p) d.name (declTbl p d) fr.body
      simp only [framesMu, segMu, List.length_cons]; omega
  | _ :: _, [], h => by simp [FramesOK] at h

theorem seg_not_park {d : Decl} {c : Nat} {σs : List Ty} {e : Expr} {env : Env} (hS : Seg p d c σs e env) :
    ∀ x a e', e ≠ .let_ x (.ext .park a) e' := by
  rintro x a e' rfl
  have h := hS.2.1
  simp [restrictedCoreOK] at h

/-- (Lend) A thread in a restricted segment is never at an allocating extern (`restrictedCoreOK` refuses
every mapping extern, and an allocating extern is a mapping one). -/
theorem seg_not_alloc {d : Decl} {c : Nat} {σs : List Ty} {e : Expr} {env : Env} (hS : Seg p d c σs e env) :
    ¬ AllocT e := by
  rintro ⟨x, n, a, e', rfl, hn⟩
  have h := hS.2.1
  simp [restrictedCoreOK, CoreTerm.ExtName.isMapping_of_isAlloc hn] at h

/-- An own move of `i` inside an invocation: a return at the entry level, or `Inv` kept with a smaller measure. -/
theorem own_move (hT : ProgT p) (hR : RestrictedCoreProg p) {c c' : Cfg} {i : Nat} {th : TTh} {E : TEnv}
    {Tot : Res} {d : Decl} {cc : Nat} {ds : List Fr} (hth : c.ths[i]? = some th) (hre : ThInvRE p E th Tot)
    (hI : InvP p th d cc ds) (hm : mstepE p k arch c (i, .thr) c') :
    (ds = [] ∧ ∃ th', c'.ths[i]? = some th' ∧ th'.stack.length + 1 = th.stack.length) ∨
    ∃ th' d' cc' ds', c'.ths[i]? = some th' ∧ InvP p th' d' cc' ds' ∧ muP p th' d' cc' ds' < muP p th d cc ds ∧
      ds'.length + th.stack.length = ds.length + th'.stack.length := by
  have hcore := hI.1.2.1
  rcases hm with ⟨h1, -⟩ | (⟨x, f, a, T, ts, e, th0, rt, ws, h1, h2, -⟩ | ⟨x, f, is, a, T, ts, e, th0, d0, rt, ws, h1, h2, -⟩) |
      ⟨x, nn, a, e, th0, rt, ws, rs, h1, h2, -, -, -, -, -, rfl⟩
  · obtain ⟨rr, hrr, -, hget⟩ := TermLiveRel.threadSteps_rec hth h1
    rcases step_dec hT hR rfl hre hI rr hrr with ⟨hds, -, hlen⟩ | ⟨d', c1, ds', hI', hlt, hlen⟩
    · exact .inl ⟨hds, rr.2.2, hget, hlen⟩
    · exact .inr ⟨rr.2.2, d', c1, ds', hget, hI', hlt, hlen⟩
  all_goals rw [hth] at h1; cases h1; rw [h2] at hcore
  · simp [restrictedCoreOK, opAllocates] at hcore
  · simp [restrictedCoreOK, opAllocates] at hcore
  have hcur : nn ≠ .current := by rintro rfl; simp [restrictedCoreOK] at hcore
  rcases wake_get (extCfg c i th x nn e ws rs) i (relView th.vs) nn ws i with hw | ⟨th1, u, hw1, hw2⟩
  · rw [extCfg_ths_self hth x nn e ws rs hcur] at hw
    refine .inr ⟨_, d, cc, ds, hw, ?_⟩
    exact ⟨(ext_dec hI h2 (by rfl) (by rfl) (by rfl) (by rfl)).1, (ext_dec hI h2 (by rfl) (by rfl) (by rfl) (by rfl)).2, rfl⟩
  · rw [extCfg_ths_self hth x nn e ws rs hcur] at hw1
    cases hw1
    refine .inr ⟨_, d, cc, ds, hw2, ?_⟩
    exact ⟨(ext_dec hI h2 (by rfl) (by rfl) (by rfl) (by rfl)).1, (ext_dec hI h2 (by rfl) (by rfl) (by rfl) (by rfl)).2, rfl⟩

/-- (Dev) An own havoc move inside an invocation keeps `Inv` (same frames) with a smaller measure, and `nalloc`. -/
theorem havoc_own {c c' : Cfg} {i : Nat} {th : TTh} {E : TEnv} {Tot : Res} {d : Decl} {cc : Nat} {ds : List Fr}
    (hth : c.ths[i]? = some th) (hre : ThInvRE p E th Tot) (hI : InvP p th d cc ds) (hh : HavocStep k arch c i c') :
    ∃ th', c'.ths[i]? = some th' ∧ InvP p th' d cc ds ∧ muP p th' d cc ds < muP p th d cc ds ∧
      th'.stack = th.stack ∧ th'.nalloc = th.nalloc := by
  rcases TermTyped.havoc_shape hth (TermSound.ThInvRE.thInvE hre) hh with
    ⟨x, acq, a, e, t, u, pw, ws, ht, hea, hcell, hok, -, rfl⟩ | hA
  rotate_left
  · obtain ⟨th0, hth0, hT0⟩ := hA.allocT
    rw [hth] at hth0; cases hth0
    exact absurd hT0 (seg_not_alloc hI.1)
  obtain ⟨hS, hfr⟩ := hI
  rw [ht] at hS
  obtain ⟨hS', hlt⟩ := S4Fuel.seg_havoc hS hea hcell hok ws
  refine ⟨{ th with term := e, env := (x, u, ws) :: th.env }, TermCert.arr_set hth, ⟨hS', hfr⟩, ?_, rfl, rfl⟩
  simp only [muP, mu, ht]
  omega

/-- `own_move` for `machineH` moves. -/
theorem own_moveH (hT : ProgT p) (hR : RestrictedCoreProg p) {c c' : Cfg} {i : Nat} {th : TTh} {E : TEnv}
    {Tot : Res} {d : Decl} {cc : Nat} {ds : List Fr} (hth : c.ths[i]? = some th) (hre : ThInvRE p E th Tot)
    (hI : InvP p th d cc ds) (hm : mstepH p k arch c (i, .thr) c') :
    (ds = [] ∧ ∃ th', c'.ths[i]? = some th' ∧ th'.stack.length + 1 = th.stack.length) ∨
    ∃ th' d' cc' ds', c'.ths[i]? = some th' ∧ InvP p th' d' cc' ds' ∧ muP p th' d' cc' ds' < muP p th d cc ds ∧
      ds'.length + th.stack.length = ds.length + th'.stack.length := by
  rcases mstepH_cases hm with hm | ⟨-, hh, -⟩
  · exact own_move hT hR hth hre hI hm
  · obtain ⟨th', hget, hI', hlt, hst, -⟩ := havoc_own hth hre hI hh
    exact .inr ⟨th', d, cc, ds, hget, hI', hlt, by rw [hst]⟩

/-- `S4NoAlloc.own_move_nalloc` for `machineH` moves (a havoc move keeps `nalloc`). -/
theorem own_nallocH (hT : ProgT p) {c c' : Cfg} {i : Nat} {th : TTh} {d : Decl} {cc : Nat}
    (hth : c.ths[i]? = some th) (hS : Seg p d cc th.σs th.term th.env) (hm : mstepH p k arch c (i, .thr) c') :
    ∃ th', c'.ths[i]? = some th' ∧ th'.nalloc = th.nalloc := by
  rcases mstepH_cases hm with hm | ⟨-, hh, -⟩
  · exact S4NoAlloc.own_move_nalloc hT hth hS hm
  · have hh' : HavocStep k arch c i c' := hh
    obtain ⟨th0, th1, h0, h1, -, -, -, hna, -⟩ :=
      hh'.st_noAlloc fun th2 h2 => by rw [hth] at h2; cases h2; exact seg_not_alloc hS
    rw [hth] at h0; cases h0
    exact ⟨th1, h1, hna⟩

/-- The caller's `call` instantiation is well-kinded (its `ThInvRE` typing and frame kinds). -/
theorem entryK_caller_call {E : TEnv} {Tot : Res} {th : TTh} {x f : String} {is : List String} {a : At}
    {ts : List Ty} {e : Expr} {d : Decl} (hre : ThInvRE p E th Tot) (ht : th.term = .let_ x (.call f is a ts) e)
    (hd : p.find? (·.name == f) = some d) : EntryK d (ts.map (close th.σs)).reverse := by
  obtain ⟨ρ, η, cx, Rf, Rs, -, hE, hTK, -, hi, -⟩ := hre
  have hTy := hTK.1
  rw [ht] at hTy
  cases hTy with
  | let_ hop _ =>
    cases hop with
    | call hf hinst _ _ _ _ =>
      rw [find_ok hf] at hd; cases hd
      exact entryK_call hi.1.2.2.2.2.2.1 hi.1.2.2.2.2.1 hinst

theorem entryK_caller_tail {E : TEnv} {Tot : Res} {th : TTh} {f : String} {is : List String} {a : At}
    {ts : List Ty} {d : Decl} (hre : ThInvRE p E th Tot) (ht : th.term = .tail f is a ts)
    (hd : p.find? (·.name == f) = some d) : EntryK d (ts.map (close th.σs)).reverse := by
  obtain ⟨ρ, η, cx, Rf, Rs, -, hE, hTK, -, hi, -⟩ := hre
  have hTy := hTK.1
  rw [ht] at hTy
  cases hTy with
  | tail hf hinst _ _ _ _ =>
    rw [find_ok hf] at hd; cases hd
    exact entryK_call hi.1.2.2.2.2.2.1 hi.1.2.2.2.2.1 hinst

/-- A `callc` callee is monomorphic (the code word's `VR`). -/
theorem tp_caller_callc {E : TEnv} {th : TTh} {Tot : Res} {x : String} {fa a : At} {e : Expr} {tf : Ty} {w : Word}
    {ca : WeakMem.Address} {t : Nat} {d : Decl} (hre : ThInvRE p E th Tot) (ht : th.term = .let_ x (.callc fa a) e)
    (hev : evalAt th.env fa = some (tf, [w])) (hw : w.val = .loc ca t) (hd : p[ca.label]? = some d) : d.tparams = [] := by
  obtain ⟨ρ, η, cx, Rf, Rs, -, hE, hTK, -, hi, -⟩ := hre
  have hTy := hTK.1
  rw [ht] at hTy
  cases hTy with
  | let_ hop he =>
    cases hop with
    | @callc c₁ _ _ _ _ tf' σ τ t htf hc hu _ hsub hb =>
      cases fa with
      | lit n => simp [Cx.peek, pure, Except.pure] at htf; subst htf; simp [codeOf] at hc
      | unit => simp [Cx.peek, pure, Except.pure] at htf; subst htf; simp [codeOf] at hc
      | var y =>
        obtain ⟨rt, ws, hl, hvr, -⟩ := hi.1.2.1 y _ (peek_var htf)
        simp only [evalAt] at hev
        rw [hev] at hl; cases hl
        cases tf' with
        | code σ' τ' k =>
          obtain ⟨i', d', hws, hd', -, htp, -⟩ := hvr
          simp only [List.map_cons, List.map_nil, hw, List.cons.injEq, and_true, WeakMem.Val.loc.injEq] at hws
          obtain ⟨rfl, rfl⟩ := hws
          have hd0 : p[i']? = some d := hd
          rw [hE.1, hd0] at hd'; cases hd'
          exact htp
        | _ => simp [codeOf] at hc

theorem entry_fin (hR : RestrictedCoreProg p) {d : Decl} (hd : p.find? (·.name == d.name) = some d) {f s : Nat}
    {ro : Bool} {lp : Option Nat} (hkd : d.kind = .restricted f s ro lp) {th' : TTh} {σs : List Ty} {ws : List Word}
    (hK : EntryK d σs) (hterm : th'.term = d.body) (hσ : th'.σs = σs) (henv : th'.env = [(d.arg, close σs d.argTy, ws)])
    (hL : ∀ B, lp = some B → LoopQB d B d.body [(d.arg, close σs d.argTy, ws)]) :
    ∃ cc, InvP p th' d cc [] ∧ muP p th' d cc [] ≤ f := by
  obtain ⟨cc, hS0, hle⟩ := seg_entry hR hd hkd hK hL
  have hdf : declFuel p d.name = f := by simp [declFuel, hd, hkd]
  refine ⟨cc, ⟨by rw [hterm, henv, hσ]; exact hS0, by simp [FramesOK]⟩, ?_⟩
  simp [muP, mu, framesMu, hterm]; omega

theorem entry_tstep (hT : ProgT p) (hR : RestrictedCoreProg p) {g : G} {mem : WeakMem.Memory}
    {pairs : List WeakMem.Ts} {th : TTh} {E : TEnv} {Tot : Res} (hg : g.p = p) (hre : ThInvRE p E th Tot) {fn : String}
    (hAQ : ArgQ p th.stack.length fn th.term th.env) {h : Decl} (hh : h ∈ p) {f s : Nat} {ro : Bool}
    {lp : Option Nat} (hkd : h.kind = .restricted f s ro lp) (hc : EntryTerm p th h lp) :
    ∀ rr ∈ tstep g mem pairs th, ∃ cc, InvP p rr.2.2 h cc [] ∧ muP p rr.2.2 h cc [] ≤ f := by
  intro rr hrr
  have hsh := restrictedCoreProg_shape hR
  unfold EntryTerm at hc
  rcases hc with (⟨x, is, a, ts, e, ht⟩ | ⟨x, fa, a, e, tf, w, ca, t, ht, hevf, hw, hpj⟩) | ⟨hlp, is, a, ts, ht⟩
  · simp only [tstep, ht, ol, Option.mem_toList, Option.map_eq_some_iff, Option.bind_eq_some_iff] at hrr
    obtain ⟨th', ⟨fr, hfrm, hen⟩, rfl⟩ := hrr
    obtain ⟨d0, t0, ws, hd0, -, hev, hterm, henv⟩ := enter_body hen
    rw [hg] at hd0
    have hdh := find_name_eq hR.1 hh hd0
    subst hdh
    have hQ := entryOK_arg hT hsh hg hre hAQ (Or.inl ⟨x, is, e, ht⟩) hen
    exact entry_fin hR hd0 hkd (by rw [S4Fuel.enter_σs hen]; exact entryK_caller_call (th := th) hre ht hd0) hterm rfl henv fun B hB => by
      subst hB; have := hQ _ hd0 _ _ _ B hkd; rwa [hterm, henv] at this
  · simp only [tstep, ht, hevf, hw, hg, hpj, ol, Option.mem_toList, Option.map_eq_some_iff,
      Option.bind_eq_some_iff] at hrr
    obtain ⟨th', ⟨fr, hfrm, hen⟩, rfl⟩ := hrr
    obtain ⟨d2, t0, ws, hd2, -, hev, hterm, henv⟩ := enter_body hen
    rw [hg] at hd2
    have hdh := find_name_eq hR.1 hh hd2
    subst hdh
    have hKE : EntryK d2 th'.σs := by
      rw [S4Fuel.enter_σs hen]; simpa using entryK_nil (tp_caller_callc hre ht hevf hw hpj)
    exact entry_fin hR hd2 hkd hKE hterm rfl henv fun B hB => by
      subst hB; exact absurd hkd (callc_nl hT hsh hre ht hevf hw hpj f s ro B)
  · simp only [tstep, ht, ol, Option.mem_toList, Option.map_eq_some_iff] at hrr
    obtain ⟨th', hen, rfl⟩ := hrr
    obtain ⟨d0, t0, ws, hd0, -, hev, hterm, henv⟩ := enter_body hen
    rw [hg] at hd0
    have hdh := find_name_eq hR.1 hh hd0
    subst hdh
    exact entry_fin hR hd0 hkd (by rw [S4Fuel.enter_σs hen]; exact entryK_caller_tail (th := th) hre ht hd0) hterm rfl henv
      fun B hB => by rw [hlp] at hB; cases hB

theorem entry_move (hT : ProgT p) (hR : RestrictedCoreProg p) {c c' : Cfg} {i : Nat} {th : TTh} {E : TEnv}
    {Tot : Res} (hm : mstepE p k arch c (i, .thr) c') (hth : c.ths[i]? = some th) (hre : ThInvRE p E th Tot)
    {fn : String} (hAQ : ArgQ p th.stack.length fn th.term th.env) {h : Decl} (hh : h ∈ p) {f s : Nat} {ro : Bool}
    {lp : Option Nat} (hkd : h.kind = .restricted f s ro lp) (hc : EntryTerm p th h lp) :
    ∃ th' cc, c'.ths[i]? = some th' ∧ InvP p th' h cc [] ∧ muP p th' h cc [] ≤ f := by
  have hn : ∀ x op e, th.term = .let_ x op e → (∃ g is a ts, op = .call g is a ts) ∨ ∃ g a, op = .callc g a := by
    intro x op e h1
    unfold EntryTerm at hc
    rcases hc with (⟨_, _, _, _, _, ht⟩ | ⟨_, _, _, _, _, _, _, _, ht, -⟩) | ⟨-, _, _, _, ht⟩ <;> rw [ht] at h1 <;>
      cases h1
    · exact .inl ⟨_, _, _, _, rfl⟩
    · exact .inr ⟨_, _, rfl⟩
  obtain ⟨rr, hrr, -, hget⟩ := TermLiveRel.threadSteps_rec hth (thr_steps hm hth hn)
  obtain ⟨cc, h1, h2⟩ := entry_tstep hT hR rfl hre hAQ hh hkd hc rr hrr
  exact ⟨rr.2.2, cc, hget, h1, h2⟩

/-- Thread `i` at `c` is inside an invocation entered at stack depth `base`, with measure at most `b`. -/
def PIn (p : Prog) (c : Cfg) (i base b : Nat) : Prop :=
  ∃ th d cc ds, c.ths[i]? = some th ∧ InvP p th d cc ds ∧ ds.length + base = th.stack.length ∧ muP p th d cc ds ≤ b

/-- **Entry.** Right after an invoking move, `i` is inside the invocation with measure at most `f`. `ThInvRE` at the
invoking pre-state is `thInvRE_machine`; the caller's `ArgQ` (for the callee's `LoopQB`) is the ghost `gq_runH`. -/
theorem entry (O : ObligationsFX p k arch (SpH p k arch c0) Init (fun _ => True) c0) (hk : k.storeDepRts = true)
    (h0 : InitOK p k arch Init (fun _ => True) c0) (hR : RestrictedCoreProg p) (hS : StartCallsOK p c0)
    {h : Decl} (hh : h ∈ p) {f s : Nat} {ro : Bool} {lp : Option Nat} (hkd : h.kind = .restricted f s ro lp)
    {r : LRun (machineH p k arch).L} (hr : (machineH p k arch).Run r) (hs : r.cfg 0 = c0) {i n : Nat}
    (he : InvokesH p r i h n) : PIn p (r.cfg (n + 1)) i (depthAt (r.cfg (n + 1)) i) f := by
  obtain ⟨hl, hc⟩ := he
  obtain ⟨th, hth, hc'⟩ : ∃ th, (r.cfg n).ths[i]? = some th ∧ EntryTerm p th h lp := by
    rcases hc with ⟨⟨th, hth, hcd⟩, -⟩ | ⟨⟨f', s', ro', hk'⟩, ⟨th, hth, hts⟩, -⟩
    · exact ⟨th, hth, .inl hcd⟩
    · exact ⟨th, hth, .inr ⟨(DeclKind.restricted.inj (hkd.symm.trans hk')).2.2.2, hts⟩⟩
  obtain ⟨Eg, Tot, H⟩ := thInvRE_machine O hk h0 hr hs n
  obtain ⟨S, hre⟩ := H i th hth
  have hrun := machineH_run_stepsE hr n
  rw [hs] at hrun
  obtain ⟨_gs, _hgs, _hfq, fn, _hqd, hAQ⟩ := gq_runH O hk h0 hR hS hrun i th hth
  have hmv : mstepE p k arch (r.cfg n) (i, .thr) (r.cfg (n + 1)) :=
    mstepE_of_H (by have := hr n; rw [hl] at this; exact this) hth (entry_notHavoc hc') (entry_notAlloc hc')
  obtain ⟨th', cc, hget, hI, hmu⟩ := entry_move O.typed hR hmv hth hre hAQ hh hkd hc'
  exact ⟨th', h, cc, [], hget, hI, by simp [depthAt_of hget], hmu⟩

/-! ### The run: `ThInvRE` at each pre-state from `thInvRE_machine` -/

/-- **Core.** Inside the window, own moves after the invoking move plus the measure stay at most `f`. -/
theorem core (O : ObligationsFX p k arch (SpH p k arch c0) Init (fun _ => True) c0) (hk : k.storeDepRts = true)
    (h0 : InitOK p k arch Init (fun _ => True) c0) (hR : RestrictedCoreProg p)
    {r : LRun (machineH p k arch).L} (hr : (machineH p k arch).Run r) (hs : r.cfg 0 = c0) {i n f m : Nat}
    (hE : PIn p (r.cfg (n + 1)) i (depthAt (r.cfg (n + 1)) i) f) (hin : InsideUntil r i n m) (d : Nat)
    (hd : n + 1 + d ≤ m) : TermLiveRel.ownStepsH r i (n + 1) (n + 1 + d) ≤ f ∧
      (n + 1 + d < m → PIn p (r.cfg (n + 1 + d)) i (depthAt (r.cfg (n + 1)) i)
        (f - TermLiveRel.ownStepsH r i (n + 1) (n + 1 + d))) := by
  induction d with
  | zero =>
    have h00 : TermLiveRel.ownStepsH r i (n + 1) (n + 1 + 0) = 0 := by
      simp [TermLiveRel.ownStepsH, TermLiveRel.ownStepsDH]
    rw [h00, Nat.sub_zero]
    exact ⟨Nat.zero_le _, fun _ => hE⟩
  | succ d ih =>
    obtain ⟨hle, hP⟩ := ih (by omega)
    obtain ⟨th, D, cc, ds, hth, hI, hlen, hmu⟩ := hP (by omega)
    have hpos := mu_pos (p := p) th D cc ds
    -- the invariant `ThInvRE` at the pre-state `r.cfg (n + 1 + d)`
    obtain ⟨Eg, Tot, H⟩ := thInvRE_machine O hk h0 hr hs (n + 1 + d)
    obtain ⟨S, hre⟩ := H i th hth
    have hmv := hr (n + 1 + d)
    show TermLiveRel.ownStepsH r i (n + 1) (n + 1 + d + 1) ≤ f ∧ (n + 1 + d + 1 < m →
      PIn p (r.cfg (n + 1 + d + 1)) i _ (f - TermLiveRel.ownStepsH r i (n + 1) (n + 1 + d + 1)))
    cases hl : r.lbl (n + 1 + d) with
    | none =>
      rw [hl] at hmv
      have hc : r.cfg (n + 1 + d + 1) = r.cfg (n + 1 + d) := hmv
      rw [own_other (by omega) (by rw [hl]; intro h; cases h), hc]
      exact ⟨hle, fun _ => ⟨th, D, cc, ds, hth, hI, hlen, hmu⟩⟩
    | some l =>
      rw [hl] at hmv
      have hm : mstepH p k arch (r.cfg (n + 1 + d)) l (r.cfg (n + 1 + d + 1)) := hmv
      rcases lbl_dec l i with rfl | hne
      · rw [own_thr (by omega) hl]
        refine ⟨by omega, fun hlt => ?_⟩
        rcases own_moveH O.typed hR hth hre hI hm with ⟨hds, th', hget, hl'⟩ |
            ⟨th', D', cc', ds', hget, hI', hlt', hlen'⟩
        · subst hds
          simp only [List.length_nil, Nat.zero_add] at hlen
          refine (hin (n + 1 + d + 1) (by omega) hlt (Or.inl ?_)).elim
          rw [depthAt_of hget]
          omega
        · exact ⟨th', D', cc', ds', hget, hI', by omega, by omega⟩
      · rw [own_other (by omega) (by rw [hl]; exact fun h => hne (Option.some.inj h))]
        obtain ⟨th', hget, ht', he', hs', hσ', -⟩ := other_moveH hm hth hne (seg_not_park hI.1)
        refine ⟨hle, fun _ => ⟨th', D, cc, ds, hget, ⟨by rw [ht', he', hσ']; exact hI.1, by rw [hs']; exact hI.2⟩,
          by rw [hs']; exact hlen, by simp only [muP, mu, ht', hs']; exact hmu⟩⟩

theorem fuel_le (O : ObligationsFX p k arch (SpH p k arch c0) Init (fun _ => True) c0) (hk : k.storeDepRts = true)
    (h0 : InitOK p k arch Init (fun _ => True) c0) (hR : RestrictedCoreProg p) (hS : StartCallsOK p c0)
    {h : Decl} (hh : h ∈ p) {f s : Nat} {ro : Bool} {lp : Option Nat} (hkd : h.kind = .restricted f s ro lp)
    {r : LRun (machineH p k arch).L} (hr : (machineH p k arch).Run r) (hs : r.cfg 0 = c0) {i n : Nat}
    (he : InvokesH p r i h n) (m : Nat) (hin : InsideUntil r i n m) : TermLiveRel.ownStepsH r i (n + 1) m ≤ f := by
  rcases Nat.lt_or_ge m (n + 1) with hm | hm
  · simp [TermLiveRel.ownStepsH, Nat.sub_eq_zero_of_le (Nat.le_of_lt hm), TermLiveRel.ownStepsDH]
  · have := (core O hk h0 hR hr hs (entry O hk h0 hR hS hh hkd hr hs he) hin (m - (n + 1)) (by omega)).1
    rwa [show n + 1 + (m - (n + 1)) = m by omega] at this

theorem depth_le (O : ObligationsFX p k arch (SpH p k arch c0) Init (fun _ => True) c0) (hk : k.storeDepRts = true)
    (h0 : InitOK p k arch Init (fun _ => True) c0) (hR : RestrictedCoreProg p) (hS : StartCallsOK p c0)
    {h : Decl} (hh : h ∈ p) {f s : Nat} {ro : Bool} {lp : Option Nat} (hkd : h.kind = .restricted f s ro lp)
    {r : LRun (machineH p k arch).L} (hr : (machineH p k arch).Run r) (hs : r.cfg 0 = c0) {i n : Nat}
    (he : InvokesH p r i h n) (m : Nat) (hnm : n ≤ m) (hin : InsideUntil r i n (m + 1)) :
    depthAt (r.cfg m) i ≤ depthAt (r.cfg (n + 1)) i + f := by
  rcases Nat.lt_or_ge n m with hm | hm
  · obtain ⟨th, D, cc, ds, hth, hI, hlen, hmu⟩ :=
      (core O hk h0 hR hr hs (entry O hk h0 hR hS hh hkd hr hs he) hin (m - (n + 1)) (by omega)).2 (by omega)
    rw [show n + 1 + (m - (n + 1)) = m by omega] at hth
    have h1 := frames_len ds th.stack hI.2
    rw [depthAt_of hth]
    simp only [muP, mu] at hmu
    omega
  · obtain rfl : m = n := by omega
    rcases he with ⟨-, ⟨-, hd⟩ | ⟨-, -, hd⟩⟩ <;> omega

/-- **No allocation, run level.** From the state after the invoking move to the end of the window (the return state
included), thread `i` exists and its allocation count stays the value it had after the invoking move. -/
theorem nalloc_run (O : ObligationsFX p k arch (SpH p k arch c0) Init (fun _ => True) c0) (hk : k.storeDepRts = true)
    (h0 : InitOK p k arch Init (fun _ => True) c0) (hR : RestrictedCoreProg p) (hS : StartCallsOK p c0)
    {h : Decl} (hh : h ∈ p) {f s : Nat} {ro : Bool} {lp : Option Nat} (hkd : h.kind = .restricted f s ro lp)
    {r : LRun (machineH p k arch).L} (hr : (machineH p k arch).Run r) (hs : r.cfg 0 = c0) {i n : Nat}
    (he : InvokesH p r i h n) (m : Nat) (hin : InsideUntil r i n m) :
    ∃ th0, (r.cfg (n + 1)).ths[i]? = some th0 ∧
      ∀ t, n + 1 ≤ t → t ≤ m → ∃ th, (r.cfg t).ths[i]? = some th ∧ th.nalloc = th0.nalloc := by
  have hE := entry O hk h0 hR hS hh hkd hr hs he
  obtain ⟨th0, -, -, -, hth0, -⟩ := entry O hk h0 hR hS hh hkd hr hs he
  refine ⟨th0, hth0, fun t h1 h2 => ?_⟩
  obtain ⟨d, rfl⟩ : ∃ d, t = n + 1 + d := ⟨t - (n + 1), by omega⟩
  clear h1
  induction d with
  | zero => exact ⟨th0, hth0, rfl⟩
  | succ d ih =>
    obtain ⟨thd, hthd, hnd⟩ := ih (by omega)
    obtain ⟨th, D, cc, ds, hth, hI, -, -⟩ := (core O hk h0 hR hr hs hE hin d (by omega)).2 (by omega)
    rw [hthd] at hth
    cases hth
    show ∃ th, (r.cfg (n + 1 + d + 1)).ths[i]? = some th ∧ th.nalloc = th0.nalloc
    have hmv := hr (n + 1 + d)
    cases hl : r.lbl (n + 1 + d) with
    | none =>
      rw [hl] at hmv
      have hc : r.cfg (n + 1 + d + 1) = r.cfg (n + 1 + d) := hmv
      exact ⟨thd, by rw [hc]; exact hthd, hnd⟩
    | some l =>
      rw [hl] at hmv
      have hm : mstepH p k arch (r.cfg (n + 1 + d)) l (r.cfg (n + 1 + d + 1)) := hmv
      rcases lbl_dec l i with rfl | hne
      · obtain ⟨th', hget, hna⟩ := own_nallocH O.typed hthd hI.1 hm
        exact ⟨th', hget, hna.trans hnd⟩
      · obtain ⟨th', hget, -, -, -, -, hna⟩ := other_moveH hm hthd hne (seg_not_park hI.1)
        exact ⟨th', hget, hna.trans hnd⟩

end S4Hand

namespace HandlerS4
open CoreLang CoreTerm TermRun TermSpawnStep TermExtStep TermLiveMach TermLiveL3 TermLiveCert
open TermSound (StartCallsOK)
open WeakMem (Arch)
/-- The companion of `handler_fuel` over `machineH` runs (`machineE` plus havoc moves of device cells). -/
theorem handler_fuel_H {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : TermSound.Res} {c0 : Cfg}
    (O : TermMain.ObligationsFX p k arch (fun c c' => TermSpawnStep.TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0) (hk : k.storeDepRts = true) (h0 : TermMain.InitOK p k arch Init (fun _ => True) c0)
    (hR : RestrictedCoreProg p) (hS : StartCallsOK p c0)
    {h : Decl} (hh : h ∈ p) {f s : Nat} {ro : Bool} {lp : Option Nat} (hkd : h.kind = .restricted f s ro lp)
    (r : LRun (machineH p k arch).L) (hr : (machineH p k arch).Run r) (hs : r.cfg 0 = c0)
    {i n : Nat} (he : InvokesH p r i h n) (m : Nat) (hin : InsideUntil r i n m) :
    TermLiveRel.ownStepsH r i (n + 1) m ≤ f := by
  exact S4Hand.fuel_le O hk h0 hR hS hh hkd hr hs he m hin

/-- Optional corollary (not a root): the frames an invocation pushes above its entry level number at most `f`. Holds
for starts whose threads obey the checker's call-site rule for `loop` functions in their own code (`StartCallsOK`). -/
theorem handler_depth {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : TermSound.Res} {c0 : Cfg}
    (O : TermMain.ObligationsFX p k arch (fun c c' => TermSpawnStep.TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0) (hk : k.storeDepRts = true) (h0 : TermMain.InitOK p k arch Init (fun _ => True) c0)
    (hR : RestrictedCoreProg p) (hS : StartCallsOK p c0)
    {h : Decl} (hh : h ∈ p) {f s : Nat} {ro : Bool} {lp : Option Nat} (hkd : h.kind = .restricted f s ro lp)
    (r : LRun (machineH p k arch).L) (hr : (machineH p k arch).Run r) (hs : r.cfg 0 = c0)
    {i n : Nat} (he : InvokesH p r i h n) (m : Nat) (hnm : n ≤ m) (hin : InsideUntil r i n (m + 1)) :
    depthAt (r.cfg m) i ≤ depthAt (r.cfg (n + 1)) i + f := by
  exact S4Hand.depth_le O hk h0 hR hS hh hkd hr hs he m hnm hin

/-- **No allocation, run level: a restricted invocation never allocates.** For every invocation of a restricted `h` (as in
`handler_fuel`) and every window of it, finished or not: from the state after the invoking move up to and including
the window's last state (the return state when the invocation returned), the invoking thread's allocation count
`nalloc` stays the value it had right after the invoking move. Same hypotheses as `handler_fuel`. -/
theorem handler_noalloc {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : TermSound.Res} {c0 : Cfg}
    (O : TermMain.ObligationsFX p k arch (fun c c' => TermSpawnStep.TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0) (hk : k.storeDepRts = true) (h0 : TermMain.InitOK p k arch Init (fun _ => True) c0)
    (hR : RestrictedCoreProg p) (hS : StartCallsOK p c0)
    {h : Decl} (hh : h ∈ p) {f s : Nat} {ro : Bool} {lp : Option Nat} (hkd : h.kind = .restricted f s ro lp)
    (r : LRun (machineH p k arch).L) (hr : (machineH p k arch).Run r) (hs : r.cfg 0 = c0)
    {i n : Nat} (he : InvokesH p r i h n) (m : Nat) (hin : InsideUntil r i n m) :
    ∃ th0, (r.cfg (n + 1)).ths[i]? = some th0 ∧
      ∀ t, n + 1 ≤ t → t ≤ m → ∃ th, (r.cfg t).ths[i]? = some th ∧ th.nalloc = th0.nalloc :=
  S4Hand.nalloc_run O hk h0 hR hS hh hkd hr hs he m hin


/-- Every invocation of a restricted function `h` (declared `restricted[fuel f, …]`) — a `call` of `h`, a `callc` of a
code value naming `h`, or, when `h` has no batch loop, a tail call of `h` (also the first move of a thread spawned
on `h`) — takes at most `f` moves of its own thread from the invocation to its return, in every run of a checked
program: for every window of the invocation, finished or not, the thread's own moves after the invoking move number
at most `f` (moves of other threads, promise steps — the thread's own included — and environment moves are not
counted). No fairness is assumed. NOT covered: a tail call of a function with a batch loop (`loop B`), and a thread
that starts inside `h` without an invoking move. A tail call from inside a restricted invocation is counted in that
invocation too. No bound on the `stack` budget is proved (`handler_depth` bounds the number of frames only): the
`stack` budget is a number the compiler checks; the model has no stack limit. On the real machine: the invocation
returns within `f` own steps, or the execution aborts first; the model never aborts on a checked program, and the
abort source is the compiler's lowering (e.g. checked `Int` addition overflow, or a stack overflow). Holds for
starts whose threads obey the checker's call-site rule for `loop` functions in their own code (`StartCallsOK`; the
checker sees only declaration bodies; the shipped starts satisfy it when `main` and `setup` are not `loop`
functions). -/
theorem handler_fuel {p : Prog} {k : Promises.Knobs} {arch : Arch} {Init : TermSound.Res} {c0 : Cfg}
    (O : TermMain.ObligationsFX p k arch (fun c c' => TermSpawnStep.TrustedStep p k arch c c' ∨ Ext p k arch c c') Init
      (fun _ => True) c0) (hk : k.storeDepRts = true) (h0 : TermMain.InitOK p k arch Init (fun _ => True) c0)
    (hR : RestrictedCoreProg p) (hS : StartCallsOK p c0)
    {h : Decl} (hh : h ∈ p) {f s : Nat} {ro : Bool} {lp : Option Nat} (hkd : h.kind = .restricted f s ro lp)
    (r : LRun (machineE p k arch).L) (hr : (machineE p k arch).Run r) (hs : r.cfg 0 = c0)
    {i n : Nat} (he : Invokes p r i h n) (m : Nat) (hin : InsideUntil r i n m) :
    TermLiveRel.ownSteps r i (n + 1) m ≤ f :=
  by simp only [TermLiveRel.ownSteps_eq_H]; exact handler_fuel_H O hk h0 hR hS hh hkd r (TermLiveCert.machineH_run_of_E hr) hs he m hin

end HandlerS4

#print axioms S4Hand.core
#print axioms HandlerS4.handler_fuel
#print axioms HandlerS4.handler_depth
#print axioms HandlerS4.handler_noalloc
#print axioms HandlerS4.handler_fuel_H
