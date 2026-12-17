import WeakCore.TermRun

/-! # TermSpawnStep (skeleton): the spawn configuration step

A thread at `let x = spawn f a ts in e` takes no
thread step (`tstep_spawn`: `evalOp` has `[]` for `.spawn`); its only move is `Spawn`, a
configuration step **beside** `Step` (`StepX := Step ∨ Spawn`), so no existing `Step` case split,
final or liveness statement changes meaning.

* `spawnCfg`: full barrier on the parent (`dmb sy`), the parent continues with `x := num ths.size`
  (the child's index); the child `tail f [] (var a) ts` is appended at index `ths.size`, at the
  parent's post-barrier views (`mine := []`), its argument words bumped to `vRelSt` (`bumpW`).
* `Spawn`: enabled iff the parent has no promises.  There is no thread maximum.
* `stepsX_pres`: a predicate preserved by `Step` and by `Spawn` is preserved along `StepsX`.
* `cert_site` / `site_noProm`: at a spawn site `Certified` forces no promises; hence
  along any `StepsX` run from a promise-free start every thread at a spawn site has none, so the
  rule's `th.promises = []` never blocks a reachable spawn.
-/

namespace TermSpawnStep
open CoreLang CoreTerm TermRun TermSpawn
open WeakMem (Val Msg Memory Address VState Ts Arch AllocLabel)

/-! ## The step -/

/-- (E2) The child's box: a zero-word published cell at the parent's next fresh label. -/
def tidLabel (c : Cfg) (i : Nat) (th : TTh) : AllocLabel := freshLabel c.lbase c.n i th.nalloc

/-- The parent's post-barrier state (`dmb sy`). -/
def spawnS (c : Cfg) (th : TTh) : St := fenceS (stOf c.mem c.pairs th) .sy

/-- The parent after the spawn: post-barrier, one more allocation (the child's box: machine-invisible
but for `nalloc`; its cell is ghost), continuing with `x := loc (tidLabel ..)` (the child's `ThreadId`,
a constant reference to its box). A boxless parent also gets its own box at slot nalloc+1. -/
def spawnPar (c : Cfg) (i : Nat) (th : TTh) (x : String) (e : Expr) : TTh :=
  { withS th (spawnS c th) with
    nalloc := th.nalloc + (if th.tidLbl = none then 2 else 1),
    tidLbl := th.tidLbl.orElse (fun _ => some (freshLabel c.lbase c.n i (th.nalloc + 1))),
    term := e, env := (x, .tid, [cst (.loc ⟨tidLabel c i th, 0⟩ 0)]) :: th.env }

/-- The child: `tail f [] (var a) ts` on the argument words bumped to the parent's post-barrier
`vRelSt`, bound at the op's checked type `T` (A1's `kidTh` shape, `kd.ty = T`), at the parent's
post-barrier views with `mine := []`; no stack, promises or allocations. -/
def spawnKid (c : Cfg) (i : Nat) (th : TTh) (f : String) (ts : List Ty) (T : Ty) (ws : List Word) : TTh :=
  { term := .tail f [] (.var "a") ts, env := [("a", T, ws.map (TermSpawn.bumpW (spawnS c th).vs.vRelSt))],
    vs := { (spawnS c th).vs with mine := [] }, tidLbl := some (tidLabel c i th) }

def spawnKidI (c : Cfg) (i : Nat) (th : TTh) (d : Decl) (ts : List Ty) (ws : List Word) : TTh :=
  { term := .tail d.name d.idx (.var "a") ts,
    env := [("a", close (ts.map (close [])).reverse d.argTy, ws.map (TermSpawn.bumpW (spawnS c th).vs.vRelSt))],
    vs := { (spawnS c th).vs with mine := [] }, tidLbl := some (tidLabel c i th) }

/-- Replace thread `i` by `par` and append `kid`. -/
def spawnT (c : Cfg) (i : Nat) (par kid : TTh) : Cfg := { c with ths := (c.ths.set! i par).push kid }

/-- The configuration after thread `i` (`th`, at `let x = spawn f a T ts in e`, argument words `ws`) spawns. -/
def spawnCfg (c : Cfg) (i : Nat) (th : TTh) (x : String) (e : Expr) (f : String) (ts : List Ty)
    (T : Ty) (ws : List Word) : Cfg :=
  spawnT c i (spawnPar c i th x e) (spawnKid c i th f ts T ws)

/-- The step of a trusted routine (thread `i`, `th`, at `let x = tcall t f is a T ts in e`): the former `Spawn.mk`
(spawn; with `is = []`) and `Spawn.mkI` (spawnI) premises, verbatim, minus the term shape. -/
def Trusted.Step (p : Prog) (c : Cfg) (i : Nat) (th : TTh) (x f : String) (is : List String) (a : At)
    (T : Ty) (ts : List Ty) (e : Expr) : Trusted → Cfg → Prop
  | .spawn, c' => ∃ rt ws, is = [] ∧ th.promises = [] ∧ evalAt th.env a = some (rt, ws) ∧
      c' = spawnCfg c i th x e f ts T ws
  | .spawnI, c' => ∃ d rt ws, th.promises = [] ∧ p.find? (·.name == f) = some d ∧
      evalAt th.env a = some (rt, ws) ∧ c' = spawnT c i (spawnPar c i th x e) (spawnKidI c i th d ts ws)

/-- **The trusted step** of thread `i` (replaces `Spawn`).  There is no thread maximum. -/
inductive TrustedStep (p : Prog) (k : Promises.Knobs) (arch : Arch) : Cfg → Cfg → Prop
  | mk {c c' : Cfg} (i : Nat) (x : String) (t : Trusted) (f : String) (is : List String) (a : At) (T : Ty) (ts : List Ty)
      (e : Expr) (th : TTh) : c.ths[i]? = some th → th.term = .let_ x (.tcall t f is a T ts) e →
      Trusted.Step p c i th x f is a T ts e t c' → TrustedStep p k arch c c'

/-- A machine step or a spawn. -/
def StepX (p : Prog) (k : Promises.Knobs) (arch : Arch) (c c' : Cfg) : Prop :=
  Step p k arch c c' ∨ TrustedStep p k arch c c'

/-- Runs of machine steps and steps of an arbitrary extra relation `Sp` (the old
`Steps`-based finals are the instance `Sp := ⊥`, see `StepsG.toSteps_bot`). -/
inductive StepsG (p : Prog) (k : Promises.Knobs) (arch : Arch) (Sp : Cfg → Cfg → Prop) : Cfg → Cfg → Prop
  | refl (c : Cfg) : StepsG p k arch Sp c c
  | step {c c' c'' : Cfg} : (Step p k arch c c' ∨ Sp c c') → StepsG p k arch Sp c' c'' → StepsG p k arch Sp c c''

/-- Runs of `StepX` (= `Step ∨ TrustedStep`). -/
abbrev StepsX (p : Prog) (k : Promises.Knobs) (arch : Arch) : Cfg → Cfg → Prop :=
  StepsG p k arch (TrustedStep p k arch)

namespace StepsG
variable {p : Prog} {k : Promises.Knobs} {arch : Arch} {Sp : Cfg → Cfg → Prop}

theorem single {c c' : Cfg} (h : Step p k arch c c' ∨ Sp c c') : StepsG p k arch Sp c c' := .step h (.refl _)

theorem trans {c c' c'' : Cfg} (h : StepsG p k arch Sp c c') (h' : StepsG p k arch Sp c' c'') :
    StepsG p k arch Sp c c'' := by
  induction h with
  | refl => exact h'
  | step hs _ ih => exact .step hs (ih h')

theorem tail {c c' c'' : Cfg} (h : StepsG p k arch Sp c c') (hs : Step p k arch c' c'' ∨ Sp c' c'') :
    StepsG p k arch Sp c c'' := h.trans (single hs)

theorem ofStep {c c' : Cfg} (h : Step p k arch c c') : StepsG p k arch Sp c c' := single (.inl h)

theorem ofSp {c c' : Cfg} (h : Sp c c') : StepsG p k arch Sp c c' := single (.inr h)

-- `ofSteps` / `toSteps_bot` (against `TermStep.Steps`) live downstream of TermStep (the NoSpawn/SpawnFinal):
-- this file imports TermRun only.

/-- Monotonicity in the extra relation. -/
theorem mono {Sp' : Cfg → Cfg → Prop} (hm : ∀ c c', Sp c c' → Sp' c c') {c c' : Cfg}
    (h : StepsG p k arch Sp c c') : StepsG p k arch Sp' c c' := by
  induction h with
  | refl => exact .refl _
  | step hs _ ih => exact .step (hs.imp id (hm _ _)) ih

end StepsG

namespace StepsX
variable {p : Prog} {k : Promises.Knobs} {arch : Arch}

theorem single {c c' : Cfg} (h : StepX p k arch c c') : StepsX p k arch c c' := StepsG.single h

theorem trans {c c' c'' : Cfg} (h : StepsX p k arch c c') (h' : StepsX p k arch c' c'') :
    StepsX p k arch c c'' := StepsG.trans h h'

theorem ofStep {c c' : Cfg} (h : Step p k arch c c') : StepsX p k arch c c' := StepsG.ofStep h

theorem ofSpawn {c c' : Cfg} (h : TrustedStep p k arch c c') : StepsX p k arch c c' := StepsG.ofSp h

end StepsX

/-- **Generic preservation**: preserved by `Step` and by `Sp` ⇒ preserved along `StepsG`. -/
theorem stepsG_pres {p : Prog} {k : Promises.Knobs} {arch : Arch} {Sp : Cfg → Cfg → Prop} {P : Cfg → Prop}
    (hS : ∀ c c', Step p k arch c c' → P c → P c') (hP : ∀ c c', Sp c c' → P c → P c')
    {c c' : Cfg} (h : StepsG p k arch Sp c c') (h0 : P c) : P c' := by
  induction h with
  | refl => exact h0
  | step hs _ ih => exact ih (hs.elim (fun h => hS _ _ h h0) (fun h => hP _ _ h h0))

/-- **Generic preservation** along `StepsX` (the instance `Sp := TrustedStep`). -/
theorem stepsX_pres {p : Prog} {k : Promises.Knobs} {arch : Arch} {P : Cfg → Prop}
    (hS : ∀ c c', Step p k arch c c' → P c → P c') (hP : ∀ c c', TrustedStep p k arch c c' → P c → P c')
    {c c' : Cfg} (h : StepsX p k arch c c') (h0 : P c) : P c' := stepsG_pres hS hP h h0

/-- Elimination form of `TrustedStep` (for clients that need only the shape, e.g. The `viewInv_spawn`). -/
theorem TrustedStep.elim {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg}
    (h : TrustedStep p k arch c c') : (∃ i x f a T ts e th rt ws, c.ths[i]? = some th ∧
      th.term = .let_ x (.tcall .spawn f [] a T ts) e ∧ th.promises = [] ∧
      evalAt th.env a = some (rt, ws) ∧ c' = spawnCfg c i th x e f ts T ws) ∨
    (∃ i x f is a T ts e th d rt ws, c.ths[i]? = some th ∧
      th.term = .let_ x (.tcall .spawnI f is a T ts) e ∧ th.promises = [] ∧
      p.find? (·.name == f) = some d ∧ evalAt th.env a = some (rt, ws) ∧
      c' = spawnT c i (spawnPar c i th x e) (spawnKidI c i th d ts ws)) := by
  obtain ⟨i, x, t, f, is, a, T, ts, e, th, h1, h2, h3⟩ := h
  cases t with
  | spawn =>
      obtain ⟨rt, ws, rfl, h4, h6, rfl⟩ := h3
      exact .inl ⟨i, x, f, a, T, ts, e, th, rt, ws, h1, h2, h4, h6, rfl⟩
  | spawnI =>
      obtain ⟨d, rt, ws, h4, h6, h7, rfl⟩ := h3
      exact .inr ⟨i, x, f, is, a, T, ts, e, th, d, rt, ws, h1, h2, h4, h6, h7, rfl⟩

/-- A `spawn` step from its data (the former `Spawn.mk` arguments; `is = []`). -/
theorem TrustedStep.ofSpawn {p : Prog} {k : Promises.Knobs} {arch : Arch} {c : Cfg} (i : Nat) (x f : String)
    (a : At) (T : Ty) (ts : List Ty) (e : Expr) (th : TTh) (rt : Ty) (ws : List Word) (h1 : c.ths[i]? = some th)
    (h2 : th.term = .let_ x (.tcall .spawn f [] a T ts) e) (h3 : th.promises = [])
    (h5 : evalAt th.env a = some (rt, ws)) : TrustedStep p k arch c (spawnCfg c i th x e f ts T ws) :=
  .mk i x .spawn f [] a T ts e th h1 h2 ⟨rt, ws, rfl, h3, h5, rfl⟩

/-- A `spawnI` step from its data (the former `Spawn.mkI` arguments). -/
theorem TrustedStep.ofSpawnI {p : Prog} {k : Promises.Knobs} {arch : Arch} {c : Cfg} (i : Nat) (x f : String)
    (is : List String) (a : At) (T : Ty) (ts : List Ty) (e : Expr) (th : TTh) (d : Decl) (rt : Ty) (ws : List Word)
    (h1 : c.ths[i]? = some th) (h2 : th.term = .let_ x (.tcall .spawnI f is a T ts) e) (h3 : th.promises = [])
    (h5 : p.find? (·.name == f) = some d) (h6 : evalAt th.env a = some (rt, ws)) :
    TrustedStep p k arch c (spawnT c i (spawnPar c i th x e) (spawnKidI c i th d ts ws)) :=
  .mk i x .spawnI f is a T ts e th h1 h2 ⟨d, rt, ws, h3, h5, h6, rfl⟩

/-! ## Spawn-free programs and configurations (for `StepsX` → `Steps` reductions) -/

/-- `op` is not a spawn. -/
def opNoSpawn : Op → Bool
  | .tcall .. => false
  | .isTy _ _ => true
  | _ => true

/-- No spawn anywhere in `e`. -/
def exprNoSpawn : Expr → Bool
  | .let_ _ op e => opNoSpawn op && exprNoSpawn e
  | .split _ _ _ e | .unpack _ _ _ e | .unpackT _ _ _ e | .region _ _ _ _ e | .openPub _ _ _ _ e => exprNoSpawn e
  | .case _ _ e₁ _ e₂ | .ifnull _ e₁ _ e₂ | .parity _ _ e₁ e₂ | .ifeq _ _ e₁ e₂ | .iflt _ _ _ e₁ e₂ => exprNoSpawn e₁ && exprNoSpawn e₂
  | .cas _ _ _ _ _ _ ok fail | .casp _ _ _ _ _ _ _ _ ok fail => exprNoSpawn ok && exprNoSpawn fail
  | .ret _ | .tail .. => true

/-- A spawn-free program. -/
def NoSpawnP (p : Prog) : Prop := ∀ d ∈ p, exprNoSpawn d.body = true

/-- A spawn-free configuration: every thread's term and every pending continuation. -/
def NoSpawnC (c : Cfg) : Prop :=
  ∀ th ∈ c.ths, exprNoSpawn th.term = true ∧ ∀ fr ∈ th.stack, exprNoSpawn fr.body = true

/-! ## Closed types are fixed by `close` (the arg's type transport) -/

/-- `substTs` fixes a type whose type variables are all bound below `c`. -/
theorem substTs_tb (σs : List Ty) : ∀ (t : Ty) (c d : Nat), TermClose.tb c t = true → substTs σs c d t = t := by
  intro t
  induction t with
  | tvar k => intro c d h; simp only [TermClose.tb, decide_eq_true_eq] at h; simp [substTs, h]
  | prod a b iha ihb => intro c d h; simp only [TermClose.tb, Bool.and_eq_true] at h; simp [substTs, iha c d h.1, ihb c d h.2]
  | sum a b iha ihb => intro c d h; simp only [TermClose.tb, Bool.and_eq_true] at h; simp [substTs, iha c d h.1, ihb c d h.2]
  | code a b _ iha ihb => intro c d h; simp only [TermClose.tb, Bool.and_eq_true] at h; simp [substTs, iha c d h.1, ihb c d h.2]
  | array i t ih => intro c d h; simp only [TermClose.tb] at h; simp [substTs, ih c d h]
  | ptr μ t ih => intro c d h; simp only [TermClose.tb] at h; simp [substTs, ih c d h]
  | ptrOpt μ t ih => intro c d h; simp only [TermClose.tb] at h; simp [substTs, ih c d h]
  | loc μ t ih => intro c d h; simp only [TermClose.tb] at h; simp [substTs, ih c d h]
  | mu t ih => intro c d h; simp only [TermClose.tb] at h; simp [substTs, ih (c + 1) d h]
  | tex κ t ih => intro c d h; simp only [TermClose.tb] at h; simp [substTs, ih (c + 1) d h]
  | iall t ih => intro c d h; simp only [TermClose.tb] at h; simp [substTs, ih c (d + 1) h]
  | iex t ih => intro c d h; simp only [TermClose.tb] at h; simp [substTs, ih c (d + 1) h]
  | refine t ψ ih => intro c d h; simp only [TermClose.tb] at h; simp [substTs, ih c d h]
  | _ => intro c d _; rfl

/-- **`close` is the identity on `tb 0` types.** -/
theorem close_tb0 (σs : List Ty) {T : Ty} (h : TermClose.tb 0 T = true) : close σs T = T :=
  substTs_tb σs T 0 0 h

/-! ## A spawn site has no thread step -/

theorem tstep_spawn {g : G} {mem : Memory} {pairs : List Ts} {th : TTh} {x f : String} {a : At}
    {T : Ty} {ts : List Ty} {e : Expr} (h : th.term = .let_ x (.tcall .spawn f [] a T ts) e) : tstep g mem pairs th = [] := by
  simp [tstep, h, evalOp]

theorem threadSteps_spawn {p : Prog} {k : Promises.Knobs} {arch : Arch} {c : Cfg} {i : Nat} {th : TTh}
    {x f : String} {a : At} {T : Ty} {ts : List Ty} {e : Expr} (hth : c.ths[i]? = some th)
    (h : th.term = .let_ x (.tcall .spawn f [] a T ts) e) : threadSteps p k arch c i = [] := by
  simp [threadSteps, hth, tstep_spawn h]

theorem tstep_spawnI {g : G} {mem : Memory} {pairs : List Ts} {th : TTh} {x f : String} {is : List String}
    {a : At} {T : Ty} {ts : List Ty} {e : Expr} (h : th.term = .let_ x (.tcall .spawnI f is a T ts) e) :
    tstep g mem pairs th = [] := by
  simp [tstep, h, evalOp]

theorem threadSteps_spawnI {p : Prog} {k : Promises.Knobs} {arch : Arch} {c : Cfg} {i : Nat} {th : TTh}
    {x f : String} {is : List String} {a : At} {T : Ty} {ts : List Ty} {e : Expr} (hth : c.ths[i]? = some th)
    (h : th.term = .let_ x (.tcall .spawnI f is a T ts) e) : threadSteps p k arch c i = [] := by
  simp [threadSteps, hth, tstep_spawnI h]

/-! ## `site_noProm` -/

/-- Thread `i` of `c` sits at a spawn site. -/
def AtSite (th : TTh) : Prop :=
  (∃ x f a T ts e, th.term = .let_ x (.tcall .spawn f [] a T ts) e) ∨
    ∃ x f is a T ts e, th.term = .let_ x (.tcall .spawnI f is a T ts) e

theorem promise_ths {c : Cfg} {i : Nat} {th : TTh} (hth : c.ths[i]? = some th) (a : Address) (v : Val) (w : Ts) :
    (promise c i a v w).ths[i]? = some { th with promises := th.promises ++ [c.mem.size] } := by
  have hi : i < c.ths.size := by
    rcases Nat.lt_or_ge i c.ths.size with h | h
    · exact h
    · simp [Array.getElem?_eq_none h] at hth
  simp only [promise, hth]
  simp [Array.set!, hi]

/-- (Lend) Thread `i` stays present along `Solo i`. -/
theorem solo_present {p : Prog} {k : Promises.Knobs} {arch : Arch} {i : Nat} {c c' : Cfg}
    (h : Solo p k arch i c c') : ∀ th, c.ths[i]? = some th → ∃ th', c'.ths[i]? = some th' := by
  have hset : ∀ (d : Cfg) (th th1 : TTh), d.ths[i]? = some th → (d.ths.set! i th1)[i]? = some th1 := by
    intro d th th1 hth
    have hi : i < d.ths.size := by
      rcases Nat.lt_or_ge i d.ths.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at hth
    simp [Array.set!, hi]
  induction h with
  | refl c => intro th hth; exact ⟨th, hth⟩
  | thread hc _ ih =>
      intro th hth
      unfold threadSteps at hc
      rw [hth] at hc
      simp only [List.mem_map] at hc
      obtain ⟨⟨m1, p1, th1⟩, -, rfl⟩ := hc
      exact ih th1 (hset _ th th1 hth)
  | prom a v w _ _ ih => intro th hth; exact ih _ (promise_ths hth a v w)
  | ext hc _ ih =>
      intro th hth
      rcases extSteps_thread hc hth with ⟨_, _, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
      · exact ih _ (hset _ th _ hth)
      · exact ih _ (hset _ th _ hth)
  | havoc hc _ ih =>
      intro th hth
      obtain ⟨-, th', -, h1, -⟩ := hc.stF
      exact ih th' h1

/-- (E1) Along `Solo i`, a thread of a kind `Q` that promising keeps and that has no thread step
and no extern move (a spawn site) keeps its term and its promises only grow. -/
theorem solo_stuck {p : Prog} {k : Promises.Knobs} {arch : Arch} {Q : TTh → Prop}
    (hQ : ∀ th l, Q th → Q { th with promises := l })
    (hS : ∀ th, Q th → ∀ c i, c.ths[i]? = some th → threadSteps p k arch c i = [])
    (hE : ∀ th, Q th → ∀ c i, c.ths[i]? = some th → extSteps c i = [])
    (hH : ∀ th, Q th → ¬ HavocT th.term)
    {i : Nat} {c c' : Cfg} (h : Solo p k arch i c c') : ∀ th, c.ths[i]? = some th → Q th →
      ∃ th', c'.ths[i]? = some th' ∧ th.promises <+: th'.promises := by
  induction h with
  | refl c => intro th hth _; exact ⟨th, hth, List.prefix_refl _⟩
  | thread hc _ ih =>
      intro th hth hs
      rw [hS th hs _ _ hth] at hc
      cases hc
  | prom a v w _ _ ih =>
      intro th hth hs
      obtain ⟨th', h1, h2⟩ := ih _ (promise_ths hth a v w) (hQ _ _ hs)
      exact ⟨th', h1, (List.prefix_append _ _).trans h2⟩
  | ext hc _ ih =>
      intro th hth hs
      rw [hE th hs _ _ hth] at hc
      cases hc
  | havoc hc hrest ih =>
      intro th hth hs
      rcases hc.havocT hth with hH' | ⟨-, hp⟩
      · exact absurd hH' (hH th hs)
      · -- (Lend) an alloc move starts promise-free
        obtain ⟨th', h1⟩ := solo_present (.havoc hc hrest) th hth
        exact ⟨th', h1, by simp [hp]⟩

/-- (E1) **A certified thread of such a kind has no promises.** -/
theorem cert_stuck {p : Prog} {k : Promises.Knobs} {arch : Arch} {Q : TTh → Prop}
    (hQ : ∀ th l, Q th → Q { th with promises := l })
    (hS : ∀ th, Q th → ∀ c i, c.ths[i]? = some th → threadSteps p k arch c i = [])
    (hE : ∀ th, Q th → ∀ c i, c.ths[i]? = some th → extSteps c i = [])
    (hH : ∀ th, Q th → ¬ HavocT th.term)
    {c : Cfg} {i : Nat} {th : TTh}
    (hth : c.ths[i]? = some th) (hs : Q th) (hc : Certified p k arch c i) : th.promises = [] := by
  obtain ⟨c', hso, hnp⟩ := hc
  obtain ⟨th', h1, h2⟩ := solo_stuck hQ hS hE hH hso th hth hs
  simp [noPromises, h1] at hnp
  rw [hnp] at h2
  exact List.prefix_nil.1 h2

/-- A thread at a spawn site has no extern move. -/
theorem atSite_extSteps {c : Cfg} {i : Nat} {th : TTh} (hth : c.ths[i]? = some th) (hs : AtSite th) :
    extSteps c i = [] := by
  rcases hs with ⟨x, f, a, T, ts, e, he⟩ | ⟨x, f, is, a, T, ts, e, he⟩ <;>
    exact extSteps_nil hth (fun _ _ _ _ h => by rw [he] at h; cases h)

/-- (Dev) A thread at a spawn site takes no havoc move. -/
theorem atSite_havocT (th : TTh) (hs : AtSite th) : ¬ HavocT th.term := by
  rcases hs with ⟨x, f, a, T, ts, e, he⟩ | ⟨x, f, is, a, T, ts, e, he⟩ <;> rw [he] <;> exact id

/-- Along `Solo i`, a thread at a spawn site keeps its term and its promises only grow. -/
theorem solo_site {p : Prog} {k : Promises.Knobs} {arch : Arch} {i : Nat} {c c' : Cfg}
    (h : Solo p k arch i c c') : ∀ th, c.ths[i]? = some th → AtSite th →
      ∃ th', c'.ths[i]? = some th' ∧ th.promises <+: th'.promises :=
  solo_stuck (Q := AtSite) (fun _ _ h => h)
    (fun _ h _ _ hth => by
      rcases h with ⟨x, f, a, T, ts, e, he⟩ | ⟨x, f, is, a, T, ts, e, he⟩
      · exact threadSteps_spawn hth he
      · exact threadSteps_spawnI hth he)
    (fun _ h _ _ hth => atSite_extSteps hth h) atSite_havocT h

/-- **A certified thread at a spawn site has no promises.** -/
theorem cert_site {p : Prog} {k : Promises.Knobs} {arch : Arch} {c : Cfg} {i : Nat} {th : TTh}
    (hth : c.ths[i]? = some th) (hs : AtSite th) (hc : Certified p k arch c i) : th.promises = [] :=
  cert_stuck (Q := AtSite) (fun _ _ h => h)
    (fun _ h _ _ hth => by
      rcases h with ⟨x, f, a, T, ts, e, he⟩ | ⟨x, f, is, a, T, ts, e, he⟩
      · exact threadSteps_spawn hth he
      · exact threadSteps_spawnI hth he)
    (fun _ h _ _ hth => atSite_extSteps hth h) atSite_havocT hth hs hc

/-- The run invariant: every thread at a spawn site has no promises. -/
def SiteNoProm (c : Cfg) : Prop := ∀ (i : Nat) (th : TTh), c.ths[i]? = some th → AtSite th → th.promises = []

theorem threadSteps_ths_ne {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg} {i j : Nat}
    (h : c' ∈ threadSteps p k arch c i) (hj : j ≠ i) : c'.ths[j]? = c.ths[j]? := by
  unfold threadSteps at h
  split at h
  · cases h
  · simp only [List.mem_map] at h
    obtain ⟨⟨mem, pairs, th'⟩, -, rfl⟩ := h
    simp [Array.set!, Ne.symm hj]

theorem promise_ths_ne {c : Cfg} {i j : Nat} (a : Address) (v : Val) (w : Ts) (hj : j ≠ i) :
    (promise c i a v w).ths[j]? = c.ths[j]? := by
  unfold promise
  split
  · rfl
  · simp [Array.set!, Ne.symm hj]

theorem siteNoProm_step {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg}
    (h : Step p k arch c c') (h0 : SiteNoProm c) : SiteNoProm c' := by
  intro j th hth hs
  cases h with
  | thread i hc hcert =>
      by_cases hj : j = i
      · subst hj; exact cert_site hth hs hcert
      · rw [threadSteps_ths_ne hc hj] at hth; exact h0 j th hth hs
  | prom i a v w _ _ hcert =>
      by_cases hj : j = i
      · subst hj; exact cert_site hth hs hcert
      · rw [promise_ths_ne a v w hj] at hth; exact h0 j th hth hs
  | havoc i _ hh hcert =>
      by_cases hj : j = i
      · subst hj; exact cert_site hth hs hcert
      · obtain ⟨-, -, -, -, -, -, hne, -⟩ := hh.stF
        rw [hne j hj] at hth; exact h0 j th hth hs

theorem siteNoProm_spawn {p : Prog} {k : Promises.Knobs} {arch : Arch} {c c' : Cfg}
    (h : TrustedStep p k arch c c') (h0 : SiteNoProm c) : SiteNoProm c' := by
  intro j th' hth hs
  rcases TrustedStep.elim h with ⟨i, x, f, a, T, ts, e, th, rt, ws, h1, _, h3, _, _, rfl⟩ |
      ⟨i, x, f, is, a, T, ts, e, th, d, rt, ws, h1, _, h3, _, _, _, rfl⟩
  · have hi : i < c.ths.size := by
      rcases Nat.lt_or_ge i c.ths.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at h1
    simp only [spawnCfg, spawnT, Array.getElem?_push, Array.set!, Array.getElem?_setIfInBounds] at hth
    split at hth
    · cases hth; rfl
    · split at hth
      · cases hth; simpa [spawnPar, spawnS, withS, fenceS, stOf] using h3
      · exact h0 j th' (by simpa using hth) hs
  · have hi : i < c.ths.size := by
      rcases Nat.lt_or_ge i c.ths.size with h | h
      · exact h
      · simp [Array.getElem?_eq_none h] at h1
    simp only [spawnT, Array.getElem?_push, Array.set!, Array.getElem?_setIfInBounds] at hth
    split at hth
    · cases hth; rfl
    · split at hth
      · cases hth; simpa [spawnPar, spawnS, withS, fenceS, stOf] using h3
      · exact h0 j th' (by simpa using hth) hs

/-- **`site_noProm`**: from a start where every thread at a spawn site has no promises
(e.g. no thread has any), every reachable thread at a spawn site has none. -/
theorem site_noProm {p : Prog} {k : Promises.Knobs} {arch : Arch} {c0 c : Cfg}
    (hr : StepsX p k arch c0 c) (h0 : SiteNoProm c0) {i : Nat} {th : TTh}
    (hth : c.ths[i]? = some th) {x f : String} {a : At} {T : Ty} {ts : List Ty} {e : Expr}
    (he : th.term = .let_ x (.tcall .spawn f [] a T ts) e) : th.promises = [] :=
  have h : SiteNoProm c :=
    stepsX_pres (P := SiteNoProm) (fun _ _ h => siteNoProm_step h) (fun _ _ h => siteNoProm_spawn h) hr h0
  h i th hth (.inl ⟨x, f, a, T, ts, e, he⟩)

end TermSpawnStep

#print axioms TermSpawnStep.StepsG.single
#print axioms TermSpawnStep.StepsG.trans
#print axioms TermSpawnStep.StepsG.tail
#print axioms TermSpawnStep.StepsG.ofStep
#print axioms TermSpawnStep.StepsG.ofSp
#print axioms TermSpawnStep.StepsG.mono
#print axioms TermSpawnStep.StepsX.single
#print axioms TermSpawnStep.StepsX.trans
#print axioms TermSpawnStep.StepsX.ofStep
#print axioms TermSpawnStep.StepsX.ofSpawn
#print axioms TermSpawnStep.stepsG_pres
#print axioms TermSpawnStep.stepsX_pres
#print axioms TermSpawnStep.TrustedStep.elim
#print axioms TermSpawnStep.substTs_tb
#print axioms TermSpawnStep.close_tb0
#print axioms TermSpawnStep.tstep_spawn
#print axioms TermSpawnStep.threadSteps_spawn
#print axioms TermSpawnStep.promise_ths
#print axioms TermSpawnStep.solo_stuck
#print axioms TermSpawnStep.cert_stuck
#print axioms TermSpawnStep.atSite_extSteps
#print axioms TermSpawnStep.solo_site
#print axioms TermSpawnStep.cert_site
#print axioms TermSpawnStep.threadSteps_ths_ne
#print axioms TermSpawnStep.promise_ths_ne
#print axioms TermSpawnStep.siteNoProm_step
#print axioms TermSpawnStep.siteNoProm_spawn
#print axioms TermSpawnStep.site_noProm
