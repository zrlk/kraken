import WeakCore.TermLiveMachE
import WeakCore.TermSpawnSuccs
/-! # TermLiveCert — the certificate and its checker (definitions)

The theorem statements are in
`TermLiveCertRun`. The `DecidableEq` instances below are global (a scoped variant is not possible
with `deriving`: `attribute [-instance]` does not persist to importers). -/

namespace TermLiveCert
open CoreLang CoreTerm TermRun TermLiveMach TermLiveL3 TermProgress TermLiveProps
open WeakMem (Arch Address Val)

deriving instance DecidableEq for Promises.TVal, WeakMem.Msg
deriving instance DecidableEq for Op, Expr
set_option synthInstance.maxSize 4096 in
set_option synthInstance.maxHeartbeats 400000 in
deriving instance DecidableEq for ThKey
deriving instance DecidableEq for CfgKey

/-- The addresses in memory. -/
def locs (c : Cfg) : List Address := (c.mem.toList.map (·.loc)).eraseDups

/-- `c` with every coherence view zeroed off `locs c` (where `CfgCoh` makes it `0` anyway). -/
def canon (c : Cfg) : Cfg :=
  { c with ths := c.ths.map fun th =>
      { th with vs := { th.vs with coh := fun b => if b ∈ locs c then th.vs.coh b else 0 } } }

/-! ### (Dev, R5) Havoc reads of device memory with values from the scenario set `V` -/

/-- (Dev, R5) The word lists a havoc read of a cell of type `u` may return when every leaf value is taken from `V`:
one `⟨.num n, 0, 0⟩` per fixed-width leaf, `n ∈ V` in the leaf's range (`HavocW` restricted to `V`). -/
def havocVals (V : List Nat) : Ty → List (List Word)
  | .fix _ w => (V.filter (· < pw2 w)).map fun n => [⟨.num n, 0, 0⟩]
  | .prod a b => (havocVals V a).flatMap fun ws1 => (havocVals V b).map (ws1 ++ ·)
  | _ => []

/-- (Lend) The cell values a take-back may leave when every leaf value is taken from `V` (`TakeW` restricted
to `V`): `havocVals`' fix/prod arms, plus lanes (one number word, any value of `V`). As values (`cst` gives the words). -/
def takeVals (V : List Nat) : Ty → List (List Val)
  | .fix _ w => (V.filter (· < pw2 w)).map fun n => [.num n]
  | .lanes _ _ => V.map fun n => [.num n]
  | .prod a b => (takeVals V a).flatMap fun vs1 => (takeVals V b).map (vs1 ++ ·)
  | _ => []

/-- (Lend) The words of a `takeVals` cell are a take-back of the cell type (`TakeW`). -/
theorem takeVals_sound {V : List Nat} (u : Ty) : ∀ (vs : List Val), vs ∈ takeVals V u → TakeW u (vs.map cst) := by
  induction u with
  | fix sg w =>
      intro vs h
      simp only [takeVals, List.mem_map, List.mem_filter, decide_eq_true_eq] at h
      obtain ⟨n, ⟨-, hlt⟩, rfl⟩ := h
      exact ⟨n, hlt, rfl⟩
  | lanes sg w =>
      intro vs h
      simp only [takeVals, List.mem_map] at h
      obtain ⟨n, -, rfl⟩ := h
      exact ⟨n, rfl⟩
  | prod a b iha ihb =>
      intro vs h
      simp only [takeVals, List.mem_flatMap, List.mem_map] at h
      obtain ⟨vs1, h1, vs2, h2, rfl⟩ := h
      exact ⟨vs1.map cst, vs2.map cst, by simp only [List.map_append], iha vs1 h1, ihb vs2 h2⟩
  | _ => intro vs h; simp [takeVals] at h

/-- (Lend) Every choice of `m` cells, each from `opts` (cells listed in order). -/
def takeBufs (opts : List (List Val)) : Nat → List (List (List Val))
  | 0 => [[]]
  | m + 1 => opts.flatMap fun p => (takeBufs opts m).map (p :: ·)

/-- (Lend) The configuration after an alloc move (`HavocStep.alloc`'s target). -/
def allocCfg (c : Cfg) (i : Nat) (th : TTh) (x : String) (e : Expr) (τ : Ty) (m : Nat) (us : List Acc) (vals : List Val) :
    Cfg :=
  { c with mem := (allocBufL (freshLabel c.lbase c.n i th.nalloc) (m * nWords us) vals (stOf c.mem c.pairs th)).1.mem,
           ths := c.ths.set! i (withS { th with
             term := e, env := (x, .refine (.loc .own (.array (.lit m) τ)) (.ini (.lit m)),
               [(allocBufL (freshLabel c.lbase c.n i th.nalloc) (m * nWords us) vals (stOf c.mem c.pairs th)).2]) :: th.env }
             (allocBufL (freshLabel c.lbase c.n i th.nalloc) (m * nWords us) vals (stOf c.mem c.pairs th)).1) }

/-- (Dev, R5) Thread `i`'s havoc moves (`HavocStep`) at `c` whose read values lie in `V`: a `load` of a `.dev` cell
binds one word list of `havocVals V u` each; a `cas` of a 32/64-bit `.dev` cell succeeds (stores) for a value of `V`
equal to the expected one and fails if some value of `V` in range differs from it; a `fetch` reads `n ∈ V` and stores
`o n v`. -/
def havocSuccs (k : Promises.Knobs) (arch : Arch) (V : List Nat) (c : Cfg) (i : Nat) : List Cfg :=
  match c.ths[i]? with
  | none => []
  | some th =>
    match th.term with
    | .let_ x (.load _ a) e =>
      match evalAt th.env a with
      | some (t, [pw]) =>
        match addrOf pw, cellOf t with
        | some _, some (.dev, u) =>
          if u.devMemCellOK then
            (havocVals V u).map fun ws => { c with ths := c.ths.set! i { th with term := e, env := (x, u, ws) :: th.env } }
          else []
        | _, _ => []
      | _ => []
    | .cas _ rel w ea v tv ok fail =>
      match evalAt th.env w, evalAt th.env ea, evalAt th.env v with
      | some (t, [pw]), some (_, [ew]), some (_, [nw]) =>
        match addrOf pw, cellOf t with
        | some b, some (.dev, .fix _ wd) =>
          if wd.wide32 then
            ((V.filter fun n => decide (n < pw2 wd) && decide (ew.val = .num n)).flatMap fun _ =>
              (Promises.stepStore k arch c.mem (mth (stOf c.mem c.pairs th) pw nw nw) b (dataE 1 nw) [0] rel).map
                fun mt =>
                  { c with mem := mt.1,
                           ths := c.ths.set! i { th with term := ok, env := (tv, .unit, []) :: th.env, vs := mt.2.vs,
                                                         promises := mt.2.promises } }) ++
            (if V.any (fun n => decide (n < pw2 wd) && decide (ew.val ≠ .num n)) then
              [{ c with ths := c.ths.set! i { th with term := fail } }] else [])
          else []
        | _, _ => []
      | _, _, _ => []
    | .let_ x (.fetch o _ rel a v) e =>
      match evalAt th.env a, evalAt th.env v with
      | some (t, [pw]), some (_, [nw]) =>
        match addrOf pw, cellOf t with
        | some b, some (.dev, .fix _ wd) =>
          if wd.wide32 then
            (V.filter (· < pw2 wd)).flatMap fun n =>
              (Promises.stepStore k arch c.mem (mth (stOf c.mem c.pairs th) pw nw nw) b
                  (.const (o.kind.apply (.num n) nw.val)) [0] rel).map
                fun mt =>
                  { c with mem := mt.1,
                           ths := c.ths.set! i { th with term := e, env := (x, fetchRtTy t, [⟨.num n, 0, 0⟩]) :: th.env,
                                                         vs := mt.2.vs, promises := mt.2.promises } }
          else []
        | _, _ => []
      | _, _ => []
    -- (Lend) `lnNew`: the one zero-filled buffer; `takeBack`: one buffer per choice of cell values from `V`
    -- (`takeVals`). Both only with no promise outstanding, as `HavocStep.alloc`.
    | .let_ x (.ext (.lnNew _ τ _) a) e =>
      match evalAt th.env a, accs τ, zeroWords τ with
      | some (_, ws), some us, some zs =>
        match numOf (ws.drop 1) with
        | some m =>
          if th.promises.isEmpty && τ.lendCellOK && ((List.replicate m zs).flatten.length == m * nWords us) then
            [allocCfg c i th x e τ m us (List.replicate m zs).flatten]
          else []
        | none => []
      | _, _, _ => []
    | .let_ x (.ext (.takeBack _ τ _) a) e =>
      match evalAt th.env a, accs τ with
      | some (_, ws), some us =>
        match numOf (ws.drop 1) with
        | some m =>
          if th.promises.isEmpty && τ.lendCellOK then
            ((takeBufs (takeVals V τ) m).filter fun L => L.all fun p => p.length == nWords us).map fun L =>
              allocCfg c i th x e τ m us L.flatten
          else []
        | none => []
      | _, _ => []
    | _ => []

/-- (Dev, R5) The scenario guard: if thread `i` stands at a havoc site of `c` (a `load` of a `.dev` cell, or a
`cas`/`fetch` of a 32/64-bit `.dev` cell), `V` offers a read value in range for it (`V' ≠ ∅`): `check` refuses a
scenario whose `V` would silently remove every havoc move of a thread. -/
def havocVOK (V : List Nat) (c : Cfg) (i : Nat) : Bool :=
  match c.ths[i]? with
  | none => true
  | some th =>
    match th.term with
    | .let_ _ (.load _ a) _ =>
      match evalAt th.env a with
      | some (t, [pw]) =>
        match addrOf pw, cellOf t with
        | some _, some (.dev, u) => !u.devMemCellOK || !(havocVals V u).isEmpty
        | _, _ => true
      | _ => true
    | .cas _ _ w _ _ _ _ _ =>
      match evalAt th.env w with
      | some (t, [pw]) =>
        match addrOf pw, cellOf t with
        | some _, some (.dev, .fix _ wd) => !wd.wide32 || V.any (· < pw2 wd)
        | _, _ => true
      | _ => true
    | .let_ _ (.fetch _ _ _ a _) _ =>
      match evalAt th.env a with
      | some (t, [pw]) =>
        match addrOf pw, cellOf t with
        | some _, some (.dev, .fix _ wd) => !wd.wide32 || V.any (· < pw2 wd)
        | _, _ => true
      | _ => true
    | .let_ _ (.ext (.takeBack _ τ _) _) _ => !τ.lendCellOK || !(takeVals V τ).isEmpty   -- (Lend)
    | _ => true

/-- (Dev, R5) `machineE` with the havoc move as a further thread move: `(i, .thr)` is a `machineE` thread move, or a
`HavocStep` of `i` after which `i` is certified (as `Step.havoc`). Promise and environment moves are `machineE`'s. -/
def mstepH (p : Prog) (k : Promises.Knobs) (arch : Arch) (c : Cfg) : Nat × Lbl → Cfg → Prop
  | (i, .thr), c' => mstepE p k arch c (i, .thr) c' ∨ (HavocStep k arch c i c' ∧ Certified p k arch c' i)
  | l, c' => mstepE p k arch c l c'

/-- (Dev, R5) The liveness system of the certificate theorems: `machineE` plus havoc reads of device memory. -/
def machineH (p : Prog) (k : Promises.Knobs) (arch : Arch) : LSys where
  L := Nat × Lbl
  S := mstepH p k arch
  actor l := some l.1
  thr i := (i, .thr)

/-- Thread `i`'s `machineH` thread-label moves from a promise-free configuration: thread, extern and spawn steps
(a promise-free successor is certified by `Solo.refl`; `certB 0` is `noPromises`). (M1) Device values from the scenario
set `V`: a `devChoice w` site offers one successor per in-range value of `V`. (Dev, R5) Havoc moves with read values
from `V` (`havocSuccs`). -/
def movesPF (p : Prog) (k : Promises.Knobs) (arch : Arch) (V : List Nat) (c : Cfg) (i : Nat) : List Cfg :=
  threadSteps p k arch c i ++ extSuccs p k arch { solo := 0, io := V } c i ++ TermSpawnSuccs.spawnSuccsAt p c i ++
    havocSuccs k arch V c i

/-- (D4) Thread `i`'s `machineE` environment moves (spurious wakes) from a promise-free configuration. -/
def wakesPF (p : Prog) (k : Promises.Knobs) (arch : Arch) (c : Cfg) (i : Nat) : List Cfg :=
  wakeSuccs p k arch { solo := 0 } c i

/-- (D4) All environment moves at `c`: every thread's spurious wakes, in thread order. -/
def envsPF (p : Prog) (k : Promises.Knobs) (arch : Arch) (c : Cfg) : List Cfg :=
  (List.range c.ths.size).flatMap (wakesPF p k arch c)

/-- `Progress c c' i`, decided at the addresses of `c'`'s memory. -/
def progB (c c' : Cfg) (i : Nat) : Bool :=
  decide (c.mem.size < c'.mem.size) || (locs c').any fun b => decide (cohOf c i b < cohOf c' i b)

/-- Why a rank holds no fair livelock: no move inside it, or a thread outside the crash set that can move at every
quiet node of the rank and never moves inside it. -/
inductive Just
  | noSpin
  | unfair (i : Nat)
  deriving DecidableEq, Repr

/-- The certificate: `nodes[0]` is the start; `succ[v][i]` lists the node of each move of
`movesPF (canon nodes[v]) i`, in that order; `rank` and `just` are the liveness part; (D4) `envs[v]` lists the node
of each environment move of `envsPF (canon nodes[v])`, in that order (absent: none). -/
structure Cert where
  nodes : Array Cfg
  succ  : Array (Array (List Nat))
  rank  : Array Nat
  just  : Array Just
  envs  : Array (List Nat) := #[]

/-- No thread of `c` has a promise out. -/
def pfB (c : Cfg) : Bool := c.ths.all fun th => th.promises.isEmpty

section
variable (p : Prog) (k : Promises.Knobs) (arch : Arch) (X : List Nat) (V : List Nat) (ct : Cert)

/-- Node `v`, canonical. -/
def Cert.nd (v : Nat) : Cfg := canon (ct.nodes[v]?.getD default)
/-- The claimed targets of thread `i`'s moves at node `v`. -/
def Cert.tg (v i : Nat) : List Nat := ((ct.succ[v]?.getD #[])[i]?).getD []
def Cert.rk (v : Nat) : Nat := ct.rank[v]?.getD 0
def Cert.js (v : Nat) : Just := ct.just[ct.rk v]?.getD .noSpin

/-- Thread `i`'s moves at node `v`, paired with their claimed targets. -/
def Cert.mt (v i : Nat) : List (Cfg × Nat) := (movesPF p k arch V (ct.nd v) i).zip (ct.tg v i)
/-- (D4) The claimed targets of the environment moves at node `v`. -/
def Cert.te (v : Nat) : List Nat := ct.envs[v]?.getD []
/-- (D4) The environment moves at node `v`, paired with their claimed targets. -/
def Cert.me (v : Nat) : List (Cfg × Nat) := (envsPF p k arch (ct.nd v)).zip (ct.te v)

/-- No thread outside `X` has a `Progress` move at node `v`. -/
def Cert.quiet (v : Nat) : Bool :=
  (List.range (ct.nd v).ths.size).all fun i =>
    X.contains i || (movesPF p k arch V (ct.nd v) i).all fun e => !progB (ct.nd v) e i

/-- The local conditions at node `v`. (D4) An environment edge needs a node and a non-increasing rank between
quiet nodes (it is no thread's move, so it may stay inside any rank); the justification test is made per edge, as
for thread edges. -/
def Cert.nodeOK (v : Nat) : Bool :=
  let c := ct.nd v
  pfB c && decide (ct.rk v < ct.just.size) &&
  ((List.range c.ths.size).all fun i =>
    havocVOK V c i &&
    decide ((movesPF p k arch V c i).length = (ct.tg v i).length) &&
    (ct.mt p k arch V v i).all fun (e, w) =>
      decide (w < ct.nodes.size) && decide (cfgKey e = cfgKey (ct.nodes[w]?.getD default)) &&
      (!(ct.quiet p k arch X V v && ct.quiet p k arch X V w) ||
        (decide (ct.rk w ≤ ct.rk v) &&
          (!decide (ct.rk w = ct.rk v) || (decide (ct.js v ≠ .noSpin) && decide (ct.js v ≠ .unfair i))))) &&
  (!ct.quiet p k arch X V v ||
    match ct.js v with
    | .noSpin => true
    | .unfair i => !X.contains i && !(movesPF p k arch V c i).isEmpty)) &&
  decide ((envsPF p k arch c).length = (ct.te v).length) &&
  (ct.me p k arch v).all fun (e, w) =>
    decide (w < ct.nodes.size) && decide (cfgKey e = cfgKey (ct.nodes[w]?.getD default)) &&
    (!(ct.quiet p k arch X V v && ct.quiet p k arch X V w) || decide (ct.rk w ≤ ct.rk v)) &&
    (!ct.quiet p k arch X V v ||
      match ct.js v with
      | .noSpin => true
      | .unfair i => !X.contains i && !(movesPF p k arch V c i).isEmpty)

/-- **The checker.** -/
def check (c0 : Cfg) : Bool :=
  decide (0 < ct.nodes.size) && decide (ct.succ.size = ct.nodes.size) && decide (ct.rank.size = ct.nodes.size) &&
  decide (cfgKey c0 = cfgKey (ct.nodes[0]?.getD default)) &&
  (List.range ct.nodes.size).all (ct.nodeOK p k arch X V)

/-- No node has a spawn move. -/
def noSpawnB : Bool :=
  (List.range ct.nodes.size).all fun v =>
    (List.range (ct.nd v).ths.size).all fun i => (TermSpawnSuccs.spawnSuccsAt p (ct.nd v) i).isEmpty

/-- Every node without a move is final. -/
def noStuckB : Bool :=
  (List.range ct.nodes.size).all fun v =>
    (ct.nd v).final || (List.range (ct.nd v).ths.size).any fun i => !(movesPF p k arch V (ct.nd v) i).isEmpty
end

/-- A thread present at some point of the run that never crashes (`Live` counting spawned threads). -/
def LiveS {L : Type} (r : LRun L) (D : Nat → Option Nat) (i : Nat) : Prop :=
  (∃ n, i < (r.cfg n).ths.size) ∧ D i = none

/-- `Fair` (F4) with `LiveS` for `Live`: spawned threads are scheduled fairly too. -/
structure FairS (sys : LSys) (r : LRun sys.L) (D : Nat → Option Nat) : Prop where
  weak : ∀ i, LiveS r D i → Ev (fun n => ∃ c', sys.S (r.cfg n) (sys.thr i) c') →
    Often (fun n => r.lbl n = some (sys.thr i))
  prog : ∀ i, LiveS r D i →
    Often (fun n => ∃ c', sys.S (r.cfg n) (sys.thr i) c' ∧ Progress (r.cfg n) c' i) →
    Often (fun n => r.lbl n = some (sys.thr i) ∧ Progress (r.cfg n) (r.cfg (n + 1)) i)

/-- `Livelock` with `LiveS`. -/
def LivelockS (sys : LSys) (r : LRun sys.L) (D : Nat → Option Nat) : Prop :=
  ∃ n₀, Frozen r n₀ ∧ ∃ i, LiveS r D i ∧ Often (fun n => r.lbl n = some (sys.thr i))

/-- The run takes no promise step (environment wakes are allowed in promise-free runs). -/
def PromiseFreeRun {p : Prog} {k : Promises.Knobs} {arch : Arch} (r : LRun (machineE p k arch).L) : Prop :=
  ∀ n i, r.lbl n ≠ some (i, .prom)

/-- (Dev, R5) The `machineH` run takes no promise step (environment wakes and havoc moves are allowed). -/
def PromiseFreeRunH {p : Prog} {k : Promises.Knobs} {arch : Arch} (r : LRun (machineH p k arch).L) : Prop :=
  ∀ n i, r.lbl n ≠ some (i, .prom)

/-- The run's `devChoice` results lie in the scenario's device value set `V`: every thread move `(i, .thr)` taken at a
`devChoice` site binds `cst (.num v)` with `v ∈ V`. Its `devMap`, `devMapR`, `lnTry`, `lendTry`
and `devMapO` results are `0` or in `V`: every thread move taken at a `devMap`, `devMapR`, `lnTry`, `lendTry` or
`devMapO` site binds `cst (.num v)` with `v = 0`, or `v ∈ V` and `v < 2 ^ 64`; with no value of `V` in range, no run past a `devChoice` site is covered, and with no nonzero value below `2 ^ 64` in `V`, only `devMap`'s
failure result is covered. (Dev, R5) And every havoc move the run takes
(a read of device memory) is a `machineE` move or one with read values from `V` (`havocSuccs`). Environment and promise
moves are unconstrained; vacuous for programs without `devChoice` or `devMap` and runs without havoc moves. The theorems cover only havoc
reads with values in `V`. (`V` is not `X`, the exempt thread set.) Liveness under havoc holds only when a poll's
progress does not depend on the device: a thread polling a device cell may read "not ready" forever (havoc is
adversarial within `V`), so `check` rejects it unless the poller is in `X` or `V` is restricted. (counter) And the
run takes no thread move at a counter read: the theorems cover a run only up to its first counter read. -/
def ScriptedRun {p : Prog} {k : Promises.Knobs} {arch : Arch} (V : List Nat) (r : LRun (machineH p k arch).L) : Prop :=
  (∀ n i th x w a e, r.lbl n = some (i, .thr) → (r.cfg n).ths[i]? = some th →
    th.term = .let_ x (.ext (.devChoice w) a) e →
    ∃ v, v ∈ V ∧ ((r.cfg (n + 1)).ths[i]?).bind (·.env.head?) = some (x, (ExtName.devChoice w).sig.2, [cst (.num v)])) ∧
  (∀ n i th x m d τ kq a e, r.lbl n = some (i, .thr) → (r.cfg n).ths[i]? = some th →
    (m = .devMap d τ kq ∨ m = .devMapR d τ kq ∨ (∃ kI, m = .lnTry d τ kI) ∨ (∃ kI, m = .lendTry d τ kI) ∨ ∃ kI, m = .devMapO d τ kI) → th.term = .let_ x (.ext m a) e →
    ∃ v, (v = 0 ∨ v ∈ V ∧ v < 2 ^ 64) ∧
      ((r.cfg (n + 1)).ths[i]?).bind (·.env.head?) = some (x, m.sig.2, [cst (.num v)])) ∧
  (∀ n i, r.lbl n = some (i, .thr) → HavocStep k arch (r.cfg n) i (r.cfg (n + 1)) →
    mstepE p k arch (r.cfg n) (i, .thr) (r.cfg (n + 1)) ∨ r.cfg (n + 1) ∈ havocSuccs k arch V (r.cfg n) i) ∧
  (∀ n i th x a e, r.lbl n = some (i, .thr) → (r.cfg n).ths[i]? = some th → th.term ≠ .let_ x (.ext .counter a) e) ∧
  -- (Lend) `lend`'s bus word: 0 or a nonzero value of `V` below `2 ^ 64` (as `devMap`'s result)
  ∀ n i th x d τ kq a e, r.lbl n = some (i, .thr) → (r.cfg n).ths[i]? = some th →
    th.term = .let_ x (.ext (.lend d τ kq) a) e →
    ∃ v, (v = 0 ∨ v ∈ V ∧ v < 2 ^ 64) ∧
      ((r.cfg (n + 1)).ths[i]?).bind (·.env.head?) = some (x, (ExtName.lend d τ kq).sig.2, [cst (.num 0), cst (.num v)])

/-- `Doc.finalOutcomes`' row of a configuration: each thread's result, then the last value at each watched
`(label, offset)`. -/
def outcome (m : Nat) (watch : List (Nat × Nat)) (c : Cfg) : List (Option (List Val)) × List (Option Val) :=
  ((List.range m).map fun i => (c.ths[i]?).bind TermSmoke.resWs,
   watch.map fun (l, o) => TermSmoke.lastAt c ⟨l, o⟩)

end TermLiveCert
