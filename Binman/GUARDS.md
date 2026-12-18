# Step guards: observations and obligations

Every step of `Binman/Model.lean` fires only when its guard holds. Each guard conjunct
is one of two kinds:

* **Observable (O)**: the acting agent can test it by reading its own state, a mark
  bit, a header word, a counter, a buffer or a program counter. An implementation tests
  it.
* **Obligation (P)**: a fact about the whole system that no single read shows. The
  implementation must make it true by construction, and the theorems hold only for
  runs in which it is true. The obligations are listed at the end.

The theorems (T1 to T6, `Binman/Theorems.lean`) assume `D.f4 = D.f5 = true` and
`Reach`. Steps that require `D.f5 = false` cannot fire under that assumption.

## Mutator and kernel steps

| Step | Guard conjunct | Kind |
|------|----------------|------|
| ld, st, mv, nul, rc, rb, pk, frT | `ctxOK` = `runs` (t < nt, not parked, cpu < nc, `seen t = cseen (cpu t)`) | P1 (dispatch only after the flip) |
| | `pc t h = idle`, and the handler is idle when the thread context acts | P2 (one operation per context; a thread does not run under its own handler) |
| ld, st, mv, nul, rc, rb, al | `¬ deep t i` for every slot touched | P3 (the frontier: a slot beyond it is never touched before its frame is healed) |
| ld, st | `slot t i = ptr a e o` | O (the value in hand) |
| frT | `deep t i` | O (the return barrier sees the frontier marker) |
| al | `avail b` (`¬ live b ∧ ¬ ev (reg b)`) | P4 (the allocator hands out only free memory outside the evacuation set) |
| | `b ≠ tid u` for every u | P14 (ordinary allocation never uses the thread-object space) |
| sl, hl | `pc t h = slow …` / `heal …` | O (program counter) |
| base steps (`Large.lean`) | no new object in a held tail region, none large; no tail region or large head's region in `ev` | P19 (the large-object space is separate) |
| lal | as `al`, `big a`; the tail region `tl a` not held, empty, outside `ev`, distinct from the head's region | P4, P14, P19 |
| lrel | `H r`; (fix) the head of every large object with tail `r` is dead | P19 (swept by head mark) |
| lld | `ctxOK`, `¬ deep t i`, `slot t i = ptr a e o`, `big a` | P1, P3, O |
| ck | t < nt, not parked, cpu < nc, both contexts idle | O (the kernel at a safe point) |
| | `seen t < ep` | O (mask epoch against the global epoch) |
| | `∀ i, ¬ deep t i` | P5 (the previous frontier is finished before the next flip) |
| | every context on the same CPU idle | P6 (checkpoint atomicity; see the abstractions) |
| cAck | no unparked thread on CPU c | O (the kernel's run queue) |
| res | parked, c < nc | O |
| | `¬ ex t` (an exited thread is never resumed) | O (kernel thread state) |
| | every context on CPU c idle | P6 |
| | `seen t < ep → ∀ i, ¬ deep t i` | P5 |
| mg | `ctxOK`, `seen t = cseen c`, contexts on c idle | P1, O (epoch compare), P6 |
| sp | parent `ctxOK`; child descriptor parked and c < nc | P1, O (kernel thread table) |
| | child descriptor exited (`ex u`) or parked in `park` (`sv u`), not waiting in the kernel | O (kernel thread table) |
| | the descriptor's thread object is free (`avail (tid u)`) | P15 (reuse only after the old object is freed) |
| | the parent's slot `j` is not deep | P3 |
| | (effect) a fresh thread object at `tid u` (new identity), its `ThreadId` into slot `j` | P15 |
| | the parent's argument slots are not deep | P3 |
| | (effect) an argument copied from a parent whose mask is not the current epoch starts deep | P10 |
| pkP (park in `park`) | `ctxOK t`, thread context idle | P1, P2 |
| | no slot deep | P3 |
| | slots at or beyond `nf` are null (the saved stack fits the object) | P12 |
| | `slot t k = ptr (tid t) e o`: the thread holds its own object | O (the reference in hand) |
| | (effect) slots saved into the fields of `tid t`, slots nulled, parked, `sv t` set | P11 |
| wk (wake) | woken thread `t < nt`, parked, `sv t` | O (kernel thread table) |
| | the waker `w` runs, `¬ deep w k`, `slot w k = ptr (tid t) e o` | P1, P3, O (the waker holds the `ThreadId`) |
| | (effect) the saved stack is restored healed, mask := `ep`, no slot deep, `sv t` cleared | P11 |
| res | `¬ sv t` (a thread parked in `park` resumes only through `wk`) | O (kernel thread state) |
| ex (exit) | `ctxOK t`, contexts idle | P1, P2 |
| | no slot deep | P16 (exit closes the frontier before releasing the stack) |
| | (effect) parked, `ex t`, slots nulled (the stack released) | O |

## Collector steps

| Step | Guard conjunct | Kind |
|------|----------------|------|
| scP | parked, `seen t < ep` | O (kernel thread table, epoch compare) |
| | `∀ i, ¬ deep t i` | P5 |
| frC | `deep t i` | O (frontier marker) |
| h1 | `cp = done`, `∀ x, cop x = none` | O (collector state) |
| h1, h1c, h3, h3c | `hsDone` (every unparked thread and every CPU has adopted `ep`) | P7 (handshake completion) |
| fl, rS, rX | `c < nc` / `cp`, `rstage` | O |
| tr | `cp = trace`, `q x`, no scan in progress | O (the queue, collector state) |
| trM | `cp = trace`, `q x`, no scan in progress | O |
| trR | the object under scan, `f < nf`, field not yet scanned, no read in flight | O (collector state, the object's size) |
| trC | the read in flight `(f, v)` | O (collector state); the heal is a compare-and-swap of `v` (P8) |
| trE | every field `f < nf` scanned, no read in flight | O; covers every field of the object (P9) |
| rB5 | `buf c` empty | O, atomic read (abstraction A1) |
| rQ5 | every `rbuf c`, queue empty | O |
| | `∀ t, seen t = ep ∧ ∀ i, ¬ deep t i` | P7, P5 |
| rA5 | thread parked, or both contexts idle | O (the thread itself at a safe point) |
| rE5 | every `rack t`, no scan in progress | O |
| | `cnt c = r0 c` for every CPU, `ccnt = rc0` | O; the reads may be ragged (theorem `ragged`) |
| ch | `cp = ended`; chosen regions are not young | O (young bit per region) |
| | no chosen region holds a thread object (`reg (tid u)`) | P13 |
| | the free rule (no mark bit in the region, not young) | O (mark bitmap) |
| cpy | `cp = copy`, `ev (reg x)`, `mark x`, `rs x = untouched`, `cop x = none` | O (evacuation set, mark bitmap, header word, collector state) |
| | `avail b` | P4 (copy destinations come from free memory outside the evacuation set) |
| | `b ≠ tid u` for every u | P14 |
| ins | `cop x = some b` | O (collector state; the install is a compare-and-swap on the header) |
| rd | `∀ x, ev (reg x) → mark x → rs x ≠ untouched` | O (scan the mark bitmaps of the evacuation regions and read each header) |
| | `∀ x, cop x = none` | O |

`cpy` does not test `live x`: liveness of a marked object in an evacuation region is
proved (invariant `markL`), not assumed.

## Obligations

* **P1** A thread runs only if its mask epoch equals its CPU's: the kernel flips a
  thread before dispatching it on a CPU that has acknowledged a newer epoch.
* **P2** A context starts one operation at a time and finishes it (load, slow path,
  heal) before the next. A handler may interrupt its thread mid-load, but the thread
  does not resume under its own active handler.
* **P3** Compiled code never reads or writes a slot beyond the stack frontier. A frame
  is healed (by the thread's return barrier or by the collector) before it is used.
* **P4** Allocation and copy destinations are free addresses outside the evacuation
  set.
* **P5** When a thread is flipped (checkpoint, resume, collector scan of a parked
  thread) and when the final round observes emptiness, no slot of that thread is left
  beyond a previous frontier.
* **P6** A checkpoint, resume or migration happens with every context on the target
  CPU idle. With A3 this hides only interleavings in which handlers wait.
* **P7** The collector advances a phase only after every unparked thread and every CPU
  has acknowledged the current epoch (counting acknowledgements must be exact).
* **P8** (scan one field at a time) The collector heals a field with a compare-and-swap
  against the value it read. If the swap fails, a mutator has stored or healed the field
  in between; the collector then pushes nothing for that field. A plain store could
  overwrite a mutator's store.
* **P10** (spawn) The child takes its CPU's mask. Any argument word the kernel copied raw
  from a parent whose mask is older than the current epoch must be reloaded through the
  barrier (healed) by the child's entry before use. Reloading every argument word
  unconditionally satisfies this. Without the reload an object is lost (`CexSp`).
* **P11** (threads as objects) A thread parked in `park` keeps its stack only in its
  thread object, which is reached only through `ThreadId` references (ordinary fields and
  slots). The thread's own reference is an ordinary slot, healed at every checkpoint like
  the others (the own-slot rule). Waking restores the saved stack through the barrier
  (each restored word is healed, the wake-up shading) and sets the mask to the current
  epoch. Without the heal a word saved before the flip would be used with a stale colour.
* **P12** A saved stack fits in its thread object (at most `nf` words).
* **P13** The thread-object space is never chosen for evacuation, so thread objects do not
  move (`TInv`).
* **P14** Ordinary allocation and copy destinations never use the thread-object space.
* **P15** (descriptor reuse) A descriptor is reused only once its old thread object has
  been freed by choose (it is then unreachable: no `ThreadId` of the old incarnation is
  left, `sp_needs_free`). Spawn allocates a new thread object with a fresh identity and
  returns its `ThreadId`, so a `ThreadId` names one incarnation (`sp_fresh`, `tid_cur`).
  Reusing the descriptor's object as is lets a stale `ThreadId` name, and wake, the new
  incarnation (`CexTid`).
* **P16** An exiting thread finishes its frontier (no frame beyond it) before it releases
  its stack.
* **P17** (derived pointers, rule V-3) Whenever a base slot is rewritten with a reference to
  the same object (checkpoint, frame return across the frontier, collector scan of a parked
  thread, wake-up), every derived pointer of that base is rebuilt from the new base address
  in the same atomic step. A derived pointer whose base slot gets another object is dead.
  A pinned or untouched base heals to the same address (`rebuild_pinned`). Without the
  rebuild an access goes through a moved object (`CexDer`).
* **P18** (stack copies, rule S-7) A thread's stack copy holds the frontier lock from the
  read of its frames to the switch onto the new stack. While the lock is held the collector
  does not scan, heal or wake that thread and the thread does not run, so the snapshot taken
  at the start equals the slots installed at the switch (`reachK_inv`, `frC_blocked`). The
  frontier is a per-thread field adjusted at the switch. Without the lock the switch
  reinstalls a slot healed in between, and a load goes through a moved object (`CexStk`).
* **P19** (large objects) A large object's tail regions belong to the large-object
  space: the ordinary allocator never hands out an address in them, they are released only
  after the head has been freed (swept by head mark, never by choose's per-region free test),
  and neither a head's region nor a tail region is ever in the evacuation set (`LInv.ofReach`,
  `large_keep`, `large_noev`). Choose's free test applied to a tail region releases the tail of
  a marked object, since the mark bit sits at the head (`CexLarge`).
* **P20** (root treatment) A root treatment in a marking epoch
  pushes, and bumps its CPU's push counter, only for a non-good, non-null reference: a null
  reference, or one already good in the epoch, neither pushes nor counts (`healToBuf`,
  `healToQ`). A good reference's target is already shaded (`good_shaded`), so nothing is lost.
  Under the rule "every root treatment counts" a thread that rebinds null references once per
  round keeps the final round from ever ending although nothing is pushed (`CexLive.livelock`).
  Under the rule above, the same round ends (`CexLive.fixed`).
* **P21** (progress of the handshake; chosen: a per-CPU budget, which implies `FPrio`) While an
  unparked thread on a CPU is not flipped (its checkpoint and the CPU's acknowledgement are
  pending), no context on that CPU starts an operation, and no thread on it parks, exits or
  migrates; operations already in flight finish (`Prio`). Under this rule and weak fairness of
  the checkpoint, the CPU acknowledgement, the slow path, the heal and the collector's frontier
  heal, both handshakes end (`hs_ends`, `hs3_ends`). Weak fairness of the checkpoint alone is
  not enough: a thread that loads continuously enables it only between loads
  (`CexStarve.starve`). Strong fairness is not enough either: two threads on one CPU whose loads
  overlap keep every checkpoint on that CPU disabled for ever (`CexOverlap.overlap`; the run is
  weakly fair to every other step and strongly fair to `ck` and `cAck`). Runtime counterpart:
  the dispatcher and the handler entry of a CPU with a pending acknowledgement run
  the checkpoint before anything else; the CPU is held for the operations in flight plus the
  healing of the pending thread's frames beyond its frontier.
  A weaker form suffices (`FPrio`): during one handshake, each CPU sees finitely many operation
  starts (or threads parking, exiting or migrating) while an acknowledgement is pending on it;
  then both handshakes end (`hsF_ends`, `hs3F_ends`). A fixed bound `k` per CPU and handshake
  (`BPrio k`) implies it (`hsB_ends`, `hs3B_ends`), and `Prio` implies `BPrio 0`
  (`bprio_of_prio`; not conversely: `BPrio` constrains only stretches with a fixed epoch).
  Runtime counterpart: a per-CPU budget of `k` new operations once the acknowledgement is
  posted; when it is spent, the dispatcher and the handler entry run the checkpoint first.
  The runtime is to follow this budget, with `k` a build constant starting at
  8 and measured later. The budget is armed when the acknowledgement is posted, but `Start`
  counts from the epoch change (`PendOn`), so starts on a CPU before it observes the new epoch
  are not counted against `k`. The rule therefore implies `FPrio`, whatever `k` is, provided the
  budget is armed after finitely many steps; the theorems it relies on are `hsF_ends` and
  `hs3F_ends`. `hsB_ends` and `hs3B_ends` give the bound `k` when the budget is counted from the
  epoch change. `Prio`, `hs_ends` and `hs3_ends` stay (the strongest rule, not the runtime's).
  A context interrupted inside a load's fast path is driven to its next safe point before the
  CPU's checkpoint, so a passed fast path is one step; otherwise it counts as a start.
* **P22** (the final round is abandoned only after it failed) The collector leaves a final
  round before its end only at stage 2, after the wave, when a push was counted since the
  round's start or a scan is open (`Abandon`, `RFail`). `rX` is always enabled in the model,
  so without this rule no fairness gives termination. Runtime counterpart: the collector's
  loop never gives up a round midway; it restarts a round only after a failed comparison.
* **Termination of marking** (`mark_ends`) From the start of tracing, marking ends in every
  infinite run that is weakly fair, on effects, to the collector's steps (`fl`, `tr`, `scP`,
  `frC`, `rS`, `rB5`, `rQ5`, `rA5`, `rE5`, `rX` when the round failed) and to the slow path and
  the heal of every context (`MFair`), under P22 and A14. The argument needs P20 (a rebind of
  good references pushes nothing): once every thread is flipped, the threads not flipped, the
  slots beyond a frontier, the unmarked live objects, the saved stacks with a reference that is
  not good and the fields of live objects that are not good only shrink, and every push takes
  an element out of one of them (`tr_push`); when they stop shrinking, no load takes the slow
  path any more, the counters stop, and the next round ends. Strong fairness of the wave
  (`rA5`) is not needed.
* **P9** The end of a scan comes only after every field of the object has been read and
  healed. Every object has at most `nf` fields, and a store never writes a field at or
  beyond `nf` (`st` guard `f < nf`).

## Rule names used in the Lean files

* **Rule F-2** (the slow path does not depend on the mask) A slow path is entered with the
  mask of the current phase or of the one before, and it does not read the mask: its result
  is the same whatever the masks are. `T6`, `T6W` and `T6MW` prove this of the model's slow
  path.
* **Rule S-7** (stack copies under the frontier lock) A thread's stack copy holds the
  frontier lock from the read of its frames to the switch onto the new stack (obligation
  P18; `Binman/StackCopy.lean`; without it, `CexStk`).
* Rules D-1 (`Binman/VarD.lean`) and V-3 (`Binman/Derived.lean`) are stated where they are
  modelled; the fixes F4, F5 and F6 are stated in `Binman/Model.lean`.
* **H1, H2, H3** (the phases of a cycle) H1 (`h1`, then `h1c` once every unparked thread and
  every CPU has adopted the new epoch) starts marking; H2 is the rounds that end marking, the
  last of them the final round (`rS` to `rE5`); H3 (`h3`, then `h3c`) discards the queue and
  the mark buffers and starts relocation.

## Model abstractions (current)

* **A1** With `fs = false` the object scan `tr` is one atomic step (one object, all its
  fields). With `fs = true` the scan is a start step, then per field a read and a separate
  heal compare-and-swap, then an end step, all interleaved with the mutators. The theorems
  hold for both.
* **A2** Each buffer read and each single counter read in the final round is atomic. The
  step `rE5` reads all counters together, but `Binman/Ragged.lean` (theorem `ragged`) proves
  that reading them one at a time, at unrelated moments after the wave, gives the same
  conclusion as T4.
* **A3** The checkpoint `ck` is one atomic step.
* **A4** The descriptor set is fixed (`nt`). Exit (`ex`) is one atomic step. Spawn (`sp`)
  reuses an exited descriptor, or one parked in `park` whose object has been collected; the
  allocation of the new thread object and the copy of the arguments are one atomic step.
* **A5** Every descriptor's slots are roots. A thread parked in `park` (`pkP`) has null
  slots, so its stack is reachable only through its thread object; a thread waiting in the
  kernel (`pk`) keeps its slots as roots. Parking, waking and the save are each one
  atomic step.
* **A9** The save area (the fields of the thread object) is not cleared on wake. This only
  retains more.
* **A6** Device memory is modelled only in the separate systems of `Binman/Dev.lean` and
  `Binman/DevS.lean` (below); the cycle model itself has none.
* **A10** (derived pointers, `Derived.lean`) A derived pointer is the address of its base's
  object (no offset: an interior offset adds nothing to the argument). It is formed (`dmk`)
  and used (`dld`, a load) only by a running thread, with its base slot not deep. The rebuild
  is part of the step that heals the base.
* **A11** (stack copies, `StackCopy.lean`) A stack copy is two steps, start (snapshot of the
  slots) and switch (install of the snapshot). The relocation delta is abstracted away: the
  model has no stack addresses, so the switch changes no slot address. The lock is a flag
  on the copying thread; under it only steps that do not touch that thread are enabled.
* **A12** (large objects, `Large.lean`) A large object is a head (an ordinary address, which
  holds the mark bit and the fields `ld`/`st` reach) plus one tail region of its own; an
  access to the tail is a step `lld` through a usable reference to the head. Allocation of the
  head and the tail is one step. The tail holds no references (none are traced from it).
* **A13** (liveness, `Live.lean`) A run is an infinite sequence of steps from a reachable
  state. Fairness is stated on the run: weak fairness of an action (eventually always enabled
  implies infinitely often taken) and strong fairness (infinitely often enabled implies
  infinitely often taken). The liveness counterexamples are periodic schedules: a finite
  prefix to a reachable state, then one fixed period repeated forever. `CexLive.livelock` runs
  the model extended with one step, the old-rule `rebind` (`StepO`).
* **A14** (finite frontiers) Every thread has finitely many slots beyond its frontier at
  every point of a run (`DFin`): a checkpoint or resume leaves finitely many unhealed frames.
  The model's `ck` and `res` take an arbitrary set; with an infinite one, neither the
  checkpoint nor the final round could ever be enabled. Runtime counterpart: stacks are finite.
* **A15** (fairness on effects) A fairness assumption names an action's enabling condition
  and a property of the next state that the action establishes (for example, the slot is no
  longer beyond the frontier after `frC`). Each assumption is implied by weak fairness of the
  action itself, so the theorems also hold under action-based fairness. The field-by-field
  scan (`D.fs`) is not covered by `mark_ends`.
* **A7** The collector's copy of an object (`cpy`) is one atomic step: the new copy's
  header and fields appear at once. Obligation: the copy's header and every field must be
  complete and visible before the install that publishes the forwarding word (release
  ordering on AArch64; the install is the publishing compare-and-swap).
* **A8** The forwarding word and the pin live in the old object's header word (the word
  just before the object, between the regions). The other header placement (header before
  the trace words, at a distance stored in the header itself) is not modelled.

## Variant (d): a context copies (`Binman/VarD.lean`)

The step `tcp` is added in a separate relation `StepVD` (the steps of `Step`, and `tcp`);
the base model and its theorems are unchanged.

| Step | Guard conjunct | Kind |
|------|----------------|------|
| tcp | `pc t h = slow … (ptr x …)` | O (program counter: inside the slow path of a load) |
| | `cp = copy` (rule D-1) | O (the collector publishes that the H3 handshake is complete) |
| | `ev (reg x)`, `mark x` | O (evacuation set, mark bitmap) |
| | `rs x = untouched`, `cop x = none` | O (the claim: a compare-and-swap on the header, untouched and unclaimed to claimed) |
| | `avail b` | P4 (the destination is free memory outside the evacuation set: the thread's own allocation buffer) |
| | `∀ u, tid u ≠ b` | P14 (no copy into a thread-object address) |

The install of a thread's copy is the existing step `ins` (claimed and untouched to moved);
a pin still wins against a claim (the install then fails and the copy is discarded).

* **Rule D-1** A context copies only once the H3 handshake is complete; before that it pins.
  Without it a copy can be installed while a thread that has not flipped still writes the
  old copy by its fast path (`Binman/CexD.lean`, `lost_store`).
* **AD1** The thread's copy is one atomic step, as the collector's. Justification (by hand, not
  in the model): while `x` is untouched in the copy phase no context writes it (T1: an object
  of the evacuation set that a context uses is pinned), so a copy that is interrupted by a
  pin is discarded and a copy that is not interrupted read a frozen object.
* **AD2** One claimant per object. Copies that race without a claim (ZGC: several copies, the
  first install wins) are not modelled.

## Variant (d+): racing copies, copy at resume (`Binman/VarDP.lean`)

The target design. A separate relation `StepP` over states `SP` (a base state and the copies
in flight `pd`). There is no claim bit, so AD2 does not apply to (d+).

| Step | Guard conjunct | Kind |
|------|----------------|------|
| tcp (thread copies) | `pc t false = slow … (ptr x …)` | O (inside its slow path) |
| | `pd (thread t) = none` | O (its own state) |
| | `cp = copy`, `ev (reg x)`, `mark x`, `rs x = untouched` | O (phase word, evacuation set, mark bitmap, header) |
| | `b` fresh: `avail b`, not a thread object, not another copier's buffer | P4, PD1 |
| wcp (worker copies) | the same, for a worker (the collector, or the kernel for a resuming thread) | as above |
| ins (install) | a copy in flight | O; the compare-and-swap on the header decides (untouched to moved, else discard) |
| base steps | not `cpy`/`ins` (the collector copies with `wcp`/`ins`) | modelling |
| | no step makes a copier's buffer live | PD1 |
| | a thread with a copy in flight does not change its program counter | PD2 (O: it resolves its install before leaving the slow path) |
| | the copy phase ends (`rd`) only with no worker copy in flight | PD3 (O: the collector waits for its workers) |
| | in `cp = copy` the only pinning step is a handler's slow path | PD4 (O: a thread, a resume, a rebind, a frontier heal, a scan or a wake-up first copies every untouched object it would pin; `copy_enabled` shows this is always possible given a fresh buffer) |

* **PD1** A copier's buffer is its own: no allocation, copy or spawn hands it out.
* **PD2** A thread finishes its install (win or lose) before its slow path continues. Needed:
  `CexPD.pd2_needed` drops PD2 alone (PD3 kept). A losing thread copy is still in flight when
  the thread moves on. The copy phase ends, the next cycle's choose frees the address and resets
  its header, and the thread allocates a new object there. The stale install then succeeds (an
  ABA on the header across cycles), and the thread's store into its new object violates T1
  (`T1_fails_pd2`).
* **PD3** The collector ends the copy phase only after its own workers have finished. Needed:
  `CexPD.pd3_needed` drops PD3 alone (PD2 kept). A losing worker copy is still in flight when
  `rd` ends the copy phase, and the same ABA follows (`T1_fails_pd3`). `reachQ_ff`: with both
  guards kept, the relaxed system is (d+).
* **PD4** After the H3 handshake, root heals and thread loads copy instead of pinning; only a
  handler (which cannot allocate) may pin.
* **AD3** (removed) A copy reads all fields in one step. No longer assumed: see the
  field-by-field model below. AD1 is now a theorem (`frozen`, `copyF_exact`).

## Evacuation assists as workers of (d+) (`Binman/AssistDP.lean`)

An evacuation assist (kernel code a thread runs at a safe point, for an allocation) is a worker
of (d+) (`Cid.inr w`). Workers are numbered by any `w : Nat` and carry no CPU, so any number of
assists is covered, and an assist that stops at a step boundary and resumes on another CPU is
the same worker: its thread's migration (`mg`) is a step of (d+) that keeps every copy in flight
(`StepP.mg`). `StepAs` adds two assist steps to (d+): `wdrop` (a RESTART abandons the copy
without running the install; the buffer stays free, the header untouched) and `wmv` (the copy
in flight passes to an idle worker identity). `ReachAs.sim`: every reachable state of `StepAs`
is, with its copies in flight dropped, a reachable state of the base model and satisfies `JP`,
so T1 to T6 hold; `ReachP.toAs`: (d+) is included. `wdrop` and `wmv` leave the base state
unchanged, so the content of `ReachAs.sim` beyond (d+) is that they preserve `JP` (`JP.drop`,
`JP.mv`).

| Step | Guard conjunct | Kind |
|------|----------------|------|
| wcp (assist copies) | as `wcp` of (d+) | as in (d+) |
| wdrop (assist drops its copy) | none (the install is never run) | O (RESTART discards the copy and forgets it) |
| wmv (hand the copy to another identity) | the target identity holds no copy | O (the assist's own state) |
| rd | no worker copy in flight, assists included | PD3' |

* **PD3'** (PD3 for assists) The copy phase ends only when no worker holds a copy in flight,
  and a stopped assist with a copy in flight counts as a worker: a RESTART resolves its install
  (`ins`), drops the copy (`wdrop`, then the install must never run), or stays counted. An
  assist copy left uncounted at `rd` is the run `CexPD.pd3_needed` (an ABA on the header across
  cycles; `T1_fails_pd3`). Runtime: the collector's count of copiers in flight includes
  assists, and is decremented only after the install CAS or the drop.
* **AW** (an assist is a worker) Runtime obligation: an evacuation assist copies only through
  the worker steps (`wcp`, `ins`, `wdrop`, `wmv`): it runs at a safe point of its thread (both
  contexts idle, no slow path open), so PD2, which is about a thread's own slow path, does not
  apply to it; it holds no reference into its copy outside the worker's state, and its thread's
  later steps (park, resume, migrate) do not touch the copy. The model takes this as given: an
  assist that copied from inside a slow path would be a thread copier (`tcp`) and fall under PD2.
* **AL** (liveness of assists) The liveness of the copy phase (`copy_ends`, B3)
  is for the base model's collector copies. Assists that drop their copies forever, or keep a
  copy in flight forever, are not excluded here; that every assist copy is eventually installed
  or dropped (and that the collector itself keeps copying) is a runtime obligation, not
  modelled.

## Variant (d+) with field-by-field copies (`Binman/CopyF.lean`)

A relation `StepF` over states `SF` (a base state and the field-by-field copies in flight). A
copy is a start, one read per field, and an install, interleaved with every other step (thread
and handler stores included). The base steps keep every guard of (d+).

| Step | Guard conjunct | Kind |
|------|----------------|------|
| tcp, wcp (start) | the guards of (d+) `tcp`/`wcp`; no field read yet | as in (d+) |
| rd (read one field) | a copy in flight that has not read field `f`, `f < nf` | O (the copier's own loop); any order, any header state |
| ins (install) | a copy in flight that has read every field below `nf` | O (the copy loop ends before the compare-and-swap) |
| | (effect) header untouched: moved to `b`, the fields read become those of `b`; else discard | O |
| base steps | as in (d+) (PD1 to PD4) | as in (d+) |

No new guard is needed. `ReachF.sim` maps each reachable state onto (d+) (drop the fields read,
keep a ghost snapshot), so T1 to T6 hold (`ReachF.reach`). While the header is untouched every
field read equals the field now (`readF_exact`), because no step writes an untouched, marked
object of the evacuation set in the copy phase (`frozenF`; a store of a thread or a handler
needs a pin, `storeF_pinned`). So a complete copy over an untouched header is exact
(`copyF_exact`) and racing copies agree (`copyF_agree`). A copy torn by a handler's pin and
store between two reads exists, and the install discards it (`WitnessF.witnessTorn`).

## Separate mark buffers for thread and handler context (`Binman/XBuf.lean`)

A relation `StepX sb sc` over states `SX`: a ghost base state, and per CPU and context
(`false` = thread context, also used by the kernel at a safe point; `true` = handler) an entry
array, a top index and a push counter, and the push in flight. A push is three steps, and a
handler may run between any two of them on the same CPU:

1. **read**: the context reads its top index and its counter. The base step that pushes (`sl`,
   `al` in the grey window, the root heals of `ck`, `res`, `rb`, `frT`, `cAck`) happens here in
   full: the ghost base state has the entries buffered and the pushes counted from this step on;
2. **write** (`wr`): the entries go into the array at the top index read;
3. **bump** (`bump`): top := the index read + 1, counter := the counter read + the pushes.

The context index of a push is chosen freely by the model (the simulation holds for any
assignment), so it covers the runtime's assignment. The design is `StepX true true` (separate
buffers and counters). Model.lean and Theorems.lean are
unchanged.

| Step | Guard conjunct | Kind |
|------|----------------|------|
| push (read) | the base step's guards | as in the base model |
| | no push of this context on this CPU in flight | **G1** (O) |
| wr, bump | the push in flight, written / not yet written | O (the context's own code) |
| fl (drain of `c`) | no push in flight on `c`, either context | **G2** (O) |
| rB5 (observe `c`) | no push in flight on `c`; both top indices zero | **G2** (O); A1 per buffer |
| rE5 (end of round) | for every CPU: no push in flight, the sum of the two counters equals the sum read at `rS` | **G2** (O); **G3** |
| h3 (discard) | no push in flight on any CPU | **G2** (O) |
| rS | none: the counters are read remotely, with pushes in flight | O |
| other base steps | as in the base model; they touch no buffer or counter | as in the base model |

* **G1** (runtime counterpart): on each CPU at most one handler push and one thread push
  are in flight. A handler runs with interrupts off, so no handler interrupts a handler; the
  thread side has no safe point inside a push (the slow path, the allocation's grey log, the
  heal routine and the root heals of the kernel paths are not preemptible between their read of
  the top index and their write-back). The kernel's root heals at a safe point (ck, res, rb,
  frT, cAck) push into the thread-context buffer of the CPU, with interrupts off.
* **G2** (runtime counterpart): the collector's drain of a CPU's buffers, the round's
  observation of them, the final counter comparison and the discard at H3 are done on that CPU,
  at a safe point, with interrupts off (a cross-call / the acknowledgement path), so no push is
  in flight there. The round's start (`rS`) may read the counters remotely.
* **G3** (runtime counterpart): the collector reads and compares the sum of both counters of
  each CPU, and drains and observes both buffers.

Why the in-flight entry is unobservable: between the read (where the base push happens) and the
bump, the entry is in the ghost buffer and counted in the ghost counter but not in the arrays or
the concrete counters. `InvX` says: ghost buffer = visible entries ∪ entries of the pushes in
flight; ghost counter = sum of the concrete counters + pushes in flight; each push in flight
read the current top and counter of its own context (G1 and separation: no other context writes
them); the counters read at `rS` are at most the ghost ones. Every step that reads the buffers or
the counters (fl, rB5, rE5, h3, and the collector's trace, which pops only the queue that fl
fills) requires G2, where the difference is zero (`ReachX.vis_idle`, `ReachX.cnv_idle`).
`ReachX.sim` maps every reachable state onto a reachable base state, so T1 to T6 carry over
(`T1x` to `T5x`; T6 is a statement about the base step, which is unchanged). `T4x` is T4 for the
concrete end-of-round test.

Needed (`Binman/CexX.lean`, every guard kept, F4 and F5 on, one thread and its handler on one
CPU):

* `lost_entry`, `lost_entry_freed`, `T2_fails_shared_buf`: one buffer shared by both contexts.
  The handler's push lands at the index the thread read and is overwritten; the handler's slot
  holds `Y`, reachable and unmarked when marking ends, and choose frees it.
* `lost_count`, `lost_count_freed`, `T2_fails_shared_cnt`: one counter shared by both contexts.
  The thread's write-back of a counter read before its handler's pushes hides one later push; the
  round ends with that entry in the buffer, untraced, reachable and unmarked; choose frees it.
* `WitnessX.witnessX`: the lost-entry schedule in the design. While the thread's push is in
  flight its entry is counted but not visible (`hidden`), G2 blocks the drain (`not_idle`), and
  after the bump the drain delivers both entries.

Obligations outside the model (each needs a runtime counterpart):

| Item | Obligation | Kind |
|------|------------|------|
| **G4** memory order (AArch64) | The model runs `wr` before `bump` in program order and lets a reader see an entry only below the top it reads. On AArch64 the push must make its entry writes visible before its top write: a store-release on the top index (or a `dmb ishst` between the entry stores and the top store). Every reader of a buffer (the drain, the observation) reads the top with a load-acquire (or a `dmb ishld` after it) before reading entries below it. The counter write-back has the same release/acquire pairing with the round's counter reads. On x86-64 (TSO) plain stores and loads give this order. | P (runtime) |
| **G5** capacity | Modelled in `Binman/XCap.lean` (`StepKC K`, capacity `K` per buffer). The runtime checks, at step 1 of every push, that the top it read is below `K`. On a full buffer the push does not start: the context fails over to draining (`ovf`: both buffers of its CPU into the collector's queue, under G2, i.e. with interrupts off and no push in flight on the CPU) and retries. `ReachK.sim`: every step is a step of the design without a capacity (`ovf` is the drain), so `InvX` and T1 to T5 hold (`T1k`, `T2k`, `T4k`, `T5k`); `ReachK.cap`: no top beyond `K`, every push in flight read an index below `K`, nothing written at or beyond `K` (no write past the end); `ReachK.noLoss`: the ghost buffer is the visible entries, all below `K`, and the entries in flight (no lost entry). Needed: a naive drop on a full buffer (`StepK K true`: not written, top unchanged, still counted) loses an object (`CexCap.lost_drop`, `lost_drop_freed`, `T2_fails_drop`, K = 1, G1 and G2 kept); on the same run the design drains first and both entries reach the queue (`CexCap.failover`). A handler that finds its buffer full while its own thread is inside a push on the same CPU cannot drain under G2 (`ovf` is not enabled): see G6. | P (runtime) |
| **G6** handler spares | Modelled in `Binman/XSpare.lean` (`StepH K Sp`). Each CPU has a pool of `Sp` spare handler buffers. A handler whose buffer is full (top = `K`, no handler push in flight) swaps it for a spare (`hand`), **without G2**: only the handler writes its buffer, so the swap touches nothing a thread push in flight uses. The full buffer joins the CPU's list of handed-off buffers, which belongs to the CPU's buffer for the collector; the drain (G2) empties the list and refills the pool to `Sp`. Proved: `ReachH.sim` (the ghost base state is reachable; `InvX`, the capacity invariant and the pool invariant `BudInv` hold: handler pushes since the CPU's last drain = (`Sp` − spares left)·`K` + handler top + handler push in flight), `ReachH.cap` (no write past the end), `ReachH.noLoss` (ghost buffer = visible entries below `K` ∪ handed-off entries ∪ entries in flight), `ReachH.enabled` (with `K > 0`, if the handler has pushed at most (`Sp` − 1)·`K` entries on the CPU since its last drain, a full handler buffer has a spare), `T1h` to `T5h`. Runtime obligation: the handler pushes on a CPU between two drains of it are at most (`Sp` − 1)·`K` (the drain runs at every safe point of the CPU's thread and at every acknowledgement; a bound on pushes per interrupt and on interrupts between safe points gives the pool size). Needed: with an empty pool (`K = 1`, `Sp = 0`), the handler is stuck (`CexSpare.blocked`: no step can start its push while its thread is inside a push, so it must block, and its thread cannot run until it returns), and a handler that drops instead loses an object (`CexSpare.lost_spare`, `lost_spare_freed`, `T2_fails_spare`). | P (runtime) |
| **G7** an assist's drain | Modelled in `Binman/XAssist.lean` (`StepXA`). An assist drains its own CPU's buffers: the CPU's thread runs it, in slot 0, at a safe point, with interrupts off. The model adds, per CPU, the context that executes and whether interrupts are enabled: a push step (read, write, bump) is taken only by the context that executes; a handler starts only with interrupts enabled (its thread may be inside a push) and returns with no push in flight. Proved: `ReachR.sim` (the design part of every reachable state is reachable in the design, and no handler push is in flight on a CPU while its thread executes), `assist_fl_idle` (the thread executes on the CPU and is at a safe point, so G2 holds), `StepR.toX` (the assist's drain is the design's `fl`, every other step a design step or a stutter), `ReachR.afl_vis` (the drain moves exactly the ghost buffer), `StepR.run_off` (with interrupts off no handler starts, so a drain split into several steps sees no handler push), `afl_enabled` (the drain is enabled after the thread masks interrupts), `T2r`. Runtime obligations: the assist is entered only at a safe point (G1: no safe point inside a push); it masks interrupts before its first read of a top index and unmasks after its last write; a handler finishes its push before it returns (G1). x86-64: `cli` / `sti` (or `pushf`; `cli` ... `popf`). AArch64: `msr daifset, #2` / `msr daifclr, #2` (or save and restore `daif`); the mask takes effect for the CPU's own later instructions without a barrier, and the drain's reads of its own CPU's buffers are in program order; G4's release/acquire pairing for other CPUs is unchanged. Not needed as a counterexample: a drain with the thread inside a push is already excluded by G2 (`WitnessX.not_idle`). | P (runtime) |

## Device buffers (`Binman/Dev.lean`)

A separate transition system: the heap part is the cycle model's state, the device part a
pool (pages per record, lent entry, last-activity stamp, cells, tokens). Theorems in
`Binman/DevThm.lean`; they assume `D.f4 = D.f5 = true` and, for DB0 to DB3, `X.stamp = true`.

| Step | Guard conjunct | Kind |
|------|----------------|------|
| base | a step of the cycle model | as above |
| | makes no device address live | PV1 (the ordinary allocator and the copier never hand out device addresses) |
| | no device region in the evacuation set | PV2 (device memory is a non-moving space) |
| | a lend-table entry changes only by its heal | PV3 (only lend and take-back write the table) |
| | no record field written | PV4 (device cells hold integers only; typing) |
| dnew | `ctxOK`, `¬ deep t j`; not a thread object (`∀ u, tid u ≠ b`, as `al`) | P1, P2, P3, P14 |
| | `avail b`, `dev b` | P4, O (the device allocator's own range) |
| | `¬ dlive b` | O (the pool's free list) |
| lend | `ctxOK`, `¬ deep t i`, `slot t i = ptr a …`, `dev a` | P1-P3, O (the value in hand) |
| | `lt k`, entry `k` of the thread's CPU empty | O (the kernel's table) |
| | `lent a = none` | O (the buffer's state word) |
| take | `ctxOK`, `¬ deep t i`, `slot t i = null` | P1-P3, O |
| | `tok t n` names entry `(cpu t, k)`, entry holds a reference | O (the token, the table) |
| dwr | `lent a ≠ none` | PV5 (a device writes only a range lent to it; enforced take-back drains it) |
| dacc | `ctxOK`, `¬ deep t i`, `slot t i = ptr a …` | P1-P3, O |
| dsw | after choose, before the next H1 | O (collector state) |
| | `dlive a`, `¬ mark a`, `lent a = none` | O (pool, mark bitmap, state word) |
| | stamp older than the current cycle | O (the record's stamp) |

* **PV1 to PV5** as in the table.
* **AV1** The lend table is a set of closure entries of the lending thread's CPU (`X.lt`): a
  take-back names an entry of its own CPU (a thread may migrate first). The real table is
  global under a lock; what the model keeps is that it is a root, healed at the CPU's
  acknowledgement and given the root treatment by lend and take-back.
* **AV2** A device buffer is alone in its region, and one record per buffer; ranges of a
  buffer are not modelled (a lend lends the whole buffer).
* **AV3** Enforced take-back only: after `take` no device writes the buffer. The vouched mode
  (mapping kept after take-back) and the map table are not modelled.

## Device buffers without root lend records (`Binman/DevS.lean`)

The second device model follows the runtime: the lend records are not roots and nothing
marks them. A lent buffer is protected by its state word, a free buffer by its mark bit or
its stamp. Theorems in `Binman/DevSDB.lean` assume `D.f4 = D.f5 = true` and the premise H
(`Y.leafSP = false`); `Binman/DevSCex.lean` shows what fails without H.

| Step | Guard conjunct | Kind |
|------|----------------|------|
| base | a step of the cycle model | as above |
| | (premise H) a thread whose mask epoch or parked flag changes has no leaf in flight | PV6 (a leaf is not a safe point: the flip, park, resume, collector scan or spawn waits until the leaf has returned) |
| dnew, dmv, ddrop, dacc, lend1, take1 | `ctxOK`, no leaf in flight | P1, P2 |
| dnew | `¬ dlive a` | O (the pool's free list) |
| lend1 | the slot holds `a`; state word free | O (the value in hand; the leaf's load) |
| lend2 | the leaf's store; with `casS`/`casSS` the state word (and stamp) equal the values loaded | O (compare-and-swap) |
| take1 | the thread's token names `a` | O |
| take2 | the leaf's store | O |
| dwr | state word lent | PV5 |
| dsw | after choose, before the next H1; state free; unmarked; stamp older than the cycle | O (collector state, state word, mark bit, stamp) |

* **PV6** (premise H) No thread is flipped or parked between a leaf's load and its store.
  In the runtime: a stop with the pc inside a leaf routine resumes the thread to the leaf's
  return (or the leaf is a full entry), and the cycle's handshake counts a thread only at a
  real safe point. A compare-and-swap at the end of the lend does not replace this premise.
  Without it the sweep reclaims the buffer while the program still holds a valid reference
  to it, the one it has just passed to the leaf (`leaf_reclaimed`). The state-and-stamp
  compare-and-swap then refuses the store, so no buffer is corrupted, but the lend fails for
  a reference the program holds legitimately, and the buffer is gone.
* **AV4** Device references live only in per-thread device slots, tokens and leaves; they are
  never stored in heap objects, closures or handler contexts, and heap tracing of device
  references is not modelled. A thread's device slots are marked when the thread is flipped
  into a marking epoch, all at once (no frontier for device slots).
* **AV5** A thread parked in `park` (`pkP`) keeps its device slots with its descriptor:
  they stay roots and are marked when the collector scans the parked thread (`scP`) or when
  the thread is woken (`wk`). The runtime keeps them on the saved stack, inside the thread
  object, reached only through `ThreadId` references. The model therefore retains more: the
  buffers of an unreachable parked thread are never reclaimed here (`SDB2_parked`).
* **AV6** Device references are linear: one holder per buffer (a move between slots, never a
  copy), as the type system's rule for lendable buffers says.
* **AV7** The global cycle is the collector's mark-cycle number (it advances at H1).
* **AV8** If the store at the end of a lend is a compare-and-swap, it must compare the state
  word and the stamp together (one word, or a double-width compare-and-swap): a state-only
  compare-and-swap succeeds on a new incarnation (`casS_aba`). Even with the full
  compare-and-swap, the premise H is needed: without it the sweep reclaims the buffer the
  leaf holds (`leaf_reclaimed`).

## Device buffers: finalisation, quarantine, pool (`Binman/DevL.lean`)

The third device model adds what happens to a buffer nobody holds any more. Tokens are
affine (`tdrop` drops one, as a thread that exits or forgets the token does). The sweep
step `drec` finalises an eligible buffer; in the enforced mode it unmaps the buffer, drains
the device and puts the buffer on the pool's free list (or frees it when the list is full),
all in one step. In the vouched mode (`Y.vouched a = true`) a lent buffer that nobody holds
is quarantined for ever, and the counter `nq` only grows. `dshrink` frees a buffer from the
free list in both modes. Theorems in `Binman/DevLThm.lean` assume `D.f4 = D.f5 = true`;
`reclaim_2` and `reclaim_2_enforced` also assume `Y.swc = true`, and
`Binman/DevLCex.lean` shows what fails without it.

| Step | Guard conjunct | Kind |
|------|----------------|------|
| base | a step of the cycle model; no leaf in flight across a flip or park | as above, PV6 |
| base (H1) | with `Y.swc`: at H1 no buffer is eligible for reclaim | PV7 |
| dnew | `ctxOK`, no leaf in flight; the buffer is free (dead) or on the free list | P1, P2, O |
| dmv, ddrop, tdrop, dacc | `ctxOK`, no leaf in flight | P1, P2 |
| lend1, lend2, take1, take2 | as in the second model | O |
| dwr | the buffer is mapped | PV5 |
| drec | `Elig`: after choose, before the next H1; state free or lent; unmarked; stamp older than the cycle | O (collector state, state word, mark bit, stamp) |
| dshrink | the buffer is on the free list | O |

* **PV7** (sweep completeness) The collector starts the next cycle (H1) only when the sweep
  has finalised every eligible buffer. Without it a buffer that nobody holds can survive
  any number of completed cycles (`sweep_skip`). With it, a buffer nobody holds is reused
  (its generation grows), back on the free list, freed, or (vouched mode, lent) quarantined
  after two completed cycles (`reclaim_2`; `reclaim_2_enforced` for the enforced mode).
* **PV8** In the enforced mode, finalising a lent buffer unmaps it and drains the device in
  the same atomic step as the state change. After that no device write reaches the buffer:
  a device write needs `mapped`, and a buffer on the free list or freed is never mapped
  (`shrink_fault`, `mapped_target`).
* **AV9** The pool's free list is an explicit list of at most `Y.K` buffers, without
  duplicates (`footprint`); `dshrink` may free any of them at any time. The footprint is
  stated as a classification of every live buffer (held, lent, quarantined, on the free
  list, or free and unheld), not as a numeric sum.
* **AV10** A device reset (which could release quarantined buffers) is not modelled:
  quarantine is permanent (`quar_perm`).
* **AV11** A thread parked in `park` keeps its device slots and tokens with its descriptor,
  as in AV5; reachability of a parked thread only through its thread object is not
  modelled here either.

## Per-CPU allocation blocks (`Binman/CRAlloc.lean`, `Binman/CRBlk.lean`)

With inline allocation each CPU bumps a cursor through a block (a region) without the kernel.
`StepW` adds white allocation (`alW`) to the model; `StepB` adds the block state (`blk`,
`cur`, `bo`). With every rule on, each `StepB` step is a `StepW` step (`reachB_W`), and T1 to
T6 hold for `StepW` (`T1W` … `T6W`, statements unchanged).

| Step | Guard conjunct | Kind |
|------|----------------|------|
| alW | as `al`; the CPU has not acknowledged the phase (`cseen (cpu t) < ep`) | P1, P3, P4, P14; O (the CPU's epoch word) |
| | (effect) white: no mark bit, no log entry, no push; the reference has the CPU's colour | G7 |
| inl | the CPU's block is open, `cur < cap`; `ctxOK`, the slot not deep | O (the CPU's block word), P1, P3 |
| | (effect) takes exactly `adr r cur`, with no liveness test; white if the CPU has not acknowledged, else black in a marking epoch | G7 |
| rf | no CPU holds the region; no live address in it; not in `ev`; no thread object in it | G8 |
| | opens only if the CPU may allocate (`OpenOK`); otherwise the block is taken closed | G9 |
| ro | the CPU holds a block; `OpenOK` | G9 |
| rt, cl | none | O |
| base | does not put a held region into `ev` | G8 |
| | makes no address of a held region live (copy, spawn, the kernel allocator) | G10 |
| | closes every block that `OpenOK` no longer allows (the acknowledgement closes the CPU's block in the same step) | G9 |

* **G7** (colour of an inline allocation) A CPU allocates in the colour of the epoch it has
  acknowledged. Before it acknowledges H1 it allocates white: unmarked and unlogged. A black
  allocation on an unacknowledged CPU breaks `RInv.nomark` (`CexCR.black_unacked`); `CexF4`
  shows how such an object loses a reachable object.
* **G8** (block exclusivity) A region is held by at most one CPU, never put into the
  evacuation set while held, and refilled only when empty and unheld. Without the "unheld"
  check, two CPUs bump through one region and the second allocation lands on a live object
  (`CexCR.held_free`). The block invariant `HInv` is a state invariant; G8 and G10 are the
  step preconditions that keep it.
* **G9** (refill colour, close at acknowledgement) Between H1 and its completion a block is
  open only on a CPU that has not acknowledged H1 (`OpenOK`). An acknowledged CPU refills
  *closed* in that window and reopens after H1 completes; an unacknowledged CPU may refill
  open (white). If the runtime acknowledges inside refill, the new block is closed in the
  same atomic step. Outside that window a block may be open on any CPU: after H1 completes
  every CPU has acknowledged and allocates black, as `al` does.
* **G10** (tail exclusivity) The collector's copy, spawn's thread object and the kernel's
  allocator never take an address in a held region; only the holding CPU's bump does. The
  bump has no liveness check, so a copy into a block's unallocated tail is overwritten by the
  next bump (`CexCR.copy_into_tail`). Invariant: every slot of a held block at or beyond its
  cursor is free (`HInv.tail`; `inl_avail`).
* **G11** (atomic bump) Not modelled: the bump is one model step. With threads, the runtime
  must make it uninterruptible on its CPU (no preemption or migration between reading and
  writing the cursor).
* **G12** (the float; chosen: a standing term, no forced retire) At any moment at most one
  region per CPU is held (`held_le`). Choose never frees a held region, so its unbumped tail and
  the garbage already in it stay as long as the CPU keeps the block, also when the CPU stops
  allocating. There is no retire mechanism: the runtime never takes a block from an idle CPU
  (the model still admits `rt`, so adding one later changes no proved statement). Obligation
  (O, footprint): the footprint bound carries the explicit term `nc × region` (one held
  region per CPU, its tail plus its old garbage), budgeted on every machine size, e.g.
  4 × 256 KiB = 1 MiB, 64 × 256 KiB = 16 MiB with the provisional region size.
* **AV12** Blocks are fixed sequences of bump slots (`BCfg.adr`, `cap`); object sizes and
  alignment inside a block are not modelled.

## Several tracing workers (`Binman/MW.lean`, `Binman/MWInv.lean`, `Binman/ThmMW.lean`)

Any number `nw` of tracing workers, each with its own field-by-field scan (`fs = true`, fix F5
on). A worker's step is the base scan step (`trM`, `trR`, `trC`, `trE`) on the worker's view:
the base state with that worker's scan state in place of the single scan. T1-T6 hold for every
reachable state (`T1MW`..`T6MW`); every worker's scan facts hold (`scanMW`); no two workers
scan the same object (`claimMW`); the final round may read the counters one at a time
(`raggedMW`). Witness: two scans open at once and interleaved field by field
(`WitnessFS.witnessMW`).

* **W1** (claim) A worker opens a scan only of a queued object no other worker is scanning.
  Runtime: a compare-and-swap on a per-object claim bit (or the mark bitmap read as
  "scanned or claimed"; nothing else reads the bitmap during marking). In this model the claim
  may be an efficiency rule only: without it the second scan of an object duplicates work, but
  the proof uses the claim (a scan's object is queued and unmarked) and no counterexample
  without it has been built.
* **W2** (worker counters) Each worker counts its own heals that push (`wc w`); the collector
  counts its root heals (`cb`); their sum is the ghost total `ccnt`. The round's start reads
  every one of them and the round's end compares every one of them; each may be read at a
  moment of its own (`raggedMW`). In this model the worker counters look redundant: the
  queue-emptiness observation (`rQ5`) is one atomic step over one global queue, an open scan
  keeps its object queued, and the round's end requires every worker idle. They are needed at
  runtime because the queue is a set of per-worker deques whose emptiness is read one deque at
  a time (W3); a counter that moves between those reads is what reveals a push the reads
  missed.
* **W3** (queues) Pushes, pops and steals on per-worker deques are atomic and together refine
  the model's single queue `q`. The emptiness check at the round is either one atomic
  observation or a ragged one backed by W2.
* **W4** (AArch64) A worker's counter write-back is a release store, read with acquire by the
  round (as G4 for the mark buffers); a worker's claim compare-and-swap is acquire, and its
  mark at the scan's end is a release store.
* **A16** (round end) The worker system fixes `D.f5 = true`; the round end without F5 (`rE0`)
  has no worker version.

### Marking ends with several workers (`Binman/ProgressMW*.lean`)

`mark_endsMW`: in every infinite run of the worker system (any `nw`, `fs = true`, F4 and F5)
from a reachable state that is weakly fair on effects (`MFairMW`), with P22 (`AbandonMW`) and
A14 (`DFin`), tracing reaches the end of marking. With one worker this is the termination
theorem for the field-by-field scan that A15 says `mark_ends` lacks. With hand-offs of scans
between workers: `mark_endsMH`, under MH3's finiteness.

* **W5** (fair workers) `MFairMW` replaces `MFair`'s fairness for the atomic `tr` with four
  worker obligations: an object left queued while every worker is idle is claimed; a worker
  with an unscanned field and no read in flight reads one; a read in flight is healed; a scan
  with every field scanned ends. Runtime: a worker never stops between a claim and the end of
  its scan (no worker parks while it holds a claim), and idle workers keep taking work while
  marking runs. Each heal that pushes makes a field good, so the pushes of the scans are
  bounded by the fields that are not good (`tr_pushF`).

## Chunked scans: a scan handed between workers (`Binman/MWHand.lean`)

`StepMH` is the worker system (`StepMW`) with one more step, `wH w w'`: worker `w` hands its scan
state (object, scanned fields, read in flight: the cursor) to an idle worker `w'` and becomes
idle. `InvMW.hand`: the hand-off keeps `InvMW` (the receiver's view is the giver's old view,
the giver's view has no scan, the claim moves with the scan, the counters do not change).
`InvMW.ofReachMH`, so T1, T2, T4, T5, the claim and the scan facts hold (`T1MH` ... `scanMH`);
`ReachMW.toMH`: the worker system is included. The hand-off may come at any point of a scan,
also between a read and its heal; handing off only at chunk boundaries is a subset. "Idle" for
the receiver is formally only `(ws w').sc = none`; its scanned-field set and read in flight are
overwritten by the giver's. The worker system, and so every MH result, fixes `fs = true`
(field-by-field scans), while the backstop's part (b) (`BackstopB.lean`) assumes `fs = false`
(it uses `mark_ends`): the two are not composed, and part (b) with chunked scans needs
`mark_ends` for workers.

| Step | Guard conjunct | Kind |
|------|----------------|------|
| wH (hand a scan to another worker) | the receiver is idle (`ws w'` has no scan) | O (the receiver's own state) |
| | (effect) the object stays claimed: by `w'` from the hand-off on | O (the claim bit is not cleared at a chunk boundary) |

* **MH1** (claim kept across chunks) Runtime obligation: a chunk boundary does not release the
  object's claim; the next chunk's worker takes the claim with the cursor. Releasing it would
  let a second worker open a scan of the same object (`wM` checks only workers' scan states).
* **MH2** (counters, runtime obligation) Pushes made before the hand-off count on the giver's counter, later ones on
  the receiver's. The final round reads every worker counter (W4), so no counter may be dropped
  when a worker hands off and goes idle.
* **MH3** (liveness, finitely many hand-offs per scan) A scan handed back and forth forever
  never ends. `mark_endsMH` (`Binman/ProgressMW4.lean`): in a run with hand-offs (`RunMH`),
  under the fairness of `mark_endsMW` (`MFairMW`, `AbandonMW`, `DFin`) and `HFinMH` (if the
  run stays in tracing from the phase's start, then for each object, from some point on no
  step hands off a scan of it), marking ends. The premise is per marking phase: hand-offs in
  later cycles are not restricted. `mark_endsMW` is its
  corollary for runs without hand-offs (`RunMW.hfin`). Since an object is scanned at most once
  per marking (a scan needs it unmarked, and its end marks it), "per object" is "per scan".
  Hand-offs between idle workers are not restricted. Runtime obligation: each scan is handed
  off finitely often (for example, a hand-off only at a chunk boundary, with at least one field
  scanned per chunk). AL (every assist copy is eventually installed or dropped) stays a runtime
  obligation.

## The backstop: when an abort for a full heap is justified (`Binman/Backstop.lean`)

`abort_justified`: in every reachable state of the base model (F4 and F5) at the end of marking
(`cp = ended`), for every evacuation set `E` the choose step may pick, every address that is
not available for allocation right after that choose lies in a region of `E`, in a young
region, or in a region holding an object that was reachable at some state of this cycle (the
ghost `seen` of `SHB`, reset at H1). The claim is per region and admits floating garbage: one
object reachable earlier in the cycle keeps its whole region, and so does a young region of
dead objects.

* **B1** (evaluation point) The runtime decides "no room" only right after a choose: regions
  are freed at choose, and an evacuation-set region becomes free only at the next choose. A
  thread that finds no room before that point stalls until the next choose (it does not abort).
  The end of the copy phase (`rd`) is not a better point: `rd` frees nothing, and the old
  evacuation set's regions are released only by the next choose (`chSt`).
  Between choose and the next choose availability can still grow: a copy that loses its install
  race (the object was pinned) is discarded (`ins`), freeing its target; there is at most one
  such copy per evacuation-set object (`cpy` needs `cop x = none` and `rs x = untouched`), so
  the frees are bounded by the evacuation-set bound of B2.
* **B1'** (evacuation set) A region of `E` stays unavailable until the next choose whether or
  not it holds a marked object. The runtime picks `E` among kept regions (regions with a marked
  object); picking a region the same choose frees would only waste it. With that rule
  (`abort_justified_kept`) the evacuation-set disjunct folds away: every unavailable address is
  in a young region or a region holding an object reachable during the cycle.
* **B2** (sizing) The source-level abort condition is in words (heap use over the budget). The
  step from "every unavailable region holds a reachable, young or evacuation-set object" to it
  needs a fragmentation bound (live words per kept region) and a bound on the evacuation set's
  size; both are sizing obligations, not proved here. The runtime's abort rule (no region has
  room for the thread after one completed cycle) must use the same evaluation point (B1) and
  the same bound on the evacuation set, so that the check and this theorem name one rule; a
  large evacuation set would otherwise make any abort look justified.
* **B3** (liveness, `Binman/CopyEnds.lean`, `Binman/BackstopB.lean`) `copy_ends`: in a run
  weakly fair, on effects, to the copy of each object still to copy (`ToCopy`: marked,
  untouched, in the evacuation set), to the install of each copy in flight and to `rd`
  (`CFair`), the copy phase reaches `done`, given B4 and B5. In the copy phase `ToCopy` only
  shrinks (`tocopy_shrink`: a new mark bit there is an allocation, in a young region, or a
  collector copy, outside the evacuation set), and a copy in flight is made only for an object
  in `ToCopy` and removed only by its install (`step_cop`). `choose_follows`: with that,
  `mark_ends` (`fs = false`), `hsF_ends`/`hs3F_ends` (`FPrio`, P21) and fairness of H1, choose and
  H3 (`BFair`), from any step `n` an H1 comes at a step `h >= n` and a choose at a step `m > h`,
  with the run in the marking window on `(h, m]` (no other H1 in between).
  `wake_or_abort`: along a run with the ghost of `SHB`, right after that choose every address is
  available for allocation (a stalled allocation can be served), or lies in a region of the new
  evacuation set, in a young region, or in a region holding an object reachable at a step in
  `(h, m]` (after an H1 at or after `n`). The model has no stall state; "woken" is stated as
  "available right after the choose" (B1's evaluation point). The hypotheses are jointly
  satisfiable (`Binman/WitnessB.lean`: `WitnessB.bctx`, an infinite run with one CPU and no
  threads in which the collector completes a cycle every 12 steps; `choose_follows_sat`,
  `wake_or_abort_sat`). That witness has no mutators. `Binman/WitnessB2.lean` gives a run that
  copies (`WitnessB2.bctx`): one thread on one CPU allocates an object each cycle, H1's
  checkpoint pushes it, it is traced, the thread drops it, choose picks `{A}`, and the copy
  phase copies and installs it (`copy_real`), so `Room`, `CopyFin` and `CFair` (`cpy`, `ins`,
  `rd`) are exercised, as are the handshakes with a thread and the round's wave. The thread does
  no loads, so the slow-path and heal fairness conditions stay vacuous in both witnesses.
  `Binman/WitnessB3.lean` adds a load to every marking epoch of that run (`WitnessB3.bctx`): the
  thread stores its reference to `A` into `A`'s field 0, and after H1 loads it back; the old
  colour fails the fast path, the slow path pushes `A`, and the heal writes the healed reference
  back (`heal_real`). There the slow-path and heal conditions of `MFair` and `HFair` are enabled
  once per period and taken; `FPrio` holds because the load starts only after the thread's
  checkpoint.
* **B4** (room for copies) `Room`: at every step of the copy phase some address outside the
  evacuation set is free and is no thread's descriptor. This is the copy reserve of R2
  (`Sizes.lean`, `VarDPSz.lean`), assumed here, not derived. Since it must hold at every copy
  step, including the last, the runtime reading is: the reserve covers every object to copy in
  the phase (the evacuation set's live words, R2's bound), not only the copies in flight.
* **B5** (finite work) `CopyFin`: every copy phase starts with finitely many objects to copy and
  copies in flight. The base model's heap is unbounded, so this is a hypothesis; any runtime
  heap satisfies it.
* **B6** (fairness of the copy phase) `CFair.ins`: a copy in flight is installed eventually.
  Runtime: a copier does not stop between its copy and its install (it does not park holding an
  uninstalled copy). `BFair.h1`/`h3`/`ch`: the collector takes H1, choose and H3 when enabled.

## Handler-reachable regions out of the evacuation set (`Binman/R1.lean`, `Binman/CexR1.lean`)

`StepR` is the base system with one extra guard on choose: no region of the evacuation set
holds an object reachable from the CPUs' closures (`HRch`, the handlers' roots). It only removes
behaviours (`ReachR.base`), so T1-T6 hold on it.

The guard does not keep handlers from pinning (`CexR1.handler_pins`). After choose, a thread
holding a reference to an evacuation-set object y stores it into a handler-reachable object A
and drops its own copy. The thread is flipped to the marking epoch, the reference is good, and
the store needs no barrier. H3 then flips the thread, and nothing pins or copies y: no root holds
it. A handler reads A from its closure and loads the field. The reference has the marking colour,
so in the relocation epoch the slow path finds y untouched in the evacuation set and pins it.
Every thread has acknowledged every epoch at the store, so choosing only after all threads have
acknowledged does not help.

The window does not close at H3 either (`CexR1.W.handler_pins_late`). Before choose, B.f0
holds a reference to y. After H3 has flipped the only thread, whose slots name A and B but not
y, the thread stores B (a good reference, outside the evacuation set) into A.f0. The handler
loads A.f0 and then B.f0, whose stale marking-colour reference reaches y untouched, and pins it.
Field references are healed only when loaded, so stale references to evacuation-set objects stay
in fields of objects that no handler can yet reach.

* **R1a** (window) A handler pin of y needs y to become handler-reachable while untouched after
  choose. That happens through a store, made at any time from choose until y is copied or pinned,
  that links a handler-reachable object to a path ending in a field that still holds a
  marking-colour reference to y. The stored reference may itself be good and point outside the
  evacuation set. Stores before choose are covered by the guard. Neither choosing after all
  threads have acknowledged nor waiting for the storing thread's H3 flip closes the window.
* **R1b** (structural bound: pins <= |G|; the numeric figure is owed) The handler pins in one
  cycle are at most the number of distinct evacuation-set objects that become
  handler-reachable while untouched after choose (the set G), as in R1a. This is not a numeric
  bound: a figure for |G| (for example from the thread stores into handler-reachable objects
  between choose and H3) and a measured slow path are still owed.
  The runtime counts handler pins per cycle and treats a pin as a failed evacuation of one
  object, not as an error. Proved for handlers with their own slots (`Binman/R1H.lean`: a
  handler context uses only handler slots, the thread only the others, and the rule at choose
  is restated with the handlers' roots: closures, handler slots, handlers' loads in flight).
  `ReachG.inv` (`Binman/ThmR1.lean`): since the last choose, every object pinned by a handler's
  slow path is an evacuation-set object that was handler-reachable and untouched in some state
  after that choose; `handler_pins_le` is the count, `handler_pins_none` the zero case, and
  `hrchS_new` lists the only ways an object becomes handler-reachable (a handler slot, a
  closure, a handler's load in flight, a field, or forwarding changes). The bound is not zero
  in general: both traces of R1a replay with separate handler slots
  (`CexR1.handler_pins_sep`, `CexR1.W.handler_pins_late_sep`). The runtime obligation is that
  handlers use their own root slots, as modelled.
* **R2** (copy reserve) Copies take their words from a reserve set aside at choose
  (`Binman/VarDPSz.lean`: sized (d+), object sizes by identity, at most `omax` words each). A
  copy starts only if its object fits in what is left; an installed copy keeps its words until
  the next choose. If the live words of the evacuation set at choose plus
  `(nt + nw) x omax` fit in the reserve, every copier with no copy in flight (threads below the
  configured bound `nt`, not the CPU count, since a preempted thread may hold a copy; workers
  below `nw`) finds room for any live, untouched object of the evacuation set
  (`copy_enabled_rsv_nt`; `copy_enabled_rsv` needs only `(nt + nw - 1) x omax`), so PD4 can be
  met (`thread_copy_rsv`, `copy_enabled_sz`). One object short, a thread cannot copy and its
  slow path would pin (`CexR2.reserve_short`). Every run is a run of (d+) (`ReachZ.toP`).
* **R3** (float) The words held by copies in flight, including losing copies not yet given
  back, are at most `(nt + nw) x omax` (`float_le`), and the reserve is never overdrawn
  (`rsv_ok`). A losing copy gives its words back at its install (`ins_gives_back`); the
  runtime obligation is PD2: the install resolves before the thread moves on.

## Mutator compare-and-swap and reference compare (`Binman/CS.lean`, `Binman/CSA.lean`, `Binman/CSMW.lean`)

The base steps have no mutator compare-and-swap and no reference compare. They come as an
extension (`StepC`; the base steps are untouched): a word compare-and-swap that succeeds
(`csOk`, a store of slot `j` with the guard that the field holds exactly the word, address and
colour, of the expected slot `k`) or fails without writing (`csNo`), and a reference compare
(`eqr`, `Ref.sameMod`: equal addresses, colours ignored, null only to null). The lowering of a
compare-and-swap: the word compare; on a mismatch a load of the field through the barrier (the
base `ld`/`sl`/`hl`, so the heal interleaves with every other step), a reference compare with
the expected value; if equal, the loaded value becomes the expected one and the word compare is
retried, else the compare-and-swap fails. Every run is a run of the base model
(`ReachC.reach`), so every invariant and theorem carries over; the several-worker model and
per-CPU blocks are untouched (no base constructor is added).

* **EQ-sound** (`eq_sound`): two references in slots (not deep) of a running thread compare
  equal modulo colour iff they denote the same object, in every state satisfying the invariant,
  whether the thread's mask is the global epoch or the one before (ragged windows): such
  references name unmoved objects (`slot_ident`).
* **CS-sound** (`cs_sound`, `cs_fail_sound`, `cs_sound_reach`): the word compare succeeds only
  if the field denotes the expected object; the loaded value compares unequal only if it denotes
  another object, and the slow path keeps the identity of the value read (`slSt_heal`). So the
  lowering has the value semantics of a compare-and-swap of identities.
* **Heal decision.** With the base load the slow path is taken iff the value fails the thread's
  mask (choice (b)). Choice (a) also heals a value that passes the thread's mask but fails the
  global one (`ldX` in `StepA`, enabled beside the base fast path, so runs of (a) and of (b) are
  runs of `StepA`). It keeps the four invariant groups of the base model (`EpInv`, `RInv`,
  `ScanInv`, `TInv`: `ReachA.inv`), and EQ-sound and CS-sound hold for it (`eq_sound_a`,
  `cs_sound_a`). Both choices are sound. The variant models (several workers, device buffers,
  copies by contexts) are not re-proved with `ldX`; for (b) nothing needs re-proving.
* Several tracing workers (`Binman/CSMW.lean`): a successful word compare-and-swap is a plain
  base step of `StepMW` (`StepMWC.ok_mw`), the other two change nothing, so every run of
  `StepMWC` is a run of `StepMW` (`ReachMWC.toMW`).
* Witnesses (`Binman/WitnessCS.lean`, on witness A's run): `witnessCS`, a stale field to a moved
  object and a healed expected reference differ in address; `witnessCol`, a field and an
  expected reference with the same address and object differ only in colour (the previous
  epoch's against the current mark colour). In both the word compare fails, one load heals the
  field, the reference compare is equal, and the retried compare-and-swap succeeds.
* Runtime obligations: the word compare is on the whole word (address and colour); the
  reference compare clears the colour bits of both operands; the retry reuses the healed value
  as the expected one. x86-64: `lock cmpxchg` on the field, the masked compare as `xor` then
  `test` against the address mask (in a register). AArch64: `casal` (or an
  `ldaxr`/`stlxr` loop) on the field (Cortex-A520 r0p0-r0p4 erratum 3685825: a
  successful CAS/CASP may not write; its workaround is IMP_CPUACTLR_EL1[9] = 1, so `casal` on
  such cores needs that bit set, and the erratum names only CAS/CASP), the masked compare as `eor` then `tst` with the address
  mask as a logical immediate. The model is ISA-neutral.

## Torn reads of a trace word (`Binman/TornRead.lean`)

A reader that holds nothing on a region reads a cell torn: it observes the region's protocol
word, loads the cell's words, fences, re-reads the word, and `validate` succeeds only if the
word did not change. The words are opaque until then. `StepTB` models a torn load of a trace
word as the base load `ld` taken at the moment of the load (`tl`), opening a window for the
context; `validate` succeeding closes it (`tok`); failing drops the slot (base `nul`) or, after
a slow-path verdict, abandons the slow path before its push (`tab`, the one new transition).
`InvTB.ofReach`: every reachable state satisfies the base invariant, so T1-T5 hold (`T1TB` ...
`T5TB`); `Reach.toTB`: the base model is included.

| Step | Guard conjunct | Kind |
|------|----------------|------|
| base (every base step) | `NoSP`: no thread on a CPU with an open window is checkpointed, parked, resumed or moved; no thread with an open window passes the final round's safe point | R (rule R-TB) |
| tl (torn load) | no window open for the context; the base `ld` guards | O |
| tab (abandon) | the context's load in flight is the window's | O |

* **R-TB** (runtime and compiler obligation) No safe point between a torn load and its
  `validate`: no checkpoint of the reading thread, no switch on its CPU, no resume onto that
  CPU, no safe point of the final round's wave for it, and no handler context of the reading
  thread runs inside the window (interrupts are deferred in it, or the handler is not the reading
  thread's). `CexTB.use_after_free`: without it
  (a torn value held in a register across its thread's checkpoints, no store to the cell, so
  `validate` succeeds), the evacuated object is copied, the cell is healed, choose frees the old
  copy, and the slow path on the torn value reads the freed header. That counterexample rests on
  a design fact the model fixes: a heal of the cell does not change the region's protocol word,
  so `validate` succeeds after a heal. If `validate` also failed after any heal of the cell, the
  counterexample would not exist; R-TB is needed under the first design. With R-TB the only
  reader of a running thread's roots (its own checkpoint) cannot run in the window; that this
  suffices for torn words held in registers that are not roots is proved (TB-R).
  Compiler site: the lowering of a torn read (observation, word loads, `fence ld`, re-read,
  `validate`) emits no call, allocation, back edge or safe point inside the window, and its
  stack maps do not name the torn registers. After a failed `validate` the destination is dead:
  it is in no stack map until it is rewritten (`failR` models it as null). scc refuses region modes and `validate` today,
  so no torn read is compiled yet.
* **TB-R** (what is proved) The theorems above are proved for the slot model: the torn value is
  put into a slot (a root) or a load in flight at the moment of the load. `NoSP` is a guard of
  `StepTB` but the invariant proof does not use it. The runtime keeps the value in a register
  that is not a root; that system is `StepRG` (`Binman/TornReg.lean`, below), and its safety
  under R-TB is proved there: the image of every reachable register state is reachable in the
  base model with the abandon step (`ReachRG.img`), so T1-T5 hold (`T1RG` ... `T5RG`) and every
  pointer held in an open register names a live object (`TRG`). `validate`'s outcome is left
  open, so this holds whether or not a heal of the cell changes the protocol word. That
  handshakes and marking still end under TB-L is proved over `StepRG` as well
  (`Binman/TornLive.lean`: `mark_endsRG`, `hs_endsRG`, `hs3_endsRG`), from fairness of the register
  system (`MFairRG`, `HFairRG`), TB-L and P21 (`PrioRG`); of record under TB-L as `TBLh`
  (`Binman/TornLiveH.lean`: `mark_endsRGh`, `hs_endsRGh`, `hs3_endsRGh`), with the `TBL` forms kept
  as the stronger-hypothesis versions.
* **TB-L** (liveness, runtime obligation) Every open window closes in bounded time: the window
  is straight-line code (the word loads of the cell, `fence ld`, the re-read of the protocol word,
  the compare) with no safe point, no call and no back edge, and a failed `validate` abandons or
  drops the value before the read is retried. Two more runtime facts, with their compiler site:
  - between two windows of a thread the thread passes a safe point (the retry loop's back edge
    holds one), and no CPU is busy with windows for ever: infinitely often no window is open on
    the CPU of each thread (`TBL.thr`); the steps a window blocks (the thread's slow path and heal,
    its safe point of the final round's wave, a checkpoint on its CPU) are strongly fair
    (`MFairRG`, `HFairRG`), since a thread that keeps opening windows disables them infinitely
    often; `CexTB3.weak_fails`: with only weak fairness of the wave's safe point, a thread that
    loops torn reads never acknowledges and marking never ends, though every other hypothesis
    holds;
  - while H1 or H3 lasts, a read retried after a failed `validate` validates after finitely many
    attempts that took the slow-path verdict (no unbounded interference; `TBLh.ab`): an abandoned
    slow path does not heal the field it read. Marking needs no such bound (`mark_endsJ`, below);
    `TBL.ab`, the same bound in every phase, is the stronger form the `TBL` theorems assume.
* **TB-V** (verdict) The barrier's verdict on the value read depends only on the value and the
  context's mask; R-TB keeps the mask fixed in the window, so applying it at the load or at
  `validate` is the same.
* **TB-A** (abandon) On a failed `validate` the value read is discarded unused: no push, no
  heal, no slot. A slow path started on it is abandoned before its push.

## Torn reads held in a register (`Binman/TornReg.lean`)

`StepRG` is the runtime of torn reads: the base state and, per thread, at most one open torn
read held in a register that no other step sees. `rl` records the cell's value and the barrier's
verdict for the thread's mask; `rv` (`validate` succeeds) applies the barrier with the mask of
that moment (`dlvR`); `rx` (`validate` fails) discards the value, and after a fast-path verdict
the destination is dead (`failR`). `validate` has no access: it re-reads the region's protocol
word, which lives in the region, and the small-object heap's regions are reused in place with
page tables that never change (design fact).

| Step | Guard conjunct | Kind |
|------|----------------|------|
| base (every base step) | `StepRTB (Free rg) (OffWin rg)`: no step of either context of a thread with an open window (`Free`); no `ck u` with `cpu u` the CPU of an open window, no `res u c` or `mg u c` with `c` that CPU (`OffWin`) | R (rule R-TB) |
| rl (torn load) | no window open for the thread; the base `ld` guards | O |
| rv, rx (`validate`) | the thread's window is open | O |

`StepRTB` adds only `Free` and `OffWin` to `Step` (`StepRTB.toStep`, `Step.toW_triv`). The other
exclusions the proof needs are derived from `RegOK` (the window's context runs; its destination
is not beyond the frontier): `cAck` of the window's CPU, `scP`/`wk` of the thread and a spawn
into it need it parked, and `frC` of the destination needs it deep. The guard allows parking and
migration away from the window's CPU, which `NoSP` excludes, and excludes the reading thread's
handler context, which `NoSP` allows (R-TB above).

The liveness of `StepRG` (`Binman/TornLive.lean`) is reduced to the base theorems: on images a
step of the register system is a base step, a stutter (`rv`) or an abandon (`rx` after a slow
verdict); every state reachable with the abandon step is reachable in the base model
(`ReachAB.toReach`, `Binman/TornAb.lean`); under `TBL.ab` the abandons stop while a phase lasts,
at most `nt` stutters come in a row, and deleting them leaves a base run (`compress`) on which
the base fairness is derived from `MFairRG`/`HFairRG` and `TBL.thr` (`MFairRG.img`,
`HFairRG.img`, `MFair.compress`, `HFair.compress`). These hypotheses are not vacuous: `WitTB3.sat` is a run with a torn
read in it that meets every hypothesis of `mark_endsRG` (and `HFairRG`, `PrioRG`), and in which
marking ends. The CPU clause `TBL.thr` is needed, not only a safe point on each thread's own back
edge: in `CexTBL.starved` two threads on one CPU open their windows in turn so that each is out
of a window infinitely often but some window is always open on the CPU; every other hypothesis
of `hs_endsRG` holds and H1 never completes (`CexTBL.thr_needed`).


Scope of the bounded-retry clause. Marking does not need it: `mark_endsJ` (`Binman/AbTraceJ.lean`)
is `mark_endsRG` without `TBL.ab`, from `MFairRG`, `TBL.thr`, `Abandon` and `DFin` alone, so
`TBL.ab` holds vacuously of the trace phase (`ab_trace`). In tracing a slow-path verdict is on a
field that is not good (`slow_bf`; the thread has the current mask by `EpInv.hs`); that set only
shrinks and settles, after which its fields keep their values (`bf_anti`, `bf_settle`,
`bf_fixed_RG`, `Binman/AbTrace.lean`); once the windows open then have closed (`wclose`), on the
image of the fast-path windows (`SRG.fj`, reachable with the abandon step: `ReachRG.fj`) a
successful `validate` after a slow-path verdict is the base load (its source slot still names the
object: `ReachRG.src`) and the rest are stutters (`StepRG.clsJ`); a stretch of stutters that never
ends would keep the base state for ever, which fairness and `TBL.thr` exclude (`stall`). The
handshakes still use the clause (`hs_endsRG`, `hs3_endsRG`: there a thread may read with an old
mask, and that argument is not carried over), so it is restricted to them: `TBLh`
(`Binman/TornLiveH.lean`) is TB-L with the second clause required only while H1 or H3 lasts for
ever; it is weaker than `TBL` (`TBL.toH`), not vacuous (`WitTB3.satH`), and marking and both
handshakes end under it (`mark_endsRGh`, `hs_endsRGh`, `hs3_endsRGh`); the CPU clause stays needed
(`CexTBL.thr_neededH`). As stated, `TBL.ab` over-constrains the trace phase; for the copy and done
phases no liveness theorem over `StepRG` uses it (none is stated there).
