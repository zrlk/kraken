/-
**hello.w on x86-64: `ClonePreH` from the pre-spawn segment's end** (the twin of
`Spike/Lib/A64HelloClonePreHOf.lean`): `clonePreH_of`, the core of wake's `X64WakeHClC.hCl_of` without the
instance plumbing (`R1O`, `SpawnPrem`, `NodesA`, which come with hello's `W`).

- `ClonePostH L endPc t s c`: the state the pre-spawn segment leaves at the clone's `syscall` (wake's
  `X64WakeWcSeg.ClonePost` at hello's frame). It is `X64HelloWcSp6.wcNSH` in `wc_main`'s region `R`, whose
  base (`%rbp`) is 128 above `%rsp`, and `%rsp` is 224 below stack 0's top. The thread pointer `t` is
  `pinA + 8`, in `fsBase`.
- `CloneInvH L endPc lbl s c fs`: wake's `X64WakeWcInv.CloneInv` at hello:
  - the source stack empty, `ClonePostH`;
  - the source at `SpawnSrcH l ws` (`X64HelloMainPreSrc`);
  - `c`'s label `l` placed at `%r15`, main's id label at `%r9`;
  - the slice's words at `%r12, %rbx, %r13, %r14` (`SlRep`).
- `clone_argsH`: a `clone` call's stack and thread pointer are `%rsi`, `%r8`.
- `clonePreH_of`: `ClonePreH` with `X` main's state.

**Open hypothesis (burn-down).** `hbuf`, the buffer fact at the clone (`X64HelloInst.BufAtSpawn s lb` for the
slice's label `lb`), is discharged at the instance by the source-run invariant, as on AArch64. The other
premises are the pre-spawn relation's (one thread, the certificate's empty promises, the held list and
ownership, main's source id from its run), as in `hCl_of`.

## Differences from the AArch64 version

- No label prefix (`pfxM` has no counterpart): x86-64's labels are not numbered per program.
- `wc_main`'s frame is addressed from `%rbp`, 128 above `%rsp` (AArch64: the region's base 144 above `sp`);
  the thread pointer is `fsBase` (AArch64: `TPIDR_EL0`).
- The clone's arguments are `%rsi`/`%r8` and the worker's words `%r12, %rbx, %r13, %r14, %r15, %r9`
  (AArch64: `x1`/`x3`, `x9 .. x14`).
- `BufAtSpawn` is `X64HelloInst`'s (AArch64 defines it here).
-/
import Spike.Lib.X64HelloClonePreH
import Spike.Lib.Rt.X64Layout
import Spike.Lib.SegS

variable {lbs : Nat}

namespace Spike.Lib.X64HelloPreA

open Kraken Kraken.Promising Kraken.Promising.X64 Scc.Sem Scc.Sem.X64 Scc.Sem.Kernel
open Spike.Lib Spike.Lib.X64 Spike.Lib.X64.Flow
open Spike.Lib.X64Consumer (Owned)
open Spike.Lib.X64WakeA64 (Cfg)
open Spike.Lib.X64.Rt (RuntimeLayout)
open Spike.Lib.X64HelloMainPreSrc (SpawnSrcH SlRep)
open Spike.Lib.X64WakeSrcDefs (mainTidLbl)
open Spike.Lib.X64HelloInst (BufAtSpawn)
open Spike.Lib.X64.HelloPh.WcSp6 (wcNSH)

/-- **The state at main's `clone`** that the pre-spawn segment leaves: `wcNSH` in `wc_main`'s region `R` (its
base, `%rbp`, 128 above `%rsp`), with the child's stack top `k`, the TCB `tc`, the slice's registers `sl`,
main's word `me`, the cell `cA` and the caller's pair `fr`; `%rsp` 224 below stack 0's top; the thread
pointer `t = pinA + 8` in `fsBase`. -/
def ClonePostH (L : RuntimeLayout) (endPc : Int64) (t : UInt64) (s : State) (c : Ctl) : Prop :=
  ∃ (R : Region) (F₂ : MachineData → Prop) (tc k : BitVec 64) (sl : BitVec 64 × BitVec 64 × BitVec 64 × BitVec 64)
    (me cA : BitVec 64) (fr : BitVec 64 × BitVec 64),
    R.base.toNat % 16 = 0 ∧
    At L.exe endPc R F₂ (wcNSH (_root_.Executable.labels L.exe).label c tc k sl me cA fr) s c ∧
    (R.base.toNat : Int) = (s.st.1.regs.get64 .rsp).toNat + 128 ∧
    (s.st.1.regs.get64 .rsp).toNat + 224 = L.stacksA.toNat + 16384 ∧
    s.st.1.regs.fsBase = t ∧ t.toBitVec = L.pinA + 0#64 + 8#64

variable (lbs) in
/-- **The pair at main's `clone`** at the placement `lbl` (wake's `CloneInv`): the source stack empty,
`ClonePostH`, the source at `SpawnSrcH l ws`, `c`'s label placed at `%r15`, main's id label at `%r9`, the
slice's words at `%r12, %rbx, %r13, %r14`. -/
def CloneInvH (L : RuntimeLayout) (endPc : Int64) (lbl : WeakMem.AllocLabel → Option Nat) : FragS isa :=
  fun s c fs =>
    fs = [] ∧ ∃ (t : UInt64) (l : WeakMem.AllocLabel) (ws : List TermRun.Word), ClonePostH L endPc t s c ∧
      SpawnSrcH lbs l ws c ∧ lbl l = some (s.st.1.regs.get64 .r15).toNat ∧
      lbl (mainTidLbl lbs) = some (s.st.1.regs.get64 .r9).toNat ∧
      SlRep lbl ws (s.st.1.regs.get64 .r12).toNat (s.st.1.regs.get64 .rbx).toNat
        (s.st.1.regs.get64 .r13).toNat (s.st.1.regs.get64 .r14).toNat

/-- **A `clone` call's arguments**: the stack in `%rsi`, the thread pointer in `%r8` (wake's
`X64WakeHClC.clone_args`). -/
theorem clone_argsH {s : State} {st tl : Nat}
    (h : Kernel.decode abi.nrs (abi.nr s) (abi.arg s) = some (.clone st tl)) :
    st = (s.st.1.regs.get64 .rsi).toNat ∧ tl = (s.st.1.regs.get64 .r8).toNat := by
  unfold Kernel.decode at h
  repeat' split at h
  all_goals first
    | (cases h; exact ⟨rfl, rfl⟩)
    | (cases h; simp [abi, Kernel.Nrs.x64]; rfl)
    | cases h

/-- **`ClonePreH` from the segment's end** (`hCl_of`'s core), with `X` main's state:
- main's thread `th` at a `clone` call (`hsys`, `hcall`), its promises empty (`hprom`);
- `CloneInvH` at its source thread's control (`hci`);
- the held list `[(0, r1), (0, r0)]`, disjoint, both owned;
- `r0` stack 0 (`hr0`), the child's stack top `%rsi` the top of `r1` (`hk`);
- main's source id label (`htid`);
- `hbuf`, the buffer fact (the open hypothesis; see the module docstring). -/
theorem clonePreH_of {L : RuntimeLayout} {endPc : Int64} {lbl : WeakMem.AllocLabel → Option Nat}
    {r0 r1 : Range} {d : Cfg} {s : TermRun.Cfg} {th : Thread isa} {th0 : TermRun.TTh}
    {hd : Option (Nat × TermRun.Word)} (hth : d.1.threads = #[th]) (hs : s.ths = #[th0])
    (hsys : abi.atSys th.st = true) {st tl : Nat} (hcall : callOf abi th = some (.clone st tl))
    (hprom : th.prom = [])
    (hci : CloneInvH lbs L endPc lbl th.st ⟨th0.term, th0.env, hd⟩ th0.stack)
    (hheld : d.2.held = [(0, r1), (0, r0)]) (hdisj : r1.Disjoint r0) (hO0 : Owned L.Λ r0 th.st)
    (hO1 : Owned L.Λ r1 th.st) (hr0 : r0.lo = L.stacksA.toNat ∧ r0.size = 16384)
    (hk : (th.st.st.1.regs.get64 .rsi).toNat = r1.lo + r1.size)
    (htid : th0.tidLbl = some (mainTidLbl lbs))
    (hbuf : ∀ l ws lb, SpawnSrcH lbs l ws ⟨th0.term, th0.env, hd⟩ →
      ws.head? = some (TermRun.cst (.loc ⟨lb, 0⟩ 0)) → BufAtSpawn s lb) :
    ClonePreH lbs L.Λ r0 r1 (· = th.st) lbl d s := by
  obtain ⟨-, t, l, ws, hcp, hS, h13, h14, hR⟩ := hci
  obtain ⟨R, F₂, tc, k, sl, me, cA, fr, -, hat, -, hsp, -, -⟩ := hcp
  obtain ⟨hexe, -, -, hpcS, -⟩ := hat
  obtain ⟨hst1, htl3⟩ := clone_argsH hcall
  have hcall' : callOf abi th = some (.clone (r1.lo + r1.size) (th.st.st.1.regs.get64 .r8).toNat) := by
    rw [← hk, ← hst1, ← htl3]; exact hcall
  refine ⟨th, th0, hd, (th.st.st.1.regs.get64 .r8).toNat, (th.st.st.1.regs.get64 .r15).toNat,
    (th.st.st.1.regs.get64 .r9).toNat, (th.st.st.1.regs.get64 .r12).toNat,
    (th.st.st.1.regs.get64 .rbx).toNat, (th.st.st.1.regs.get64 .r13).toNat,
    (th.st.st.1.regs.get64 .r14).toNat, l, ws, hth, hs, ?_, hsys, hprom, hcall', hk, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, hheld, hdisj, hO0, hO1, rfl, by omega, by omega, by omega, hr0.2, hS, htid, hR,
    Scc.Sem.RefRep.intro (by decide) (by simp [Scc.Sem.wordAddr, h13]) rfl, Scc.Sem.RefRep.intro (by decide) (by simp [Scc.Sem.wordAddr, h14]) rfl,
    fun lb hh => hbuf l ws lb hS hh⟩
  rw [hpcS, hexe]; rfl

/-- info: 'Spike.Lib.X64HelloPreA.clonePreH_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clonePreH_of

/-- info: 'Spike.Lib.X64HelloPreA.clone_argsH' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms clone_argsH

end Spike.Lib.X64HelloPreA
