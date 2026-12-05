# The ratchet: completeness, and disagreement with hardware

`KrakenSDM` proves two things about each covered Kraken instruction `i` (definitions in
`Statement.lean`):

- `SoundWrtSDM i`: whatever Kraken proves about `i` holds of every behaviour Intel's spec allows.
- `CompleteWrtSDM i`: Kraken has no behaviour the spec lacks, and does not get stuck where the
  spec runs. Together with soundness, Kraken's semantics of `i` and the spec's are the same up to
  the state relation `Rel`.

Soundness is required of every covered instruction. Completeness is required of every covered
instruction except those listed in `imprecise` (in `Statement.lean`). The per-instruction headline
is

```lean
def MatchesSDM (i : Instr) : Prop := SoundWrtSDM i ∧ (¬ Imprecise i → CompleteWrtSDM i)
```

The list exists so that work on soundness never waits on a Kraken change (plan, D12). It is meant
to shrink over time to empty, one instruction at a time. This file says how, and what happens when
real processors disagree with the spec model.

## How the ratchet works

**In Lean.** `imprecise : Instr → Bool` is the list, and `Imprecise i` is `imprecise i = true`.
Removing an entry makes `MatchesSDM` strictly stronger for that instruction, and the build fails
until its completeness proof exists. When the list is empty, `imprecise` is deleted and the
headline becomes `SoundWrtSDM i ∧ CompleteWrtSDM i`.

**In the differential test** (`lake exe kraken_sdm_diff`). Two verdicts are completeness failures:
*imprecise* (Kraken leaves undetermined a state component the spec determines) and *Kraken-only
fault* (Kraken faults or is unimplemented where the spec completes). For an instruction not listed
in `imprecise`, either one is a failure (`INCOMPLETE`), and the run exits nonzero. For a listed
instruction it is expected. A listed instruction that shows no imprecision in a run is reported
("listed in `imprecise` but precise in this run"), so that stale entries are noticed and removed.

**Per instruction.** Entries are independent. Each is closed as below, then removed, after which
the build and the differential test enforce it. No entry blocks any other, and none blocks
soundness work.

**Default.** Completeness costs a few lines per form once the shared lemmas exist, so it is proved
alongside soundness for each new instruction. An instruction is added to the list only when the
proof or the differential test shows a real divergence. The list therefore records findings; it
does not start full.

## How an entry is closed

It depends on why Kraken is weaker than the spec.

| Why Kraken is weaker | How it closes |
|---|---|
| An `unimplemented` path | Implement it in Kraken. |
| Kraken leaves undefined something the spec defines | Tighten Kraken. This cannot invalidate existing Kraken proofs semantically, since they already hold for a superset of outcomes, though proof scripts may need touching up. |
| Real processors differ from the SDM, and Kraken hedges to cover them | Not a Kraken bug, and not a reason for an entry. Amend the spec model instead (next section). |

Each entry in `imprecise` carries a comment saying which of the first two rows applies, what Kraken
leaves undefined or unimplemented, and the Kraken change that would close it. A change of that kind
goes through Kraken's normal review; `KrakenSDM` keeps the entry until it lands.

## Hardware divergence: errata overrides

Sometimes Kraken is deliberately less precise than the SDM because real processors do not all do
what the SDM says. The example known so far is `rep` string instructions at a 32-bit address size
with a zero count: Intel and AMD processors clear the upper halves of different registers. Kraken
models both outcomes. Tightening Kraken would make it wrong on real hardware.

**Scope (decided):** "hardware" means every x86-64 processor Kraken means to be sound on, Intel's
and other vendors' (AMD at least). Kraken's semantics must allow the union of the behaviours seen
on those processors, so an override may have to cover behaviour that no Intel processor shows.

**Decision (taken):** such cases are handled by weakening the spec model at that point, not by
listing the instruction in `imprecise`. An errata override replaces the spec's value by
`UNSPECIFIED` (or by the set of values hardware is seen to produce), so that completeness holds
against the amended model.

Each errata override:

- is the smallest change that covers the observed behaviour: one value, in one function or form;
- needs hardware evidence: a three-way fuzzing result (Kraken, model, hardware) or a documented
  erratum, naming the vendor and processor on which each behaviour was seen;
- is recorded in `TRUST.md` (section "Errata overrides"), next to the other hand-written parts of
  the model, with that evidence;
- is reviewed like any other trusted item (plan, section 5.6, "Rule against tuning").

The cost is a change in what the headline claims: Kraken matches *the SDM as amended by the
documented errata overrides*, not the SDM verbatim. The number of overrides is reported alongside
the other trust metrics. The benefit is that the disagreement is recorded where it actually is,
between the SDM and silicon, rather than as a Kraken shortcoming. It also lets the list reach
empty.

Without hardware evidence, an apparent divergence is treated as a Kraken imprecision (an entry in
`imprecise`) until the evidence exists.

## When hardware and the model disagree

The theorems relate Kraken to a model of Intel's spec. They say nothing about silicon. Hardware
enters through three-way fuzzing: `tool/hw-diff.py` runs instructions from the differential test's
generator natively or under Intel SDE and compares each determined component with what Kraken and
the model predict. Results so far (2026-12-04): 1,314 tests on an AMD processor and 347 under Intel
SDE 10.13.1, no disagreement. It does not compare values both Kraken and the model leave
unspecified, and it covers only what the generator produces, which excludes the gaps (non-canonical
branch targets, `RFLAGS.AC` set); those have probes in `tool/hw-probes/` (`GAPS.md`, GAP-1 and
GAP-7). No Intel processor has been tested natively. This section says what is done with a
disagreement.

A hardware result that the model allows, including any value where the model says `UNSPECIFIED`,
is agreement. A result the model does not allow has one of four causes. Assume the first until it
is ruled out, and work down:

| Cause | How to tell | What changes |
|---|---|---|
| 1. The test is wrong: the hardware state does not satisfy `Inv` or `Rel` (for example alignment checking is on), or the "hardware" is an emulator with its own bugs. | Re-run on a second machine or on silicon; check the harness's state setup. | The harness. |
| 2. The model mistranslates the spec: a translator bug, a wrong hand-written part of `Env.lean` or `Isa.lean`, or a wrong encoding. | Read the form's generated code against the spec's text; check `TRUST.md` items the form touches. | The translator or the environment. Proofs are re-run and may now fail, which is then a finding about Kraken. |
| 3. The model is faithful and Intel's processors differ from Intel's spec. | The generated code matches the spec's text, and the behaviour reproduces on Intel silicon (or is a published erratum). | An errata override (above). |
| 4. The model is faithful and a non-Intel processor differs. | As 3, on that vendor's silicon only (or a vendor's published documentation, such as AMD's manuals). | An errata override, as for 3, naming the vendor. Kraken is meant to be sound on these processors too (see "Scope" above). |

After an errata override the proofs are re-run against the amended model. There are two outcomes:

- **Kraken already allowed the behaviour** (it was hedging). The soundness proof still goes
  through, and completeness, which failed before, can now be proved. Nothing changes in Kraken.
- **Kraken did not allow the behaviour.** The soundness proof fails. Kraken is then unsound on
  real hardware, which is a Kraken bug however faithfully it followed the SDM. Until Kraken is
  fixed, the instruction is handled like any other gap: a hypothesis in `Requires` that excludes
  the situation, with an entry in `GAPS.md`.

The opposite case needs no action: where the SDM leaves a value undefined and hardware is seen to
be deterministic, Kraken keeps the value undefined. It promises no more than the SDM does.

## Current state

- `imprecise` is empty.
- Proved: `add`, `adc`, `sub`, `sbb`, `and`, `or` and `xor` at every width and in every operand shape `aluShape`
  admits (register destination with register, memory or immediate source; memory destination with
  register or immediate source), any constant, in every encoding the encoder emits: `alu_proved`
  over `Alu` (`Proofs/Alu.lean`, the per-shape `alu_*_matches` and `alu_*_placeable`). `adc` and
  `sbb` read the carry flag on both sides (`Alu.res` and the flags take it as an argument); `and`,
  `or` and `xor` leave AF undefined on both sides, and each choice of it on one side is a choice
  on the other (`pick`/`kpick`, `Outcome.Picks`).
  `pop_r_matches` (`pop` into a register at 64 and 16 bits, `58+r` and `8F /0`: the spec's stack read
  through the null `SS`, then `RSP` and the register in Kraken's order, so `pop rsp` agrees);
  `pop_m_matches` (`pop` into memory at 64 and 16 bits, `8F /0`: the store may fault after the read
  succeeds, and the spec's `base_uses_rsp` adjustment equals Kraken computing the address after
  `rsp` moves up, `memAddr_set_rsp`).
  `mul_r64_matches` (64-bit `mul` with a register source, where both sides leave SF, ZF, AF and PF
  undefined) and `jcc_matches` (`jcc` to a label, every condition, both encodings). Memory operands
  are every one in scope (`AddrExpr.inScope`: base register with or without index, or `rip`, any
  displacement including labels), through `ea_mem_at` and `interp_addr` (`Proofs/AddrExpr.lean`).
- No errata overrides. Hardware comparison exists (`tool/hw-diff.py`) and has found no disagreement on the spike instructions.
