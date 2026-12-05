# Gaps between Kraken and Intel's spec

This file lists places where Kraken's x64 semantics and Intel's executable spec disagree in a way that would best be fixed by changing Kraken. `KrakenSDM` never waits for such a change: each gap is worked around by a named hypothesis (in `Requires` or `Matches`) or an invariant clause, and recorded here. When Kraken closes a gap, the hypothesis is deleted and the theorems get stronger.

Adding or changing a workaround needs an entry here, evidence where it applies, and review by a person: a workaround that makes a proof go through without evidence is not allowed.

Each entry records: what the spec requires (in our own words), what Kraken does, the evidence, the workaround and the hypothesis that carries it, the proposed Kraken change, and status.

## GAP-1: branches to non-canonical addresses

- **Spec:** a near branch (`jmp`, `jcc`, `call`, `ret`) whose target is not canonical raises #GP at the branch instruction, before `RIP` changes.
- **Kraken:** sets the program counter to the target and continues. For direct branches the target is a label, so this only matters if code is placed at a non-canonical address. For `ret` and indirect `jmp`/`call` the target is data.
- **Evidence:** reading the spec's near-branch operations, and `tool/hw-probes/gap1-noncanonical-branch.c` (a taken `jz rel32` from the top of the user half to 2^47 + 0x1000). On an AMD processor (2026-12-04) the fault is reported at the branch, as the spec says. Intel SDE 10.13.1 reports it at the target, as Kraken would; SDE is an emulator (`RATCHET.md`, cause 1), so this awaits Intel silicon before it counts either way.
- **Workaround:** `Requires` states that a `jcc` target is below 2^47 (`Low`), so canonical in every paging mode; `jcc_sound` uses it (`Proofs/Jcc.lean`). `jcc_complete` does not need it: where the spec faults, its hypothesis is false.
- **Proposed Kraken change:** make indirect branches and `ret` require a canonical target, or state canonicity of return addresses in the calling-convention specs.
- **Status:** open.

## GAP-2: FS/GS segment overrides

- **Spec:** memory operands may carry an FS or GS override, which adds the segment base.
- **Kraken:** has no segment-override syntax.
- **Workaround:** `Matches` excludes encodings with a segment-override prefix, and `Inv.dataSegs` makes `DS` and `SS` ordinary data segments (and `SS` the stack segment, which the spec's `Push_Stack` and `Pop_Stack` assert), so a memory operand's segment is the null segment (`NullData`, `Proofs/Memory.lean`) and its linear address is its offset.
- **Proposed Kraken change:** add override syntax and FS/GS bases (already planned).
- **Status:** open.

## GAP-3: `lock`

- **Spec:** 17 instruction files have locked forms.
- **Kraken:** has no locked operations.
- **Workaround:** locked forms are not mapped to any Kraken instruction.
- **Proposed Kraken change:** a design for locked operations covering all 17 files.
- **Status:** open.

## GAP-4: required CPU features

- **Spec:** forms raise #UD when a CPU feature is absent or the matching OS enablement (`CR4`, `XCR0`) is off.
- **Kraken:** does not record which features an instruction needs.
- **Workaround:** `Requires` states that the features are present and enabled. For the SSE forms in the spike, the invariant states that the operating system has enabled SSE (`CR4.OSFXSR` set, `CR0.EM` and `CR0.TS` clear); see `Inv.sse` in `Statement.lean`.
- **Proposed Kraken change:** tag instructions with their required features, so a proof states what hardware it assumes.
- **Status:** open.

## GAP-5: CET

- **Spec:** `call`, `ret` and indirect `jmp` update shadow-stack and indirect-branch-tracking state when CET is enabled.
- **Kraken:** models neither.
- **Workaround:** the environment fails on every CET operation (`Env.lean`, `TRUST.md`), which the spec reaches only with `CR4.CET` set. The differential test's state (`witness`) has it clear. `Inv` does not say so yet, since no proof covers `call`, `jmp` or `ret`; the first one adds `¬σ.cr4.getLsbD 23` to `Inv`.
- **Proposed Kraken change:** at minimum, state this in the README's scope list.
- **Status:** open.

## GAP-6: flag computations are not named

Not a semantic gap.

- **Kraken:** computes flags inline in one large `match` in `Operation.interp`, so there are no per-operation definitions for lemmas to cite.
- **Workaround:** core lemmas are stated over `BitVec`.
- **Proposed Kraken change:** factor per-operation results into named definitions.
- **Status:** open.

## GAP-7: alignment checking (#AC)

- **Spec:** in user mode with `CR0.AM` and `RFLAGS.AC` set, a misaligned data access of up to 8 bytes raises #AC.
- **Kraken:** completes misaligned accesses (except where it models #GP for explicitly aligned SSE accesses).
- **Evidence:** the spec's `Translate_Logical_To_Linear` (alignment check), and Kraken's `MachineData.load`/`store`. `tool/hw-probes/gap7-alignment-check.c` (`add` from a misaligned 8-byte operand with `RFLAGS.AC` set, under Linux, which sets `CR0.AM`) raises #AC on an AMD processor and under Intel SDE 10.13.1 (2026-12-04).
- **Workaround:** the invariant states `RFLAGS.AC` clear (`Inv.noAlignmentCheck`). No instruction in Kraken's syntax sets it.
- **Proposed Kraken change:** none needed while Kraken has no `popf`/`stac`; if it gains them, model #AC or state the assumption in the README.
- **Status:** open.

## GAP-8: Kraken's printers spell `after_current_instruction` as `.`

- **Kraken:** `ConstExpr.after_current_instruction` evaluates to the end of the instruction (`p.upper`). The Intel and AT&T printers (`PrintIntel.lean`, `PrintATT.lean`) print it as `.`, except in the two shapes the parser produces for `rip`-relative operands and branch targets (`L - after_current_instruction`), which they print as plain `L`.
- **Toolchain:** in GNU `as`, `.` is the address of the *start* of the instruction. Seen with GNU `as` on x86-64 Linux: `add rax, OFFSET (L - .)` with `L` immediately after the instruction assembles to the immediate 6 (the instruction's length), where Kraken's semantics gives 0.
- **Why it is listed here:** this file is for disagreements best fixed in Kraken; this one is between Kraken and the assembler rather than Kraken and the spec, and was found while checking encodings of symbolic constants.
- **Effect on `KrakenSDM`:** none on the theorems, which relate Kraken's semantics to bytes and never go through printed text. It is a disagreement between Kraken's printers and its semantics, so a program printed and reassembled by Kraken can behave differently from what Kraken proved about it.
- **Workaround:** none needed here. The parser never produces `after_current_instruction` outside the two unwrapped shapes, so printed programs that came from the parser are unaffected.
- **Proposed Kraken change:** print `after_current_instruction` in a way `as` reads as the end of the instruction (for example, a local label after it), or reject it in the printers outside the unwrapped shapes.
- **Status:** open; reported upstream as [AeneasVerif/kraken#290](https://github.com/AeneasVerif/kraken/issues/290).

## GAP-9: Kraken's printers drop parentheses in nested constants

- **Kraken:** the AT&T printer (`PrintATT.lean`) prints `.sub a b` as `a-b` without parentheses, so `L - (M - 4)` prints as `L-M-4`, which GNU `as` reads as `(L - M) - 4`. Seen with the printer's own output: `addq $L-M-4, %rax`, with `L = 100` and `M = 10`, assembles to the immediate 86, where Kraken's semantics give 94. The Intel printer parenthesizes every sum and difference.
- **Why it is listed here:** like GAP-8, a disagreement between Kraken's printer and its semantics, found while checking encodings of symbolic constants.
- **Effect on `KrakenSDM`:** none on the theorems, which never go through printed text. `tool/check-encodings.py` prints constants itself, fully parenthesized.
- **Workaround:** none needed here. The printer's docstring says values outside the parser's image (such as nested arithmetic) won't round-trip, and the parser produces no nested differences.
- **Proposed Kraken change:** parenthesize the right operand of `-` (or every operand, as the Intel printer does).
- **Status:** open; reported upstream as [AeneasVerif/kraken#291](https://github.com/AeneasVerif/kraken/issues/291).

## GAP-10: Kraken's printers omit `*` on indirect `jmp` and `call`

- **Spec:** not a semantic gap. The AT&T syntax for an indirect near branch marks the operand with `*` (`call *%rax`, `jmp *8(%rax)`); without it GNU as warns ("indirect call without `*'") and LLVM's assembler rejects the line.
- **Kraken:** `PrintATT.target` prints `call %rax` and `jmp 8(%rax)`. Kraken's parser accepts that form, so Kraken round-trips, but its output does not assemble with `--fatal-warnings` or with LLVM.
- **Evidence:** `tool/check-encodings.py` (before it added the `*` itself) rejected every indirect `jmp`/`call`; `as --64` and `clang -c` on `call %rax`.
- **Workaround:** `tool/check-encodings.py` adds the `*` (`gas_syntax`), since it checks the encoder, not the printer. The printer-to-assembler test (plan, E7) will show this gap.
- **Proposed Kraken change:** print `*` before a register or memory target in `PrintATT.target` (and accept it in the parser).
- **Status:** open.

