# KrakenSDM trusted base

Everything a `SoundWrtSDM` proof relies on that is not translated mechanically from Intel's spec.
Each entry is a place where a mistake would make a proof say less than it seems to. Changes to any
of these need review against the SDM, and an entry here (or in `GAPS.md`) saying why.

## The translator

`translate/*.py` turns the spec into Lean. Its output elaborates or the build fails; a translation
mistake that still elaborates (for example, the wrong operator) would be trusted. Mitigations: unit
tests (`translate/test_translate.py` for parsing; `translate/test_lowering.py`, which translates
hand-written ISA functions and has Lean evaluate them against expected values), reading the generated code for the spike forms, and three-way
fuzzing against hardware (plan, Phase 1).

One lowering choice is not read off the spec: a declared bit-vector variable (`var r : Bits(8 * N)`)
starts as zeros of its declared width, since the language leaves its initial value to the
implementation. Code that writes it a slice at a time (`Byte_Reverse`) needs the width; none of the
translated code reads a bit before writing it.

Scope exclusions in `generate.py` (`in_scope`), each a form the encoder never emits: forms with a
leading `F2`/`F3` that is not a mandatory prefix (MOV's `XRELEASE` variants), segment-register moves
(Kraken has no segment registers), MOV's absolute-offset forms `A0`-`A3`, whose memory operand
has no base register (not in `AddrExpr.inScope`), far `call`/`jmp`/`ret` (segments again),
`ret imm16` (Kraken's `ret` takes no operand), and `push`/`pop` of `FS`/`GS`.

`manifest.DEFAULT64` lists the forms whose operand size in 64-bit mode is 64 without REX.W: the
SDM's "d64" (`push`, `pop`) and "f64" (indirect near `call`/`jmp`, `ret`) opcode attributes
(Volume 2, Appendix A.2.5), which the spec's metadata does not carry. The generated
`FormEncoding.default64` carries it to `decodeForm`. A wrong entry gives the form a 32-bit operand
size, which the differential run and the hardware comparison would show as a different `rsp` or
memory value.

## `Isa.lean`: the language

- `Bits`, the arithmetic and bitwise instances, `Sliceable.slice`, `Isa.setSlice`,
  `Isa.matchMask`, `Isa.intRange`.
- `Outcome`: `UNSPECIFIED` is a nondeterministic choice (`choose`); a refinement proof must hold
  for every choice (`Outcome.All`).
- Checked mode (`Isa.checked`): width agreement of `Bits` `+`, `-`, `and`, `or`, `xor`, `==`
  (`IsaEq`), slice bounds, `Isa.setSlice` value width and bounds, and non-negative `Isa.pow`
  exponents. Executable runs panic on a violation; in proofs `checked` is the identity
  (`checked_eq`), so the proof model is total and gives such code a meaning. This follows Kraken's
  policy that malformed code is rejected before it reaches the semantics; the differential run
  (`Diff.lean`) is what shows the spike forms never hit these cases.
- `Isa.div`, `Isa.mod`: fail (`Outcome.fail`) on a negative operand or a zero divisor, as the
  language reference makes these a runtime error.
- The standard library (`Isa.Zero_Extend`, `Isa.Is_Parity_Even`, ...), which the spec publishes as
  signatures with prose. The mapping from spec names is `translate/manifest.py` (`PURE`).

## `Env.lean`: the machine

| Item | What it replaces | Notes |
|---|---|---|
| `St`, register accessors | Unpublished register declarations | GPR sub-registers (`AH` etc.) merge into the 64-bit register |
| `RFLAGS_Type`, `CR0_Type`, `CR3_Type`, `CR4_Type`, `IA32_EFER_Type`, `XCR0_Type`, `IA32_U_CET_Type` fields | Unpublished bitfield layouts | Bit positions from the SDM; only the fields the spike uses |
| `IA32_CET`, `SSP`, `CET::Check_Return_RIP`, `CET::Shadow_Stack_Push`, `CET::Set_Tracker_Status` | CET state and shadow-stack operations | All fail. The spec reaches them only when `CR4.CET` is set (`CET::Is_Shadow_Stack_Enabled` and `Is_End_Branch_Enabled_And_Not_Suppressed`, translated); a proof about `call`, `jmp` or `ret` needs `CR4.CET` clear in `Inv` (GAP-5) |
| `Translate_Linear_To_Physical`, `Physical_Mem_Read`, `Physical_Mem_Write` | Paging and physical memory (unpublished) | The spec's `Logical_Mem_Read`, `Logical_Mem_Write`, `Translate_Logical_To_Linear` (segmentation, canonicality with linear-address masking, alignment checking, LASS), `Push_Stack` and `Pop_Stack` are translated; only what lies below them is replaced. The physical address is the linear one, and an access faults (#PF) unless every byte is present in `St.mem` (for a write too). Memory types are not modelled |
| `Check_Data_Read_Breakpoint`, `Check_Data_Write_Breakpoint` | Debug-register checks (unpublished) | Fail if any breakpoint is enabled in `DR7` (`L0`-`L3`, `G0`-`G3`); `Inv.noBreakpoints` rules that out |
| `Check_UC_Lock`, `Check_Split_Lock`, `Check_Bus_Lock_Trap`, `Unimplemented_Feature` | Locked accesses; the spec's own "not specified here" | Fail. The spec reaches the lock checks only for a `lock` prefix, which the encoder never emits |
| `Mem_Fetch` | Spec definition | 15-byte limit and canonicality as in the spec; bytes from `St.code` |
| `inMode64`, `isCanonical` | `Is_64Bit_Code_Segment(CS)`, `Is_Canonical_Wrt_Paging_Mode(ignore_LAM)` | Restated for `Mem_Fetch` because the environment precedes the generated code |
| `decodeForm` (`Statement.lean`) | The unpublished opcode tables | The prefix decoder is the spec's own (`Decode_Prefixes`, translated). The opcode and ModRM bytes are checked against the encoder's chosen form's encoding string (`FormName.encoding`, generated from the form's `<encoding>` metadata), and a mismatch fails. The string does not distinguish a register `r/m` from a memory one (`ADD_GPRv_GPRv_01` and `ADD_MEMv_GPRv` are both `01 /r`), so `mod` is checked against whether the form computes an effective address (`<callee>Effective_Address</callee>`). Across the whole spec that callee matches the memory forms except five out of scope (three AMX tile loads and stores without it, two `PREFETCHW` register forms with it). For a `+r` opcode (`B8+r`, `0F C8+r`; `plusR`) only the opcode's top five bits are checked, since the low three name the register the form reads from `opcode`; `FormName.valid` checks that all eight bytes are opcodes of the form's map (no prefix, no escape). The form's operand size, where its metadata fixes one, overrides the prefix decoder's; otherwise a d64/f64 form (`default64`, above) turns the prefix decoder's 32 into 64. `Stack_Address_Size` is 64, as in any 64-bit mode |
| `ES`, `FS`, `GS`, `CPUID_APX_F` | Unpublished state | Read by `Decode_Prefixes` (segment-override prefixes, EVEX/REX2). The encoder never emits those prefixes |
| `Isa.repeatFuel` | `repeat … until` | 16 iterations, then a spec failure. The prefix loop ends within 15 bytes because `Mem_Fetch` faults past the 15-byte limit |
| `cond_*` | Unpublished `<exception_condition>` meanings | Each read from its name. The translator checks each form's `<callee>`/`<var-used>` metadata against its code plus the functions and variables declared per condition in `manifest.EXCEPTION_CONDITIONS`, so a condition whose unpublished code calls something else (for example, raises #NM rather than #UD) is reported. `generate.py` prints the conditions in scope (8 for the forms translated today). The three added with `MOVSX`/`MOVZX` choose among forms that the encoding string does not distinguish: `VEX_W_0`/`VEX_W_1` raise #UD when `REX.W` is 0/1 (read as `context.rex_w`, which the prefix decoder sets for REX as well as VEX), and `OSZ_Prefix` when a `66` prefix is present; each form raises #UD under the condition that selects another, which is how the encoder's choice among `MOVSX_GPR16_MEMw`, `MOVSX_GPR32_MEMw_0` and `MOVSX_GPR64_MEMw_0` is checked. |
| `step` | The spec's `Step` loop body | Resets `Branch_Taken` and the default error code, runs the form, commits `RIP := Next_IP` unless the form branched |
| `Isa.unreachable` | `Std::Unreachable` | A spec failure |

Where the environment meets something it does not model, it fails (`Outcome.fail`), which no
refinement proof can discharge, rather than guessing a behaviour.

`Inv` (`Statement.lean`) rules out the states in which the theorems would meet such a failure or a
feature Kraken lacks. Since the memory path became the spec's own (plan, C4a) it no longer assumes
linear-address masking (LAM) is off: masking is the identity on the low addresses `Rel.memLow`
requires, and at CPL 3 LASS allows them, both proved over the spec's code (`lam_low`,
`Check_LASS_Violation_run`). It now assumes instead that no data breakpoint is enabled
(`noBreakpoints`) and that `SS` is the stack segment (`dataSegs`).

## `Encode.lean`: the instruction-to-form map

`encode` maps a Kraken `Instr` to the bytes and the form that decodes them. The theorems quantify
over its results, so it is part of what they mean. It makes three claims, checked in different ways:

| Claim | Checked by |
|---|---|
| The bytes are an encoding of the instruction | `tool/check-encodings.py`: with its labels at the addresses the encoder assumed, the GNU assembler and linker's encoding is among them, and each one disassembles to the same instruction; an instruction the encoder rejects (a value out of range for its slot) the toolchain rejects too, rather than truncating it. Not proved. |
| The form, given the decode fields, behaves like the instruction | The proofs (`SoundWrtSDM`, `CompleteWrtSDM`) and the differential run. |
| The bytes decode to that form | Proved for the prefixes, and checked against the form's encoding string for the opcode and ModRM bytes: `Sdm.run` decodes the bytes in code memory with `decodeForm`, which fails if they are not the form's, and `Sdm.run_eq` (`Proofs/DecodeRun.lean`) proves it succeeds for every encoding the encoder produces, with the fields the per-form proofs use. What remains trusted is that the encoding string and operand kind identify the form, which is what the unpublished opcode tables would say. The check leaves undistinguished some forms with identical encoding strings: each `Jcc` form and its `_1` twin (`JZ_RELBRb_0` and `JZ_RELBRb_1`, ...), and MOV's, MOVSX's and MOVZX's numbered memory variants (`MOV_MEMv_GPRv_1` to `_4`, ...), whose generated code is identical up to exception conditions the encoder's prefixes do not meet; and `JCXZ`/`JECXZ`/`JRCXZ` (`E3 cb`, chosen by address size), which the encoder never emits. The encoder uses the `_1` (or `_0`) variant. |

Reviewing it: an instruction's encodings are its rows (`aluRows`, `mulRows`, `movRows`, `movxRows`, ...),
each a form, its operand places, and whether it carries `66` and `REX.W` (`row`, or `row64` for the
forms that default to 64 bits, `row0` for those whose size the width does not choose). The opcode bytes, `/digit`, a
mandatory `66` and the operand size the decoder reports all come from the form's encoding string
(`formRow`), so what remains to check against the SDM's opcode table is the choice of form; `rows_ok`
proves the rest consistent with `decodeForm`. Operands are encoded by the shared `Place.apply` and
`memFields`. The ALU operations share `aluRows`, which takes each one's form names from an `AluOp`
(`AluOp.add`, `AluOp.sub`, ...); those tables are what to check.

The proofs about `add`, `adc`, `sub`, `sbb`, `and`, `or` and `xor` are stated once over `Alu` (`Proofs/Alu.lean`). That adds nothing
to trust: the `alu_form` command derives each form's code with the operation abstracted, and every
`Alu` instance proves, by `rfl`, that each generated form is that code at its own operation, and
that its forms' encoding strings follow the opcode-base and `/digit` pattern the shared proofs
assume (`AluOp.Encodings`).

Constants: the encoder writes the value of each constant, which the theorems take from Kraken's own
evaluation (`ConstExpr.value`, proved equal to Kraken's `ConstExpr.interp` in `Proofs/Value.lean`)
under Kraken's labels at the instruction's address. So any `ConstExpr` anywhere a constant may
appear is covered, and the trusted part is only that the toolchain writes the same value: checked by
`tool/check-encodings.py` on every shape (literal; label; label plus literal; difference of labels,
alone or nested; label minus either end of the instruction; the end minus a label; either end
alone), in every slot, `rip`-relative displacements included, with labels placed so that the values
cover the slot's range and its edges. Labels are defined relative to the start of the instruction,
so that a value depending on an address goes through a relocation the linker resolves and
range-checks, and a difference of labels is resolved by the assembler. A displacement may be encoded
in its shortest form or in 32 bits; the toolchain uses 32 bits for a constant it cannot compute when
it picks the encoding (one naming a label defined later), and the shortest form for one it can.

What the check does not show:

- The text it assembles is not Kraken's printed text. Each constant is written as a symbol defined
  by the constant's expression, fully parenthesized, with the ends of the instruction as labels
  around it. Kraken's printers differ in two ways, neither visible to the theorems, which never go
  through text: they spell both ends `.`, which the assembler reads as the start (GAP-8), and print
  `L-(M-4)` as `L-M-4`.
- One toolchain path is narrower than the encoder: a label used as a 32-bit operation's immediate is
  an `R_X86_64_32` relocation, which `ld` accepts for unsigned values only, while the assembler (and
  the encoder) also accept negative ones down to -2^31, with the same bytes. That only means the
  theorems cover a few encodings this path never produces. The check then defines every symbol as
  its number instead, and counts the case.
- For an encoding of one length, the toolchain may pick another (a long displacement for a constant
  it could not compute); length-dependent constants then differ, and the check compares that
  encoding with the toolchain's under numeric definitions, which fix the values.

What it does not encode is not trusted: `Encodable.lean` says in Kraken's terms which instructions
are in scope (`Instr.inScope`) and which an assembler accepts (`Instr.isEncodable`: no two memory
operands, no index `rsp`, no `ah`..`dh` beside a REX prefix, immediates and displacements that fit),
and `Proofs/Encodable.lean` proves the encoder produces an encoding exactly when both hold. Those two
predicates are what a reviewer checks against the SDM's operand rules, instead of the encoder's
failure paths.

A constant can depend on the instruction's own length (`after_current_instruction`), and `Placed`
needs the encoding to have the length that valued it. `Placeable i` (in `Statement.lean`) says some
length is consistent wherever `i` starts, and `Proofs/Placeable.lean` proves it for each instruction
with a theorem (`jcc` with its `rel32` form, `add r, imm` with `81 iz`, `add r8, imm8` with `80 ib`, `add m, imm` with `81 iz` or `80 ib` and a 32-bit displacement (`add m, r` and `add r, m` have one row each), and `sub` in the same forms). With `witness_ok`, every hypothesis of the
theorems can then be met.

Scope today: 64-bit address size, memory operands with a base register (and optional index) or
`rip`.

## Code memory

`St.code` and `St.mem` are separate maps, as Kraken's code and `dmem` are. The model does not
represent self-modifying code or reading instruction bytes as data: a write never changes
`St.code` (soundness theorems state `σ'.code = σ.code`), and Kraken's `require_exec_access` and
`require_write_access` effects, which a client can use to keep the two apart, are ignored by
`Effects.All` and so by the theorems.

## Proof dependencies on Kraken internals

`Proofs/Memory.lean` uses `import all Kraken.Mem` to unfold `Mem.loadBytes` and `Mem.loadInt`,
which Kraken does not expose. This trusts nothing new, but a change to those definitions can break
the proofs.

## Errata overrides

Places where the spec model is deliberately weakened because real processors differ from the SDM
(see `RATCHET.md`, "Hardware divergence"). Each entry names the function or form, the value made
unspecified (or the set of values allowed), the vendor and processor on which each behaviour was
seen (other vendors' processors are in scope, so an entry may cover behaviour no Intel processor
shows), and the evidence (a three-way fuzzing result or a documented erratum). The headline claims agreement
with the SDM as amended by these entries.

None yet.
