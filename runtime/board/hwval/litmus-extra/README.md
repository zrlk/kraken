# Extra litmus kit (x86-64 tests litmus7 cannot parse)

| Directory | Machine | Tests |
|---|---|---|
| `x86_64-linux/` | any x86-64 Linux (Intel N200, older Intel, AMD) | 51 |
| `arm64/` | AArch64 Linux user mode | 31 |
| `arm64-deps/` | AArch64 Linux user mode (dependency edges, litmus7) | 395 + 4 controls |

The 25 tests of `corpus/lowering/x64` that litmus7 7.58 refuses (`lock
cmpxchg`, `cmpxchg16b`, `movdqa`), 5 controls that the litmus7 kit runs too, and
14 misaligned-access tests (line split, page split, and unaligned within a line;
Kraken makes every access atomic, so a torn value is a finding). `arm64/`: the
same kind of tests for plain unaligned AArch64 accesses (8). Both kits also run
the rule-H separating tests (x86 7, AArch64 19; below). A small generated
harness runs them in the litmus7 style; see each kit's README. Both AArch64 kits
also run the main AArch64 kit's four positive controls (SB, MP, R and 2+2W of
`corpus/aarch64`, in `src/controls_a64/`): `arm64/` in its own harness, `arm64-deps/`
in litmus7's. At home a run fails unless every state Kraken allows for each control
was observed (`compare.py` (5); `deps_compare.py` calls the same check).

- `gen/`: `gen_extra.py` (the generator), `harness.h` (the runtime copied into
  every corpus; x86-64 and AArch64), `README.kit.md` and `README.kit-a64.md`
  (the kits' READMEs). See `REGEN.md`.
- `inputs/split/` (x86) and `inputs/misalign-a64/` (AArch64): the misaligned-
  access tests; `inputs/ruleh-x86/` and `inputs/ruleh-a64/`: the rule-H
  separating tests. The other inputs are `../litmus/inputs/`.
- Comparison at home: `python3 ../litmus/home/compare.py RESULTS.tar.gz`.

## Rule-H separating tests

Kraken's proposed single-copy-atomicity rule H (shaped per ISA) makes a
misaligned access either one event or a fault, per machine row:

- x86 plain: naturally aligned, or size < 8 inside one 8-byte-aligned quadword
  (the rule common to Intel and AMD);
- x86 locked: inside one cache line;
- AArch64 with FEAT_LSE2 (`uscat`): plain accesses inside one 16-byte block
  are one event; acquire/release, atomics, exclusives and CASP keep natural
  (total-size) alignment: "fault (strict until tested)", stricter than the Arm
  ARM until hardware shows them single-copy atomic;
- AArch64 base: naturally aligned.

Every misaligned test of this directory has a `ruleh` record in
`../litmus/home/kraken_states_split.json`: the verdict per row, what the test
separates, and Kraken's own verdict from a rule-H build (`kraken_h`, "pending
H" until there is one). compare.py labels them "rule-H separating" and lists
each with the hardware's outcome (completed, torn, or SIGBUS) in its section
(4). The record's `states` are its untorn states: Kraken's states for the test
at offset 0 (a ruleh-* test as its `offset0_variant`; see REGEN.md), from the
same revision as `kraken_h`. While Kraken H is pending, every torn value or SIGBUS
is a finding (in (1) too). Once a rule-H build's verdicts are recorded, it stays a
finding on a "one event" row and becomes information on a "fault" row, where
Kraken stops the program and claims nothing. On a "fault (strict until tested)"
row a torn value stays a finding (it would rule out loosening the rule), a
SIGBUS is information, and a test that completes untorn is reported as "Kraken
stricter, evidence for loosening" (not a finding). The AArch64 row comes from
the results' machine record (`uscat`).

| Test (`+movs`/`+str+ldr` and `+2W` unless named) | Row | Under H | Separates |
|---|---|---|---|
| x86 `split/U4o2`, `split/U2o1` | x86 | one event | H vs natural alignment |
| x86 `split/U8o1`, `split/U8o4`, `ruleh-x86/H-x86-U4o6` | x86 | fault | H (Intel and AMD) vs the Intel-only P6 rule |
| x86 `split/Split8`, `split/Page8` | x86 | fault | plain access across a line or page |
| x86 `ruleh-x86/H-x86-L8o4` (xchg+xadd, 2W cmpxchg), `H-x86-L4o2` (cmpxchg+xadd, 2W xchg) | x86 | one event | locked inside a line: H vs natural |
| x86 `split/Split8+cmpxchg+mov`, `Split8+xchg+mov`, `ruleh-x86/H-x86-L8o60+2W` (lock xadd) | x86 | fault | split lock: Kraken refuses (SIGBUS possible) |
| AArch64 `misalign-a64/U8o1`, `U8o4`, `U4o2` | lse2 / base | one event / fault | LSE2 vs base |
| AArch64 `ruleh-a64/H-a64-LDAR8o4` (STLR/LDAR), `H-a64-LDAPR8o4+stlr+ldapr`, `H-a64-STLR4o2+2W` (4-byte STLR/LDAR), `H-a64-SWP8o4`, `H-a64-CASAL8o4`, `H-a64-LDADD8o4+2W` (two LDADDAL, read back: the sum) | lse2 / base | fault (strict until tested) / fault | acquire/release and atomics inside a 16-byte block |
| AArch64 `misalign-a64/U8o60`, `ruleh-a64/H-a64-U8o12`, `H-a64-LDAR8o12`, `H-a64-CASAL8o12` | both | fault | across a line; across a 16-byte block inside a line |
| AArch64 `ruleh-a64/H-a64-LDXR8o4` (STR+LDXR, LDXR/STXR loops), `H-a64-CASPW4+2W` | lse2 / base | fault (strict until tested) / fault | exclusives and W-register CASP inside a 16-byte block (SIGBUS expected) |
| AArch64 `ruleh-a64/H-a64-CASP16o8` | both | fault | CASP of X registers: total-size alignment |

Kraken's states come from a rule-H build (0cdb45a9), and each rule-H row also
records Kraken H's own verdict (`kraken_h`, per machine row): a tear or SIGBUS on
a row where Kraken H faults is information, a tear on a one-event or
strict-until-tested row is a finding; compare.py says so on the line.

### Every ordered pair of CPUs

The exit condition for loosening a strict-until-tested row is "no tear on any
core pair". Each extra kit has `run_pairs.sh` (the pairs kits' script,
`../litmus/stress/kit/`): it runs the rule-H and misaligned-access tests
(`pairs_corpora.txt`: AArch64 `misalign_a64`, `ruleh_a64`; x86 `split_x86_64`,
`ruleh_x86_64`) on every ordered pair (I, J) of physical cores, thread P0 on I
and P1 on J, with each CPU's MIDR part (AArch64) or core type (x86 hybrid) in
the log:

    ./build.sh && ./run_pairs.sh quick      # a minute: 1000 iterations per test and pair
    ./run_pairs.sh full                     # calibrated: TARGET_MIN 50 (AArch64), 40 (x86)

Iterations: full mode times a few tests and sets `-s 5000 -r R` so that the
whole run takes TARGET_MIN minutes. The harness runs about 0.7 million
iterations a second (measured on an x86-64 development machine), so on an 8-CPU
Arm machine (56 ordered pairs, 27 tests) each test gets about 2 s, of the
order of a million iterations, on every pair; on a 4-core x86 (12 pairs, 21
tests) about 9 s per test and pair. The default `run_kit.sh full` gives each test about 1 million
iterations in total, on one pair. The split-lock tests stay capped at 200 x 5
iterations per run (split locks are slow, and the kernel may delay them).
Compare with `../litmus/stress/home/stress_compare.py RESULTS.tar.gz`: its
section (4b) lists, per rule-H test, the pairs where it tore, raised SIGBUS or
completed untorn, and says "no tear on any pair" where none tore.

## Dependency-edge tests (`arm64-deps/`, `inputs/deps-a64/`)

`gen/deps_gen.py` writes one AArch64 litmus test per register dependency that
Kraken's table claims, or claims is absent: `Operation.deps`
(`Kraken/AArch64/Deps.lean`), refined per state by `deps`/`depsLSE2`
(`Kraken/Promising/AArch64.lean`) and turned into views by
`instrViews`/`finishInstr` (`Kraken/Promising/Machine.lean`), at 0cdb45a9
(which has the write-back dependency fix). An MP
test (P0: write x, DMB ST, write y; P1: read y, edge, read x) checks an edge that
should order two reads; an LB test (P0: read x, edge, write y; P1: read y, DMB SY,
write x) checks an edge that should order a read before a write. The edge is the
only thing that can forbid the `exists` outcome. Every location is accessed in one
width (Kraken refuses mixed-size accesses), and acquire/release forms that would
order the accesses by themselves are left out (`EDGES.json`, "excluded").

| Class | Tests | What carries the dependency |
|---|---|---|
| `addr` | 98 | address of a read: every load form and addressing mode (register offset, LSL, SXTW, UXTW, pre/post-index), LDP/LDPSW, LDAR/LDAPR/LDXR/LDXP, the read of SWP/LD<op>/CAS/CASP |
| `src` | 38 | the register a load form writes: W/B/H/signed loads, LDUR, LDP/LDXP destination 1 and 2, SWP/LD<op> Rt, CAS Rs on a failed compare, CASP Rs pair |
| `alu` | 85 | one ALU or flag operation between the read and an address (ADD/SUB/logical/shift/extract/multiply/divide, BFI/MOVK reading their destination, flags through CMP/TST/CCMP into ADC/SBC) |
| `wb` | 25 | the written-back base of a pre/post-indexed access: base address -> base (8); 17 of them are negative: STR/STRB/STRH data -> base (12, the hardware-found case: a store's written-back base depends on the base only) and STP data -> base (5, per-store data) |
| `data` | 60 | data of a write: STR/STRB/STRH/STUR all modes, each STP slot, SWP/LD<op> Rs, CAS Rt, CASP data pair |
| `addr-st` | 44 | address of a write, all store forms and modes, LDXR/STXR, SWP/LD<op>/CAS/CASP |
| `ctrl` | 25 | CBZ/CBNZ/TBZ/TBNZ, CMP/CMN/TST/SUBS/ADDS/ANDS + B.cond, CCMP/CCMN chains -> write; control + ISB -> read |
| `pick` | 18 | CSEL/CSINC/CSINV/CSNEG (and CINC/CINV/CNEG): the selected source -> read address; the condition -> write data/address |
| `cas` | 7 | CAS/CASP comparand -> the write |
| `none` | 50 | negative controls, where the table claims no edge: STXR/STXP data, unselected CSEL source, CSEL condition -> read, control -> read without ISB, the loaded value -> a load's written-back base, CAS Rs after the CAS, MOVZ/MOVN, killed registers and flags, the STP slot that does not depend |

`../litmus/home/kraken_states_deps.json` holds, per test, the table's verdict,
Kraken's states (krakenlitmus_aarch64 at 0cdb45a9, fuel 64, and with `-lse2`),
the states of a second Kraken binary when given (`alt`; none recorded) and the
pinned herd's (7.58+1 9574394f, Arm ARM M.d, `-variant mixed`). Kraken agrees
with the table on 448 of 450 tests. Kraken and herd differ on 8: herd forbids
the post-indexed `STR` data -> written-back base tests, which Kraken allows
(6; herd allows the pre-indexed ones, as Kraken does), and Kraken allows a failed
CASP's Rs pair as an address source where herd and the table forbid it (2).
litmus7 7.58 and herd refuse the same 55 tests (forms their AArch64 parser lacks:
ADC/SBC, CCMP/CCMN, CMN, CLZ/CLS, SBFX/UBFX/BFXIL/BFI, SXTB/UXTB..., SDIV/UDIV,
SMULH/UMULH, CINV/CNEG, LDUR narrow/signed forms, STUR); they stay in the Kraken
and table columns. The kit fixes three misprints of litmus7's AArch64 back end in
the generated C (`MANIFEST.json`, `litmus7_misprint_fix`): store `lsl,#n`,
post-indexed LDP without a comma, EON printed as EOR.

The kit runs like the arm64 kit (`./build.sh`, `./run_kit.sh quick|full`;
`full` is calibrated to `TARGET_MIN`, 45 minutes by default for this kit). At home:

    python3 gen/deps_compare.py RESULTS.tar.gz

prints, per test, FINDING (a hardware state Kraken forbids), information (a state
herd forbids but Kraken allows, an `exists` outcome observed where Kraken allows it,
or a test that did not run) or agree, a table per edge class, and the
Kraken/herd/table disagreements. `python3 gen/deps_compare.py --selftest` injects a
forbidden state, a herd-only state and a missing test, and checks that a states file at
another Kraken revision than the inputs' is refused (as it is in every run); `python3 gen/deps_gen.py
--selftest` checks the generator. Regenerating: `REGEN.md`.
