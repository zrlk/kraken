# KrakenASL hardware session 3: alignment of acquire and release, 2026-12-26

A targeted probe for `ASL_FINDINGS.md` finding 24, not a run of `hw-session.sh`. Each case is a
static binary that does one access at a chosen offset into a page-aligned buffer and exits 0 if
it completes. A SIGBUS handler prints the signal's `si_code` and `si_addr`, the fault address and
the ESR from the signal frame, and exits 7. Probe: `translate/align-probe.py` (generates and
assembles the cases with GNU `as` and `ld`) and `translate/align-probe.sh` (`/bin/sh` driver). 51
cases.

## Machines

Two Linux machines, EL0. Every CPU of each machine is the same core type, so the runs were not
pinned:

| machine | core | FEAT_LRCPC (`lrcpc`) | FEAT_LSE2 (`uscat`) |
|---|---|---|---|
| A | an Armv8.2 core without FEAT_LSE2 | yes | **no** |
| B | an Armv9 core with FEAT_LSE2 | yes | yes |

The probe ran twice on each, first recording only the exit status, then with the handler; the
two runs agree.

## Results

Offsets: aligned (16); inside one 16-byte quantity (17, and 18 or 20 for 4 and 8 bytes); across a
16-byte boundary (ending at byte 32); across a 64-byte line. "fault" = SIGBUS with `si_code` 1
(`BUS_ADRALN`), `si_addr` and the fault address equal to the address accessed, and an ESR with
exception class 0x24 (Data Abort from a lower Exception level) and fault status 0x21 (Alignment
fault): `0x92000021` for the loads, `0x92000061` (WnR set) for `STLR`.

| instructions | aligned | inside 16 bytes | across 16 bytes | across 64 bytes |
|---|---|---|---|---|
| A: `LDAPR`, `LDAR`, `STLR` (32 and 64 bits), `LDAPRH`, `LDARH` | completes | **fault** | fault | fault |
| B: the same | completes | **completes** | fault | fault |
| A and B: `LDR` W/X (control: `SCTLR_EL1.A` clear) | completes | completes | completes | completes |
| A and B: `LDAPRB` (control: a byte never faults) | completes | completes | — | — |

Every case on each machine: 51 of 51 as in the table. QEMU 11.0.5 user mode gave the same 102
results, including the ESR values, on a model without FEAT_LSE2 (`-cpu neoverse-n1`) and one
with (`-cpu max`). Not tried: `STLRH`, and the FEAT_LRCPC2 forms (`LDAPUR`, `STLUR`), which
machine A does not implement.

## Reading

- A follows the Arm ARM's text (B2.8.2.1.3, C3.2.11) and Kraken's rule: without FEAT_LSE2 an
  unaligned acquire or release takes an Alignment fault, even inside one 16-byte quantity. The
  2026-12 pseudocode completes these accesses (finding 24).
- B follows the text and the pseudocode, which agree with FEAT_LSE2 and `SCTLR_EL1.nAA` clear
  (not read; the faults across 16 bytes are what `nAA` clear gives): an unaligned access completes
  inside a 16-byte quantity and faults across one. Kraken faults inside too: incomplete there,
  never unsound, and outside `AlignOK`.
- Unaligned `LDR` completes at every offset on both, so `SCTLR_EL1.A` is clear: the faults come
  from the acquire and release rule, not from alignment checking.

The raw results are not checked in. To run the probe again: `python3 translate/align-probe.py
OUT` here (needs GNU `as` and `ld` for AArch64), copy `OUT/bin`, `OUT/cases.txt` and
`translate/align-probe.sh` to the machine, and run `sh align-probe.sh` there (no root, no
network, no tools beyond `/bin/sh` and `awk`); it writes `results.txt`.
