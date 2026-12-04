# Extra kit: x86-64 Linux, tests litmus7 cannot parse

This directory is `runtime/board/hwval/litmus-extra/x86_64-linux/` of the
repository (formerly the `litmus-n200-extra` kit; runs on the N200, older Intel
and AMD). Get it from a checkout of the branch, or from
`hwval-litmus-extra.tar.gz` (a `git archive` of `runtime/board/hwval/litmus-extra/`).
Generated sources: see `../REGEN.md`.

litmus7 7.58 refuses 25 tests of Kraken's `corpus/lowering/x64`: its X86_64
parser has no `cmpxchg` (16 tests), no `cmpxchg16b` (4) and no `%xmm`
registers (5). Locked RMWs are the least-covered part of Kraken's x86 model,
so this kit runs those 25 tests with a small harness of its own, built in the
litmus7 style, plus 5 controls that litmus7 also runs (the main x86_64-linux
kit), to compare the two harnesses, plus 21 misaligned-access tests (below). Needs only `sh`, `gcc`, `make` and coreutils;
no network, no root.

## Commands

    cd runtime/board/hwval/litmus-extra/x86_64-linux   # or: tar xzf hwval-litmus-extra.tar.gz && cd litmus-extra/x86_64-linux
    ./preflight.sh             # checks the tools and CPU flags (cx16); prints what is missing
    ./build.sh                 # compiles the 51 tests (seconds)
    ./run_kit.sh quick         # under a minute: checks that everything runs
    ./run_kit.sh full          # the measurement: about 30 min (calibrated)

Bring back the tarball printed at the end:
`results/<host>-<cpu model>-x86_64-linux-extra-<mode>-<date>.tar.gz` (per-corpus
logs in litmus7's format, the same machine record as the main kit including
`topology.txt` and `x86_flags.txt`, run_info, calibration).
`TARGET_MIN=60 ./run_kit.sh full` runs longer; `./run_kit.sh full -s 5000 -r 3000`
fixes the options.

## Tests

`src/corpus_lowering_x64_extra/` (25): 2+2W+cmpxchgs, CAS16+cmpxchg16bs,
CoRR+cmpxchg, CoRR16+movdqa, CoWW+movdqa+cmpxchg16b, IRIW+cmpxchgs,
LB+cmpxchgs, MP+cmpxchg+po, MP+po+cmpxchg-fail, MP+po+cmpxchg,
MP+po+cmpxchg16b, MP+po+movdqa-flag, MP16+cmpxchg16b+movdqa, MP16+movdqa+po,
R+po+cmpxchg, SB+cmpxchg-fail+mfence, SB+cmpxchg-fails, SB+cmpxchg16b+mfence,
SB+cmpxchg16b-fail+mfence, SB+cmpxchgs, SB16+mfences, SB16+movdqas,
Treiber+cmpxchg+mov-addr, Treiber+cmpxchg+mov-po,
TreiberPop+cmpxchg+mov-addr-cmpxchg.
`src/controls_x86_64/` (5): SB, SB+mfences, MP, R, 2+2W from `corpus/x86_64`.
`src/split_x86_64/` (14, `../inputs/split/`), misaligned accesses; Kraken makes
every access one atomic event, so a torn value (bytes of two values) is a
finding against Kraken:
- Split8+movs, Split8+2W, Split8+cmpxchg+mov, Split8+xchg+mov: an 8-byte
  location at byte 60 of its line, so every access straddles two cache lines
  (the SDM does not promise atomicity for a plain split access);
- Page8+movs, Page8+2W: an 8-byte location at byte 4092 of a 4 KiB page (it
  straddles two pages and two lines);
- U8o1, U8o4 (8-byte at line offsets 1 and 4), U4o2 (4-byte at offset 2), U2o1
  (2-byte at offset 1), each `+movs` (store all ones / load) and `+2W` (two
  stores): unaligned but within one cache line, which the SDM (Vol. 3A 11.1.1)
  guarantees atomic on P6 and later; no tear is expected, and a tear would
  contradict that guarantee.
`+movs`: Kraken allows 0 or all ones; `+2W`: one of the two stored values. The two locked ones (a split lock) run only 200 x 5 iterations:
split locks are slow, and with `split_lock_detect` the kernel may delay each
one or stop the process with SIGBUS, which the harness records
(`Harness: SIGBUS`, exit status 77; compare.py lists the test as not run with
that reason). Measured on an AMD EPYC (Zen 3) virtual machine: the plain line-split and
page-split accesses tear (Split8 0.1-1%, Page8 2-8% of iterations); the locked
ones and all the within-line ones did not.
`src/ruleh_x86_64/` (7, `../inputs/ruleh-x86/`), tests that separate Kraken's
rule H from natural alignment and from the Intel-only P6 rule:
H-x86-U4o6+movs/+2W (plain 4-byte at byte 6: crosses a quadword inside a line),
H-x86-L8o4+xchg+xadd/+2W (locked 8-byte at byte 4: xchg and lock xadd; two lock
cmpxchg), H-x86-L4o2+cmpxchg+xadd/+2W (locked 4-byte at byte 2), and
H-x86-L8o60+2W (two lock xadd at byte 60: a split lock, 200 x 5 iterations,
SIGBUS possible). Kraken's verdict under rule H for each misaligned test, and
what compare.py does with a tear or a SIGBUS: `../README.md` (Rule-H
separating tests).
IRIW+cmpxchgs has 4 threads.

CPU flags: the 4 cmpxchg16b tests need `cx16`; without it they are skipped and
say so (`KIT: ... skipped: the CPU lacks cx16`). Everything else needs SSE2.
CPUs: as in the main kit (`topology.sh`): threads are pinned, in order, to the
first SMT sibling of distinct physical cores (`-p`); `KIT_SMT=1` is accepted
but this harness runs one instance at a time, so it changes nothing.

## The harness

`gen_extra.py` writes one C file per test. Each thread's code is the test's
instructions **verbatim** in one GCC asm block: the only rewrites are `%reg`
to `%%reg` (asm syntax) and a location `(x)` to `off(%[blk])`, the location's
own pair of 64-byte lines in the current iteration's block (at its start, or at
byte 60 for the split tests). Around the test's code the
block loads the thread's registers from their initial values (0 unless the
test sets them; a location name is its address) and stores them afterwards.
`harness.h` is the runtime, as litmus7 does it:

- `-s size` iterations per run, each on fresh locations; `-r runs` runs.
- one thread per CPU, pinned (`pthread_setaffinity_np`, no root) to the CPUs
  of `-p` in order (run_kit.sh: distinct physical cores first), when there
  are at least as many CPUs as threads; the log's `Harness=` line names them.
- every iteration: a sense-reversing barrier, then a common TSC deadline
  (`rdtsc`, as litmus7's `-barrier timebase`; 2048 cycles, `-d`), plus a
  random per-thread delay of 0-255 cycles (`-j`) so that both orders of
  each pair of threads occur.
- the final state of every iteration is counted; the output has litmus7's
  Histogram / Observation / Time lines with the test's names (`1:rax`,
  `1:xmm2`, `[rec]`; 128-bit values in decimal; an address as the location's
  name), which compare.py reads as it reads litmus7's.

Measured here (AMD EPYC, 4 CPUs): build 1 s; quick 5 s; full at a 5-minute
target: calibrated to `-s 5000 -r 1507` (7.5 million iterations per test,
about 10 s each), 298 s in all. compare.py: 0 states that Kraken forbids, 107
of Kraken's 109 allowed states observed (the 2 unseen: CoRR16+movdqa); SB's
relaxed outcome in 23% of iterations (litmus7's timebase gave 25%), R's in 6%. The binaries contain the instructions
(`lock cmpxchg16b 0x0(%r13)`, `lock cmpxchg %rbx,0x80(%r12)`, `movdqa`).

## Back home

    python3 runtime/board/hwval/litmus/home/compare.py results-....tar.gz
