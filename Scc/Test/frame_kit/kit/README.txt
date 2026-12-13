Frame G1 kit v2 (scc test programs, native AArch64). No sudo, no network.
Quick run: about 35-45 minutes. Full run (--full): about 2.5-3.5 hours.

1. Copy frame_g1_kit_v2.tar.gz to the frame (USB stick, or scp from your side).
2. tar xzf frame_g1_kit_v2.tar.gz && cd frame_g1_kit_v2
3. sha256sum -c --quiet MANIFEST.sha256      (prints nothing if every file is intact)
4. Plug in power, close other heavy programs, and leave the machine alone while it runs.
5. ./frame_run.sh                             (or: ./frame_run.sh --full)
6. Send back the frame_g1_<host>_<time>.log file, and frame_g1_fail_<time>.tar.gz if it exists.
   The line just above the log's last line is RESULT; the last line is the log's checksum.

The script reads the core types from /proc/cpuinfo (Cortex-A520 0xd80, A720 0xd81, X4 0xd82),
runs every program on each core type separately and in mixed groups, and judges whether any
failure matches the known Cortex-A520 CAS erratum (3685825) or is something else.

New in v2: the storm programs (pure garbage, a live fraction, records shared between threads,
large arrays, and many threads per CPU) run on each core type. Each run checks its own data
and counts its memory exactly; the log gets a short "sr:" summary per case for us to read.

RESULT is one of CLEAN, HE4-PATTERN, HE4-POSSIBLE, OURS-OR-MODEL or MIXED; the log explains
each one in the line above it. If RESULT ends with "(CHECKS-NOT-FIRING n)", then n of the
deliberately broken programs (the mutants, which must fail) did not fail on this machine.
That means some checks did not work here, so a CLEAN result is not reliable: please send
the log either way.

Optional, after frame_run.sh (about 5 minutes): ./bench_run.sh
It times the dispatch-path fence options (one CPU per core type, 5 interleaved runs of rows 0-4):
  row 0 floor  str;ldr             row 1 (i)   str; dmb sy; ldar      row 2 (ii) str; dmb ish; ldar
  row 3 (iii)  swpal; ldar         row 4 (iv)  stlr; ldar
Each figure is per thousand store/load pairs on one hot line, so it is the best case (no contention)
and an upper bound on what the fence adds to a dispatch. The loads are LDAR, never LDAPR (the
store-to-load ordering argument needs LDAR). Cycles come from the perf cycle counter; if the
kernel refuses it, the log says src=ns and gives nanoseconds instead. src=cyc needs
perf_event_paranoid at 2 or lower (cat /proc/sys/kernel/perf_event_paranoid; the log records it):
please note whether your sum: lines say src=cyc or src=ns. Each timed run is 20000000 loop trips
(160 million pairs); the two counter reads and two clock reads around it cost well under 0.1 %.
Send back the bench_fence_<host>_<time>.log file too; its last line is its checksum.
