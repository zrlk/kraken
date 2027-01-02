/*
 * Kraken EFI stub, x86-64: the line cap self-test (LINE_CAP_TEST=1,
 * build.sh; with LINE_SELFTEST=1 and 2 CPUs or more), after the line
 * self-test's checks, from its main thread on the BSP with a test thread
 * on CPU 1. One line per row, "line cap: <row>: ok|BAD", info lines, then
 * "line cap: done, failures N", for qemu_smoke.py --line-cap.
 *   many: kLineCapLines lines made at boot with kLineAnyCpuHeld (more than
 *     one CPU's 176 device vectors), each a line with no device; each is
 *     raised once by a self-IPI on its owner (CpuCall) and must be taken
 *     there (its vector's count in its owner's space); the CPUs' used
 *     counts add up to the lines, the keyed one and the other users. The
 *     CPUs past 176 are reported, not tested (the allocator refuses).
 *   leak: one of them moved kLineCapMoves times between CPU 0 and CPU 1
 *     (each move that changed the owner counted, all of them wanted)
 *     (alternate rebinds by the two CPUs): the CPUs' used vectors add up
 *     to the same total after as before, no move kept on its owner for
 *     want of a vector (Cpu::line_moves_full), and the line's vector is
 *     registered on its final owner.
 *   resetup: a line keyed to a test function (LineCreateFor), bound and
 *     unbound (as a teardown does) and set up again kLineCapResetups times
 *     from CPU 1: the same slot every time, the slot count and the CPUs'
 *     used vectors unchanged; a set-up while still bound is refused.
 * LINE_CAP_NEG (each must FAIL): one_cpu, every line on CPU 0 (many:
 * creation refused at the first line past CPU 0's space, named); no_free, a move does not
 * free its old vector (leak: the total grows and moves are kept);
 * no_key, LineCreateFor ignores its key (resetup: a new slot each time,
 * then refused past the census).
 */
#ifndef KRAKEN_EFI_LINE_CAP_SELFTEST_X64_H_
#define KRAKEN_EFI_LINE_CAP_SELFTEST_X64_H_

#include <stdint.h>  // clang's own header

#if defined(KRAKEN_LINE_CAP_TEST) && KRAKEN_LINE_CAP_TEST
constexpr uint64_t kLineCapLines = 300, kLineCapMoves = 1000, kLineCapResetups = 100;
// The lines the test makes (LineTestLines): the many row's and the keyed one.
constexpr uint64_t kLineCapTestLines = kLineCapLines + 1;
// At boot, on the BSP, while it writes every CPU's vector space (after
// SetupPciFunctions, before WakeupAPs).
void LineCapSetup();
// After the line self-test's checks, on its main thread (BSP).
void LineCapRun();
#define KRAKEN_LINE_CAP_SETUP() LineCapSetup();
#define KRAKEN_LINE_CAP_RUN() LineCapRun();
#else
#define KRAKEN_LINE_CAP_SETUP()
#define KRAKEN_LINE_CAP_RUN()
#endif

#endif  // KRAKEN_EFI_LINE_CAP_SELFTEST_X64_H_
