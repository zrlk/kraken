/* CAS-counter stress: does every successful compare-and-swap write?
 *
 *   ./casstress MODE VARIANT CPU0 CPU1 SECONDS
 *
 * One 64-byte line holds a counter (word 0; a CASP variant uses words 0 and 1) and a
 * neighbour word (word 4). Threads increment the counter with a CAS retry loop: read the
 * counter, CAS old -> old+1, and count a success when the CAS returns the expected value.
 * At the end the counter must equal the number of successful CASes: a successful CAS that
 * did not write shows as a shortfall (Kraken, like the architecture, forbids it).
 *   MODE contend    both CPUs increment the counter
 *        linefill   CPU0 increments; CPU1 stores to the neighbour word of the same line and
 *                   cleans and invalidates the line (DC CIVAC / CLFLUSH) in a loop, so that
 *                   CPU0's CASes meet linefills of that line
 *        self       CPU0 alone increments and cleans and invalidates the line before every
 *                   CAS (CPU1 is ignored)
 *   VARIANT  AArch64: casal, cas (no acquire/release), caspal, casp (16-byte pair: both
 *            words incremented); x86-64: cmpxchg (lock cmpxchg), cmpxchg16b
 * Prints one line:
 *   KIT-CAS mode=M variant=V cpus=A,B seconds=S successes=N counter=C failures=F flush=yes|no result=OK|LOST
 * (counter=LO/HI for a pair variant; result=LOST when the counter is short of the successes;
 * failures = CASes that failed, a measure of contention). Exit status 0, or 2 on bad usage. */
#define _GNU_SOURCE
#include <pthread.h>
#include <sched.h>
#include <setjmp.h>
#include <signal.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

static struct { volatile uint64_t w[8]; } line __attribute__((aligned(64)));
static volatile int go, stop;
static int flush_ok = 1;
static int variant;  /* 0 casal/cmpxchg, 1 cas, 2 caspal/cmpxchg16b, 3 casp */

#if defined(__aarch64__)
static const char *names[] = {"casal", "cas", "caspal", "casp"};
static inline uint64_t cas1(volatile uint64_t *p, uint64_t exp, uint64_t nw, int acqrel) {
  if (acqrel) asm volatile("casal %0, %2, [%1]" : "+r"(exp) : "r"(p), "r"(nw) : "memory");
  else asm volatile("cas %0, %2, [%1]" : "+r"(exp) : "r"(p), "r"(nw) : "memory");
  return exp;
}
/* -> 1 if the pair at p was (e0,e1) (and is now (n0,n1)); o0, o1 receive the old pair */
static inline int cas2(volatile uint64_t *p, uint64_t e0, uint64_t e1, uint64_t n0, uint64_t n1,
                       uint64_t *o0, uint64_t *o1, int acqrel) {
  register uint64_t s0 asm("x0") = e0;
  register uint64_t s1 asm("x1") = e1;
  register uint64_t t0 asm("x2") = n0;
  register uint64_t t1 asm("x3") = n1;
  if (acqrel) asm volatile("caspal x0, x1, x2, x3, [%4]" : "+r"(s0), "+r"(s1) : "r"(t0), "r"(t1), "r"(p) : "memory");
  else asm volatile("casp x0, x1, x2, x3, [%4]" : "+r"(s0), "+r"(s1) : "r"(t0), "r"(t1), "r"(p) : "memory");
  *o0 = s0; *o1 = s1;
  return s0 == e0 && s1 == e1;
}
static inline void flush(volatile void *p) { asm volatile("dc civac, %0" : : "r"(p) : "memory"); }
#elif defined(__x86_64__)
static const char *names[] = {"cmpxchg", "", "cmpxchg16b", ""};
static inline uint64_t cas1(volatile uint64_t *p, uint64_t exp, uint64_t nw, int acqrel) {
  (void)acqrel;
  asm volatile("lock cmpxchgq %2, %1" : "+a"(exp), "+m"(*p) : "r"(nw) : "memory", "cc");
  return exp;
}
static inline int cas2(volatile uint64_t *p, uint64_t e0, uint64_t e1, uint64_t n0, uint64_t n1,
                       uint64_t *o0, uint64_t *o1, int acqrel) {
  (void)acqrel;
  uint64_t lo = e0, hi = e1;
  unsigned char ok;
  asm volatile("lock cmpxchg16b %1; sete %0" : "=q"(ok), "+m"(*(volatile __int128 *)p), "+a"(lo), "+d"(hi)
               : "b"(n0), "c"(n1) : "memory", "cc");
  *o0 = lo; *o1 = hi;
  return ok;
}
static inline void flush(volatile void *p) { asm volatile("clflush (%0)" : : "r"(p) : "memory"); }
#else
#error "AArch64 or x86-64 only"
#endif

static sigjmp_buf probe_env;
static void on_sigill(int s) { (void)s; siglongjmp(probe_env, 1); }

static void pin(int cpu) {
  cpu_set_t s;
  CPU_ZERO(&s);
  CPU_SET(cpu, &s);
  if (sched_setaffinity(0, sizeof s, &s) != 0) { perror("sched_setaffinity"); exit(3); }
}

typedef struct { int cpu, incr, selfflush; uint64_t succ, fail, fills; } arg_t;

static void *incr(void *v) {
  arg_t *a = v;
  pin(a->cpu);
  while (!go) ;
  int pair = variant >= 2, acqrel = variant == 0 || variant == 2;
  uint64_t o0 = line.w[0], o1 = line.w[1];
  while (!stop) {
    if (a->selfflush && flush_ok) flush(&line.w[0]);
    if (pair) {
      uint64_t r0, r1;
      if (cas2(line.w, o0, o1, o0 + 1, o1 + 1, &r0, &r1, acqrel)) { a->succ++; o0++; o1++; }
      else { a->fail++; o0 = r0; o1 = r1; }
    } else {
      uint64_t r = cas1(&line.w[0], o0, o0 + 1, acqrel);
      if (r == o0) { a->succ++; o0++; }
      else { a->fail++; o0 = r; }
    }
  }
  return NULL;
}

static void *filler(void *v) {
  arg_t *a = v;
  pin(a->cpu);
  while (!go) ;
  while (!stop) {
    line.w[4]++;
    if (flush_ok) flush(&line.w[0]);
    a->fills++;
  }
  return NULL;
}

int main(int argc, char **argv) {
  if (argc != 6) { fprintf(stderr, "usage: %s contend|linefill|self VARIANT CPU0 CPU1 SECONDS\n", argv[0]); return 2; }
  const char *mode = argv[1];
  variant = -1;
  for (int i = 0; i < 4; i++) if (names[i][0] && strcmp(argv[2], names[i]) == 0) variant = i;
  if (variant < 0) { fprintf(stderr, "casstress: unknown variant %s\n", argv[2]); return 2; }
  int c0 = atoi(argv[3]), c1 = atoi(argv[4]);
  double secs = atof(argv[5]);
  int m = strcmp(mode, "contend") == 0 ? 0 : strcmp(mode, "linefill") == 0 ? 1 : strcmp(mode, "self") == 0 ? 2 : -1;
  if (m < 0) { fprintf(stderr, "casstress: unknown mode %s\n", mode); return 2; }
  /* is cache maintenance allowed at EL0? (Linux sets SCTLR_EL1.UCI; CLFLUSH always is) */
  signal(SIGILL, on_sigill);
  signal(SIGSEGV, on_sigill);
  if (sigsetjmp(probe_env, 1) == 0) flush(&line.w[0]); else flush_ok = 0;
  signal(SIGILL, SIG_DFL);
  signal(SIGSEGV, SIG_DFL);
  arg_t a0 = {c0, 1, m == 2, 0, 0, 0}, a1 = {c1, m == 0, 0, 0, 0, 0};
  pthread_t t0, t1;
  pthread_create(&t0, NULL, incr, &a0);
  if (m == 0) pthread_create(&t1, NULL, incr, &a1);
  if (m == 1) pthread_create(&t1, NULL, filler, &a1);
  struct timespec ts = {(time_t)secs, (long)((secs - (time_t)secs) * 1e9)};
  usleep(1000);
  go = 1;
  nanosleep(&ts, NULL);
  stop = 1;
  pthread_join(t0, NULL);
  if (m != 2) pthread_join(t1, NULL);
  uint64_t succ = a0.succ + (m == 0 ? a1.succ : 0), fail = a0.fail + (m == 0 ? a1.fail : 0);
  int lost;
  char cnt[64];
  if (variant >= 2) {
    lost = line.w[0] != succ || line.w[1] != succ;
    snprintf(cnt, sizeof cnt, "%llu/%llu", (unsigned long long)line.w[0], (unsigned long long)line.w[1]);
  } else {
    lost = line.w[0] != succ;
    snprintf(cnt, sizeof cnt, "%llu", (unsigned long long)line.w[0]);
  }
  printf("KIT-CAS mode=%s variant=%s cpus=%d,%d seconds=%g successes=%llu counter=%s failures=%llu fills=%llu flush=%s result=%s\n",
         mode, names[variant], c0, m == 2 ? c0 : c1, secs, (unsigned long long)succ, cnt, (unsigned long long)fail,
         (unsigned long long)a1.fills, flush_ok ? "yes" : "no", lost ? "LOST" : "OK");
  return 0;
}
