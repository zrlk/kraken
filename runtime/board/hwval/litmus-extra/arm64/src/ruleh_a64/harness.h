/* Runtime of the x86-64 litmus harness for the tests litmus7 7.58 cannot parse
   (lock cmpxchg, cmpxchg16b, movdqa). Each generated test defines the test
   tables and the thread bodies (the test's instructions verbatim, in one asm
   block per thread) and includes this file.

   One run: every slot i < size holds a fresh copy of the test's locations (each
   location at the start of its own pair of 64-byte lines, or at loc_off for the
   split-access tests, which straddle the line boundary); the threads, pinned one per CPU, go
   through the slots together: a sense-reversing barrier, then a common TSC
   deadline (rdtsc, user mode) plus a small random per-thread delay, then the
   thread's code. After the run the final states of all slots are counted.
   Output: litmus7's format (Histogram, Observation, Time), with the test's
   register and location names, so tools/hwval/litmus/compare.py reads it.

   Usage: ./T.exe [-s size] [-r runs] [-p cpu,cpu,...] [-a n] [-q] [-j jitter-cycles] [-d delay-cycles]
   -p: the CPUs for threads 0, 1, ... (run_kit.sh gives distinct physical cores first);
   without it, the first CPUs of the process's affinity mask. -a is accepted and ignored
   (one instance at a time). Threads are not pinned if there are fewer CPUs than threads. */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE
#endif
#include <pthread.h>
#include <sched.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>
#include <unistd.h>

#define LINE 64
/* each location gets two lines (so a split location fits), at loc_off[l] in the first */
#ifndef LOCSTRIDE
#define LOCSTRIDE 128
#endif
/* the block's alignment (4096 for the page-crossing tests) */
#ifndef BLKALIGN
#define BLKALIGN LINE
#endif
typedef unsigned __int128 u128;

#if defined(__x86_64__)
#define HARNESS_NAME "kraken-x86-extra"
static inline uint64_t rdtsc(void) {
  uint32_t a, d;
  __asm__ __volatile__("rdtsc" : "=a"(a), "=d"(d));
  return ((uint64_t)d << 32) | a;
}
static inline void cpu_relax(void) { __builtin_ia32_pause(); }
#define DEFAULT_DELAY 2048   /* TSC cycles */
#define DEFAULT_JITTER 256   /* TSC cycles, added to the deadline */
#elif defined(__aarch64__)
/* AArch64: the generic timer's virtual count (cntvct_el0, readable at EL0 on
   Linux) is the common deadline; it ticks slowly (often 1-100 MHz), so the
   per-thread random delay is a spin of 0..jitter-1 iterations after it. */
#define HARNESS_NAME "kraken-a64-extra"
static inline uint64_t rdtsc(void) {
  uint64_t v;
  __asm__ __volatile__("isb\n\tmrs %0, cntvct_el0" : "=r"(v) :: "memory");
  return v;
}
static inline uint64_t cntfrq(void) {
  uint64_t v;
  __asm__ __volatile__("mrs %0, cntfrq_el0" : "=r"(v));
  return v;
}
static inline void cpu_relax(void) { __asm__ __volatile__("yield" ::: "memory"); }
#define DEFAULT_DELAY 0      /* 0: about 2 us of counter ticks, from cntfrq_el0 */
#define DEFAULT_JITTER 256   /* spin iterations after the deadline */
#else
#error "harness.h: x86-64 or AArch64 only"
#endif

/* --- provided by the test --- */
/* NTHREADS, NLOCS, NREGS[t], loc_name[], loc_size[] (bytes of one element),
   loc_count[], loc_init[] (value or -1-locindex for an address),
   reg tables, observables; see gen_extra.py */

typedef struct {
  volatile int count;
  volatile int sense;
  int n;
} kbarrier_t;

static void kbarrier_wait(kbarrier_t *b, int *local_sense) {
  int s = !*local_sense;
  *local_sense = s;
  if (__atomic_add_fetch(&b->count, 1, __ATOMIC_ACQ_REL) == b->n) {
    b->count = 0;
    __atomic_store_n(&b->sense, s, __ATOMIC_RELEASE);
  } else {
    while (__atomic_load_n(&b->sense, __ATOMIC_ACQUIRE) != s) cpu_relax();
  }
}

typedef struct {
  int size;
  unsigned char *mem;   /* size * BLK bytes, 64-aligned */
  unsigned char *io[NTHREADS]; /* per thread: size * IOSZ bytes, 16-aligned */
  kbarrier_t bar;
  volatile uint64_t tb;
  uint64_t delay, jitter;
  int cpu[NTHREADS];
  uint64_t seed;
} ctx_t;

typedef struct { ctx_t *c; int t; } targ_t;

/* defined by the test, after this file */
static void run_thread(int t, unsigned char *io, unsigned char *blk);
static void init_regs(int t, u128 *io, uint64_t (*addr)(ctx_t *, int, int), ctx_t *c, int i);
static void read_obs(u128 *v, ctx_t *c, int i);
static int cond_holds(const u128 *v);

/* a location's address in a final state: SYM(l), so that states of different
   slots compare equal and print as the location's name */
#define SYM(l) ((((u128)0xfeedfacecafe0000ull) << 64) | (u128)(l))

static void *thread_main(void *p) {
  targ_t *a = (targ_t *)p;
  ctx_t *c = a->c;
  int t = a->t, ls = 0;
  if (c->cpu[t] >= 0) {
    cpu_set_t set;
    CPU_ZERO(&set);
    CPU_SET(c->cpu[t], &set);
    pthread_setaffinity_np(pthread_self(), sizeof set, &set);
  }
  uint64_t x = c->seed ^ (0x9e3779b97f4a7c15ull * (uint64_t)(t + 1));
  for (int i = 0; i < c->size; i++) {
    if (t == 0) c->tb = rdtsc();
    kbarrier_wait(&c->bar, &ls);
    x ^= x << 13; x ^= x >> 7; x ^= x << 17;
#if defined(__x86_64__)
    uint64_t go = c->tb + c->delay + (c->jitter ? x % c->jitter : 0);
    while (rdtsc() < go) ;
#else
    uint64_t go = c->tb + c->delay;
    while (rdtsc() < go) ;
    for (volatile uint64_t k = c->jitter ? x % c->jitter : 0; k; k--) ;
#endif
    run_thread(t, c->io[t] + (size_t)i * IOSZ, c->mem + (size_t)i * BLK);
  }
  return NULL;
}

static uint64_t loc_addr(ctx_t *c, int i, int l) {
  return (uint64_t)(__UINTPTR_TYPE__)(c->mem + (size_t)i * BLK + (size_t)l * LOCSTRIDE + loc_off[l]);
}

#include <signal.h>
/* SIGBUS: on x86-64 a split lock stopped by the kernel (split_lock_detect=fatal); on
   AArch64 an alignment fault (an unaligned exclusive or atomic, or one that crosses a
   16-byte block even with FEAT_LSE2). The test stops: compare.py records the outcome. */
static void on_sigbus(int sig) {
  static const char msg[] = "\nHarness: SIGBUS (x86-64: split_lock_detect stopped a split lock; AArch64: an alignment fault)\n";
  (void)sig;
  if (write(1, msg, sizeof msg - 1) < 0) { }
  _exit(77);
}

/* a value as the test names it: a location name if it is a location's address */
static void show_value(char *buf, u128 v, int bytes) {
  if ((v >> 64) == (SYM(0) >> 64) && (uint64_t)v < NLOCS) { strcpy(buf, loc_name[(int)(uint64_t)v]); return; }
  if (bytes == 4) v &= 0xffffffffu;
  char tmp[48]; int n = 0;
  if (v == 0) tmp[n++] = '0';
  while (v) { tmp[n++] = '0' + (int)(v % 10); v /= 10; }
  for (int k = 0; k < n; k++) buf[k] = tmp[n - 1 - k];
  buf[n] = 0;
}

typedef struct { u128 v[NOBS]; uint64_t count; } state_t;

static int cmp_state(const void *a, const void *b) {
  const state_t *x = a, *y = b;
  for (int k = 0; k < NOBS; k++)
    if (x->v[k] != y->v[k]) return x->v[k] < y->v[k] ? -1 : 1;
  return 0;
}

int main(int argc, char **argv) {
  int size = 5000, runs = 200;
  uint64_t delay = DEFAULT_DELAY, jitter = DEFAULT_JITTER;
  int plist[1024], np = 0;
  for (int k = 1; k < argc; k++) {
    if (!strcmp(argv[k], "-p") && k + 1 < argc) {
      np = 0;
      for (char *q = argv[++k]; *q && np < 1024; ) {
        plist[np++] = (int)strtol(q, &q, 10);
        while (*q == ',' || *q == ' ') q++;
      }
      continue;
    }
    if (!strcmp(argv[k], "-a") && k + 1 < argc) { k++; continue; }
    if (!strcmp(argv[k], "-s") && k + 1 < argc) size = atoi(argv[++k]);
    else if (!strcmp(argv[k], "-r") && k + 1 < argc) runs = atoi(argv[++k]);
    else if (!strcmp(argv[k], "-d") && k + 1 < argc) delay = strtoull(argv[++k], 0, 0);
    else if (!strcmp(argv[k], "-j") && k + 1 < argc) jitter = strtoull(argv[++k], 0, 0);
    else if (!strcmp(argv[k], "-q")) { /* quiet: the output is always the same */ }
  }
  if (size < 1) size = 1;
  if (runs < 1) runs = 1;
#ifdef SIZE_CAP
  /* split locks are slow (the kernel may also delay each one): a small count */
  if (size > SIZE_CAP) size = SIZE_CAP;
  if (runs > RUNS_CAP) runs = RUNS_CAP;
#endif
  signal(SIGBUS, on_sigbus);
  struct timespec t0, t1;
  clock_gettime(CLOCK_MONOTONIC, &t0);
  static ctx_t c;
#if defined(__aarch64__)
  if (delay == 0) { delay = cntfrq() / 500000; if (delay < 2) delay = 2; }
#endif
  c.size = size; c.delay = delay; c.jitter = jitter;
  c.seed = (uint64_t)t0.tv_nsec * 0x2545F4914F6CDD1Dull + 1;
  if (posix_memalign((void **)&c.mem, BLKALIGN, (size_t)size * BLK)) return 2;
  for (int t = 0; t < NTHREADS; t++)
    if (posix_memalign((void **)&c.io[t], LINE, (size_t)size * IOSZ)) return 2;
  long ncpu = sysconf(_SC_NPROCESSORS_ONLN);
  cpu_set_t avail;
  int cpus[1024], nc = 0;
  if (sched_getaffinity(0, sizeof avail, &avail) == 0)
    for (int k = 0; k < CPU_SETSIZE && nc < 1024; k++) if (CPU_ISSET(k, &avail)) cpus[nc++] = k;
  for (int t = 0; t < NTHREADS; t++)
    c.cpu[t] = np >= NTHREADS ? plist[t] : (np == 0 && nc >= NTHREADS ? cpus[t] : -1);
  (void)ncpu;
  size_t cap = 1024, nst = 0;
  state_t *st = calloc(cap, sizeof *st);
  state_t cur;
  uint64_t pos = 0, neg = 0;
  for (int r = 0; r < runs; r++) {
    for (int i = 0; i < size; i++) {
      unsigned char *b = c.mem + (size_t)i * BLK;
      memset(b, 0, BLK);
      for (int l = 0; l < NLOCS; l++) {
        unsigned char *lp = b + l * LOCSTRIDE + loc_off[l];
        if (loc_init[l] < 0) { uint64_t a = loc_addr(&c, i, (int)(-1 - loc_init[l])); memcpy(lp, &a, 8); }
        else if (loc_init[l] > 0) { uint64_t v = (uint64_t)loc_init[l]; memcpy(lp, &v, loc_size[l] < 8 ? loc_size[l] : 8); }
      }
      for (int t = 0; t < NTHREADS; t++) init_regs(t, (u128 *)(c.io[t] + (size_t)i * IOSZ), loc_addr, &c, i);
    }
    c.bar.count = 0; c.bar.sense = 0; c.bar.n = NTHREADS;
    c.seed = c.seed * 6364136223846793005ull + 1442695040888963407ull;
    pthread_t th[NTHREADS];
    targ_t ta[NTHREADS];
    for (int t = 0; t < NTHREADS; t++) {
      ta[t].c = &c; ta[t].t = t;
      if (pthread_create(&th[t], NULL, thread_main, &ta[t])) { perror("pthread_create"); return 2; }
    }
    for (int t = 0; t < NTHREADS; t++) pthread_join(th[t], NULL);
    for (int i = 0; i < size; i++) {
      read_obs(cur.v, &c, i);
      for (int o = 0; o < NOBS; o++)
        if (obs_bytes[o] >= 8 && (cur.v[o] >> 64) == 0)
          for (int l = 0; l < NLOCS; l++)
            if ((uint64_t)cur.v[o] == loc_addr(&c, i, l)) { cur.v[o] = SYM(l); break; }
      if (cond_holds(cur.v)) pos++; else neg++;
      size_t k;
      for (k = 0; k < nst; k++) if (!cmp_state(&st[k], &cur)) break;
      if (k == nst) {
        if (nst == cap) { cap *= 2; st = realloc(st, cap * sizeof *st); }
        st[nst] = cur; st[nst].count = 0; nst++;
      }
      st[k].count++;
    }
  }
  clock_gettime(CLOCK_MONOTONIC, &t1);
  qsort(st, nst, sizeof *st, cmp_state);
  printf("Test %s Allowed\n", TEST_NAME);
  printf("Histogram (%zu states)\n", nst);
  char buf[64];
  for (size_t k = 0; k < nst; k++) {
    int show = cond_holds(st[k].v);
    printf("%-6llu%c>", (unsigned long long)st[k].count, show ? '*' : ':');
    for (int o = 0; o < NOBS; o++) {
      show_value(buf, st[k].v[o], obs_bytes[o]);
      printf("%s=%s; ", obs_name[o], buf);
    }
    printf("\n");
  }
  printf("%s\n\nWitnesses\nPositive: %llu, Negative: %llu\n", pos ? "Ok" : "No",
         (unsigned long long)pos, (unsigned long long)neg);
  printf("Condition %s is %svalidated\n", COND_TEXT, pos ? "" : "NOT ");
  printf("Harness=" HARNESS_NAME " size=%d runs=%d delay=%llu jitter=%llu cpus=", size, runs,
         (unsigned long long)delay, (unsigned long long)jitter);
  for (int t = 0; t < NTHREADS; t++) printf("%s%d", t ? "," : "", c.cpu[t]);
  printf("%s\n", c.cpu[0] >= 0 ? "" : " (not pinned)");
  printf("Observation %s %s %llu %llu\n", TEST_NAME, pos == 0 ? "Never" : (neg == 0 ? "Always" : "Sometimes"),
         (unsigned long long)pos, (unsigned long long)neg);
  printf("Time %s %.2f\n", TEST_NAME, (t1.tv_sec - t0.tv_sec) + (t1.tv_nsec - t0.tv_nsec) / 1e9);
  return 0;
}
