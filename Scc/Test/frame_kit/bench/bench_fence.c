/* bench_fence: the dispatch bench's frame part: what each publish-then-read form costs.
 * TRUSTED TEST CODE, not certified, not made by scc. Freestanding AArch64 Linux, no libc.
 * Usage: bench_fence ROW ITERS   (ROW 0-4; ITERS loop trips, 8 publish+read pairs each)
 * Prints one line: "bf row=R iters=N pairs=P src=cyc|ns total=T per_milli=M ns=NS" and exits 0
 * (2 on a bad argument). per_milli is (T / P) * 1000, in core cycles (src=cyc, perf_event
 * PERF_COUNT_HW_CPU_CYCLES, user only) or in ns (src=ns, CLOCK_MONOTONIC_RAW) when perf is refused.
 * Each pair publishes to this CPU's own line (run) and reads another line (st), as the dispatch path does:
 *   row 0  floor   : str ; ldr                (no ordering: the loop's own cost)
 *   row 1  (i)     : str ; dmb sy ; ldar      (scc today: store + `fence full` + `load acq`)
 *   row 2  (ii)    : str ; dmb ish ; ldar     (the dispatch path's trusted sequence)
 *   row 3  (iii)   : swpal ; ldar             (scc's publish by rmw `xchg`, no DMB)
 *   row 4  (iv)    : stlr ; ldar              (scc's `store rel` + `load acq`, no DMB)
 * Rows 1, 3, 4 use exactly the instructions scc emits for those forms (A64Func.lean :197, :201,
 * :212, :620; checked against scc's output, README). Rows 3/4 are sound forms of that sequence only
 * with LDAR on the read side, never LDAPR. All rows are an UPPER BOUND on the in-path
 * cost: back-to-back on a hot, uncontended line ("best case"). */
typedef unsigned long u64;
typedef unsigned int u32;

static long sys6(long n, long a, long b, long c, long d, long e, long f) {
  register long x8 __asm__("x8") = n, x0 __asm__("x0") = a, x1 __asm__("x1") = b,
      x2 __asm__("x2") = c, x3 __asm__("x3") = d, x4 __asm__("x4") = e, x5 __asm__("x5") = f;
  __asm__ volatile("svc #0" : "+r"(x0) : "r"(x8), "r"(x1), "r"(x2), "r"(x3), "r"(x4), "r"(x5) : "memory");
  return x0;
}
enum { kRead = 63, kWrite = 64, kExit = 93, kClock = 113, kPerfOpen = 241, kClose = 57 };

static void out(const char* s) { u64 n = 0; while (s[n]) ++n; sys6(kWrite, 1, (long)s, n, 0, 0, 0); }
static char* utoa(char* p, u64 v) {
  char t[24]; int n = 0;
  do { t[n++] = (char)('0' + v % 10); v /= 10; } while (v);
  while (n) *p++ = t[--n];
  return p;
}
static char* cat(char* p, const char* s) { while (*s) *p++ = *s++; return p; }
static u64 atou(const char* s, int* ok) {
  u64 v = 0; *ok = *s != 0;
  for (; *s; ++s) { if (*s < '0' || *s > '9') { *ok = 0; return 0; } v = v * 10 + (u64)(*s - '0'); }
  return v;
}
static u64 now_ns(void) {
  struct { long s, ns; } ts;
  sys6(kClock, 4 /* CLOCK_MONOTONIC_RAW */, (long)&ts, 0, 0, 0, 0);
  return (u64)ts.s * 1000000000ul + (u64)ts.ns;
}

/* perf_event_attr, PERF_ATTR_SIZE_VER0 (64 bytes). */
struct attr { u32 type, size; u64 config, period, sample_type, read_format, flags; u32 wakeup, bp_type; u64 config1; };
static long perf_open(void) {
  struct attr a;
  char* z = (char*)&a; for (u64 i = 0; i < sizeof a; ++i) z[i] = 0;
  a.type = 0; /* PERF_TYPE_HARDWARE */ a.size = sizeof a; a.config = 0; /* CPU_CYCLES */
  a.flags = (1ul << 5) | (1ul << 6); /* exclude_kernel, exclude_hv; enabled at once */
  return sys6(kPerfOpen, (long)&a, 0 /* this thread */, -1 /* any cpu */, -1, 0, 0);
}
static u64 perf_read(long fd) { u64 v = 0; sys6(kRead, fd, (long)&v, 8, 0, 0, 0); return v; }

static volatile u64 run_line[16] __attribute__((aligned(128)));
static volatile u64 st_line[16] __attribute__((aligned(128)));

#define REP8(x) x x x x x x x x
#define LOOP(body)                                                                  \
  for (u64 i = 0; i < n; ++i) {                                                     \
    u64 r;                                                                          \
    REP8(__asm__ volatile(body : "=&r"(r) : "r"(pr), "r"(ps), "r"(i) : "memory");)  \
  }
static void row(int k, u64 n) {
  volatile u64* pr = run_line; volatile u64* ps = st_line;
  switch (k) {
    case 0: LOOP("str %3, [%1]\n\tldr %0, [%2]") break;
    case 1: LOOP("str %3, [%1]\n\tdmb sy\n\tldar %0, [%2]") break;
    case 2: LOOP("str %3, [%1]\n\tdmb ish\n\tldar %0, [%2]") break;
    case 3: LOOP("swpal %3, %0, [%1]\n\tldar %0, [%2]") break;
    case 4: LOOP("stlr %3, [%1]\n\tldar %0, [%2]") break;
  }
}

void _start_c(long* sp) {
  long argc = sp[0]; char** argv = (char**)(sp + 1);
  int ok1 = 0, ok2 = 0;
  u64 k = argc == 3 ? atou(argv[1], &ok1) : 0, n = argc == 3 ? atou(argv[2], &ok2) : 0;
  if (!ok1 || !ok2 || k > 4 || n == 0) { out("usage: bench_fence ROW(0-4) ITERS\n"); sys6(kExit, 2, 0, 0, 0, 0, 0); }
  row((int)k, n / 16 + 1);  /* warm the lines and the branch predictor */
  long fd = perf_open();
  u64 c0 = fd >= 0 ? perf_read(fd) : 0, t0 = now_ns();
  row((int)k, n);
  u64 t1 = now_ns(), c1 = fd >= 0 ? perf_read(fd) : 0;
  if (fd >= 0) sys6(kClose, fd, 0, 0, 0, 0, 0);
  int cyc = fd >= 0 && c1 > c0;
  u64 pairs = n * 8, total = cyc ? c1 - c0 : t1 - t0;
  char b[256]; char* p = b;
  p = cat(p, "bf row="); p = utoa(p, k); p = cat(p, " iters="); p = utoa(p, n);
  p = cat(p, " pairs="); p = utoa(p, pairs); p = cat(p, cyc ? " src=cyc" : " src=ns");
  p = cat(p, " total="); p = utoa(p, total); p = cat(p, " per_milli="); p = utoa(p, total * 1000 / pairs);
  p = cat(p, " ns="); p = utoa(p, t1 - t0); p = cat(p, "\n"); *p = 0;
  out(b);
  sys6(kExit, 0, 0, 0, 0, 0, 0);
}
__asm__(".globl _start\n_start:\n  mov x0, sp\n  bl _start_c\n  brk #0\n");
