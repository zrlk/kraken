/* Memory-interference process for the second-pass kit: ./stressor SECONDS [MBYTES]
 * Walks a buffer much larger than the caches (default 64 MiB), one cache line at a time,
 * reading and writing every line, and in between hammers a few lines with atomic
 * read-modify-writes, so that the CPUs running litmus tests see cache evictions, memory
 * and interconnect traffic. It touches no memory of the tests (it is a separate process).
 * Stops after SECONDS (or when killed). Prints the number of passes at the end. */
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <time.h>

static double now(void) {
  struct timespec t;
  clock_gettime(CLOCK_MONOTONIC, &t);
  return t.tv_sec + t.tv_nsec * 1e-9;
}

int main(int argc, char **argv) {
  double secs = argc > 1 ? atof(argv[1]) : 60;
  size_t mb = argc > 2 ? (size_t)atol(argv[2]) : 64;
  size_t n = mb * 1024 * 1024 / sizeof(uint64_t);
  volatile uint64_t *buf = malloc(n * sizeof(uint64_t));
  static volatile uint64_t hot[64 * 8] __attribute__((aligned(64)));
  if (!buf) { perror("malloc"); return 1; }
  for (size_t i = 0; i < n; i++) buf[i] = i;
  double end = now() + secs;
  unsigned long passes = 0;
  uint64_t x = 88172645463325252ull;
  while (now() < end) {
    for (size_t i = 0; i < n; i += 8) {  /* one 64-byte line per step */
      buf[i] += 1;
      if ((i & 4095) == 0) {
        x ^= x << 13; x ^= x >> 7; x ^= x << 17;
        __atomic_fetch_add(&hot[(x & 7) * 8], 1, __ATOMIC_SEQ_CST);
      }
    }
    passes++;
  }
  printf("stressor: %lu passes over %zu MiB in %.0f s\n", passes, mb, secs);
  return 0;
}
