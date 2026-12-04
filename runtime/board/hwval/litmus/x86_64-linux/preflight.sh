#!/bin/sh
# Checks that this machine has what the kit needs; prints what is missing.
# Usage: ./preflight.sh        (exit status 0: ready, 1: something required is missing)
cd "$(dirname "$0")" || exit 1
KIT=$(cat KIT)
missing=0
need() { if command -v "$1" >/dev/null 2>&1; then echo "ok       $1: $(command -v "$1")"; else echo "MISSING  $1 (required)"; missing=1; fi; }
want() { if command -v "$1" >/dev/null 2>&1; then echo "ok       $1: $(command -v "$1")"; else echo "absent   $1 (optional: $2)"; fi; }
for c in sh gcc make awk sed tar gzip date uname cat ls mkdir rm wc sort head tail tr; do need "$c"; done
want lscpu "machine record"
want timeout "per-test watchdog"
want nproc "core count (getconf is used otherwise)"
tmp=${TMPDIR:-/tmp}/litmus-preflight.$$
mkdir -p "$tmp" || { echo "MISSING  a writable TMPDIR"; exit 1; }
trap 'rm -rf "$tmp"' EXIT
case "$KIT" in
x86_64-linux*|n200*)
  cat > "$tmp/t.c" << 'EOC'
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
static void *f(void *p) { return p; }
int main(void) {
  pthread_t t; unsigned a, d; uint32_t x = 0, y = 1;
  pthread_create(&t, NULL, f, NULL); pthread_join(t, NULL);
  asm volatile("rdtsc" : "=a"(a), "=d"(d));
  asm volatile("xchgl %0,%1" : "+r"(y), "+m"(x) :: "memory");
  asm volatile("mfence; movnti %1,%0; sfence" : "=m"(x) : "r"(y) : "memory");
  printf("%u\n", x + (a | d) * 0);
  return 0;
}
EOC
  CFLAGS="-D_GNU_SOURCE -Wall -std=gnu99 -fomit-frame-pointer -O2 -pthread"
  ;;
arm64*)
  cat > "$tmp/t.c" << 'EOC'
#include <pthread.h>
#include <stdint.h>
#include <stdio.h>
static void *f(void *p) { return p; }
int main(void) {
  pthread_t t; uint64_t x[2] __attribute__((aligned(16))) = {0, 0}, a = 0, b = 1, c, d;
  pthread_create(&t, NULL, f, NULL); pthread_join(t, NULL);
  asm volatile("casal %0,%2,[%3]\n\tswpal %2,%1,[%3]\n\tldaddal %2,%1,[%3]\n\t"
               "ldapr %1,[%3]\n\tldapur %1,[%3]\n\tstlr %2,[%3]\n\tldar %1,[%3]\n\t"
               "stp %0,%2,[%3]\n\tldp %0,%1,[%3]\n\tdmb ish"
               : "+r"(a), "=&r"(c) : "r"(b), "r"(x) : "memory");
  d = a + c;
  printf("%llu\n", (unsigned long long)d);
  return 0;
}
EOC
  CFLAGS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -pthread"
  ;;
esac
if command -v gcc >/dev/null 2>&1; then
  if gcc $CFLAGS -o "$tmp/t" "$tmp/t.c" > "$tmp/cc.log" 2>&1; then
    echo "ok       gcc compiles and links a pthread program with the kit's flags ($CFLAGS)"
    if "$tmp/t" > /dev/null 2>&1; then echo "ok       the test program runs"; else echo "MISSING  the test program does not run (illegal instruction?)"; missing=1; fi
  else
    echo "MISSING  gcc cannot build the test program with: $CFLAGS"; sed 's/^/         /' "$tmp/cc.log" | head -20; missing=1
  fi
fi
if [ "${KIT%%-*}" = arm64 ]; then
  feats=$(awk -F: '/^Features/ {print $2; exit}' /proc/cpuinfo)
  for f in atomics lrcpc ilrcpc uscat; do
    case " $feats " in *" $f "*) echo "ok       cpu feature $f";; *) echo "WARNING  cpu feature $f not in /proc/cpuinfo (atomics=LSE, lrcpc=LDAPR, ilrcpc=LDAPUR, uscat=LSE2)";; esac
  done
fi
case "$KIT" in
x86_64-linux*|n200*)
  fl=" $(awk -F: '/^flags/ {print $2; exit}' /proc/cpuinfo) "
  has() { case "$fl" in *" $1 "*) return 0;; *) return 1;; esac; }
  if has sse2; then echo "ok       cpu flag sse2 (movnti, mfence, movdqa)"; else echo "MISSING  cpu flag sse2: the tests cannot run"; missing=1; fi
  for f in constant_tsc nonstop_tsc; do
    if has $f; then echo "ok       cpu flag $f (TSC barrier)"; else echo "WARNING  cpu flag $f absent: the TSC barrier lines threads up less well (results stay valid)"; fi
  done
  case "$KIT" in *extra*)
    if has cx16; then echo "ok       cpu flag cx16 (cmpxchg16b)"; else echo "WARNING  cpu flag cx16 absent: the cmpxchg16b tests are skipped (reported as not run)"; fi
    if has split_lock_detect; then echo "info     split_lock_detect present: a locked split access may be stopped by SIGBUS (the split tests record it)"; fi ;;
  esac ;;
esac
. ./topology.sh
kit_topology "$tmp/topo.txt"
echo "info     CPUs: $KIT_NLOG logical, $KIT_NPHYS physical cores; test threads use the $KIT_NPHYS cores ($( [ "$KIT_NLOG" -gt "$KIT_NPHYS" ] && echo "SMT siblings left idle; KIT_SMT=1 uses them" || echo "no SMT"))"
if [ "$missing" = 0 ]; then echo "PREFLIGHT OK"; else echo "PREFLIGHT FAILED: install the MISSING items"; fi
exit $missing
