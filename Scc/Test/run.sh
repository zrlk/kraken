#!/usr/bin/env bash
# Build scc, compile every Scc/Test/*.w, assemble, link and run the binaries,
# and compare standard output, standard error and exit status with the
# expected files.
#
# Usage: Scc/Test/run.sh [--arch x64|arm] [--arm-run qemu|native|auto] [--certs-only DIR]
#
# Also checks the manual, Scc/Manual/manual.tex (Scc/Manual/build.sh), in the x64 run.
#
# Per test T.w (all files optional):
#   T.code    expected exit status of the binary (default 0)
#   T.out     expected standard output (default empty)
#   T.stderr  expected standard error of the binary (default: not compared)
#   T.report  expected output of `scc --report` (default: not compared)
#   T.runs    how many times to run the binary (default 1; multi-threaded
#             tests run many times to catch nondeterministic failures)
# A test named reject_*.w must be rejected by scc with exit status 1 and
# standard error equal to reject_*.err.
#
# The programs with restricted functions, Scc/Test/restricted/*.w, are not
# certified (scc refuses --cert and --granule for them): each is compiled, run
# and checked as above (T.code, T.out, ...), without a certificate or a granule
# run; a reject_*.w there must be rejected with standard error equal to
# reject_*.<arch>.err (the message names the ISA).
#
# Every accepted test also gets a certificate (`scc --cert`), which must check
# (`scc --check`; its time and peak RssAnon, `Scc/Test/rssanon.sh`, are printed) and record the SHA-256
# of the source and assembler text; a tampered certificate (one instruction of
# the embedded text changed so that it is no longer lowerable) must not check.
# Every accepted test is also compiled with `--granule` (the granule pass:
# `scc_text_start` and `scc_text_end` on 64 KiB granules, checked with `nm`),
# linked as T.g with no pin (the pass aligns `.text` to a granule; `link`
# pins only wake and hello), and must run as T.code, T.out, T.stderr and
# T.runs say.
# A program outside the certified fragment (no stack need table: non-tail
# recursion) gets a file with its source and the reason only
# (`Scc.Cert.Gen.renderOutside`), counted as not certifiable, not as a failure.
# So is a program whose certificate does not check because `placeOK` fails:
# the placement diagnostic (`Scc/Test/placediag.sh`, untrusted) names the
# first failing component AN, and the certificate of that failure
# (`scc --cert-fails N`, `T.fails.cert.lean`) must check.
#
# A certificate that checks proves acceptance, placement (`placeOK` at the static link) and
# lowerability: not that the program is compiled correctly. The summary counts certificates in
# three classes, and never calls a placement check "certified":
#   (i)   correct by theorem: `Scc/Test/certify.sh --instantiate` gave verdict 0 (a kernel-checked
#         compiler theorem about the executable). run.sh does not run certify.sh (5-11 minutes a
#         program) unless RUN_CERTIFY=1: the number is read from certify_test.sh's record
#         (.lake/certify/theorem_record), with its revision and date, and is "unknown" without it,
#         and "unknown: stale record" (counted as 0) unless the record's revision is this tree's
#         (short HEAD, plus "+dirty" with uncommitted changes) and it has "failed 0";
#         with RUN_CERTIFY=1, certify.sh --instantiate runs here on every program whose path
#         (below) is not "none", and the number is this run's;
#   (ii)  placement and lowerability checked, no correctness theorem: every other certificate that
#         checks. Each line names the path certify.sh --instantiate would take, by evaluation
#         (untrusted; as certify.sh selects: the registry, a one-declaration `Scc.Lower.Accepted1`,
#         then `Scc.Lower.Accepted3a` with `mainRetOk`): registry, closedAt1, closed3, or none with
#         the reason;
#   (iii) outside: not certifiable, with the reason (no stack need table; placeOK fails at AN).
#
# Environment: LAKE (default `lake`) is the lake command used to build scc. RUN_CERTIFY=1: see (i).
# RUN_JOBS (default 1: one certificate at a time), RUN_MINAVAIL_GB (30) and
# RUN_EXPECT: the certificate checks in parallel lanes (see cert_phase below).
# x64 binaries are assembled with GNU `as` and linked with `ld -static`; arm
# binaries are built with clang and lld (`Scc/Test/a64link.sh`: wake and hello
# with `.text` pinned at their proofs' code base) and run under `qemu-aarch64`, or
# natively on a qualifying aarch64 host (--arm-run; see Scc/Test/armrun.sh).
set -u

ARCH=x64; CERTS_ONLY=""
while [ $# -gt 0 ]; do
  case "$1" in
    --arch) ARCH="$2"; shift 2 ;;
    --arm-run) ARM_RUN="$2"; shift 2 ;;
    --certs-only) CERTS_ONLY=$(cd "$2" && pwd) || exit 2; shift 2 ;;
    *) echo "usage: $0 [--arch x64|arm] [--arm-run qemu|native|auto] [--certs-only DIR]" >&2; exit 2 ;;
  esac
done
case "$ARCH" in x64|arm) ;; *) echo "unknown arch $ARCH" >&2; exit 2 ;; esac
. "$(dirname "$0")/armrun.sh"
. "$(dirname "$0")/a64link.sh"
[ "$ARCH" = arm ] && arm_run_resolve

ROOT=$(cd "$(dirname "$0")/../.." && pwd)
TESTS="$ROOT/Scc/Test"
# Outside the checkout (--certs-only on a /tmp copy), elan would pick its default
# toolchain for `lake`, whose lean cannot read this tree's .olean files: use the
# checkout's toolchain's lake then.
if [ -n "$CERTS_ONLY" ] && [ -z "${LAKE:-}" ]; then LAKE=$(cd "$ROOT" && elan which lake 2>/dev/null); fi
LAKE=${LAKE:-lake}
WORK="$ROOT/.lake/scc-test/$ARCH"
SCC="$ROOT/.lake/build/bin/scc"

(cd "$ROOT" && $LAKE build scc scc_x64 scc_arm) >/dev/null || { echo "FAIL: lake build scc"; exit 1; }
if [ -n "$CERTS_ONLY" ]; then cd "$CERTS_ONLY" || exit 1
else rm -rf "$WORK"; mkdir -p "$WORK"; cd "$WORK" || exit 1; fi
RUN_JOBS=${RUN_JOBS:-1}
RUN_MINAVAIL_GB=${RUN_MINAVAIL_GB:-30}

pass=0; fail=0; certified=0; uncertifiable=0
# The certificates' classes (see the header): the programs whose certificate checks; outside's reasons.
CHECKED=(); nostack=0; placefail=0
ok() { pass=$((pass + 1)); echo "ok   $1"; }
bad() { fail=$((fail + 1)); echo "FAIL $1: $2"; }
# Every check is counted once: passed, failed, or (a certificate) not
# certifiable, which is neither; the total does not move when a program's
# certificate changes between its classes.
# The certificates' three classes (see the header) are reported here, after every check.
summary() {
  local t n a1 a3 mr v R src nthm nplace PL here=$PWD
  # The certificates that check: which theorem path certify.sh --instantiate would take
  # (evaluation, untrusted; see the header).
  local -A PATHOF=() THM=()
  if [ ${#CHECKED[@]} -gt 0 ]; then
    PL=$(printf '"%s", ' "${CHECKED[@]}"); PL=${PL%, }
    cat >frag.lean <<EOF
import Scc.Frontend
import Scc.Lower.Spec3
def progs : List String := [$PL]
#eval show IO Unit from do
  for t in progs do
    match Scc.Frontend.run (← IO.FS.readFile s!"$here/{t}.w") with
    | .ok c => IO.println s!"frag {t} {c.prog.length} {Scc.Lower.Accepted1 c.prog} {Scc.Lower.Accepted3a c.prog} {Scc.Lower.mainRetOk c.prog}"
    | .error _ => IO.println s!"frag {t} 0 false false false"
EOF
    if (cd "$ROOT" && $LAKE build Scc.Frontend Scc.Lower.Spec3 >/dev/null 2>&1) &&
       (cd "$ROOT" && $LAKE env lean "$here/frag.lean") >frag.out 2>&1; then
      while read -r _ t n a1 a3 mr; do
        if grep -q "^theorem prog_placeOK2 " "$t.cert.lean"; then
          case "$t" in wake|hello) PATHOF[$t]="registry" ;;
            *) PATHOF[$t]="none: takes its thread id or spawns (placeOK2; no general theorem)" ;; esac
        elif [ "$t" = hello1 ]; then PATHOF[$t]="registry"
        elif [ "$a1" = true ] && [ "$n" = 1 ]; then PATHOF[$t]="closedAt1"
        elif [ "$a3" = true ] && [ "$mr" = true ]; then PATHOF[$t]="closed3"
        elif [ "$a3" = true ]; then PATHOF[$t]="none: Accepted3a but not mainRetOk"
        else PATHOF[$t]="none: neither a one-declaration Accepted1 nor Accepted3a"; fi
      done < <(sed -n 's/^frag /x /p' frag.out)
    fi
  fi
  # (i): this run's certify.sh (RUN_CERTIFY=1) or certify_test.sh's record.
  src=""
  if [ "${RUN_CERTIFY:-0}" = 1 ]; then
    src="certify.sh --instantiate in this run"
    for t in "${CHECKED[@]}"; do
      case "${PATHOF[$t]:-none}" in none*) continue ;; esac
      v=$(bash "$ROOT/Scc/Test/certify.sh" --arch "$ARCH" --instantiate "$TESTS/$t.w" 2>&1 | tail -n 1)
      echo "--   certify $t: $v"
      case "$v" in *": certified"*) THM[$t]=1 ;; esac
    done
  elif [ -f "$ROOT/.lake/certify/theorem_record" ]; then
    # The record counts only if it is for this tree (its revision line, computed as certify_test.sh
    # computes it: short HEAD plus "+dirty" for uncommitted changes) and nothing failed in it.
    local rrev rfail here_rev
    R="$ROOT/.lake/certify/theorem_record"
    rrev=$(sed -n 's/^revision //p' "$R"); rfail=$(sed -n 's/^failed //p' "$R")
    here_rev="$(cd "$ROOT" && git rev-parse --short=8 HEAD 2>/dev/null)$(cd "$ROOT" && git diff --quiet HEAD -- 2>/dev/null || echo '+dirty')"
    if [ -n "$rrev" ] && [ "$rrev" = "$here_rev" ] && [ "$rfail" = 0 ]; then
      src="certify_test.sh's record at $rrev, $(sed -n 's/^date //p' "$R"), failed 0"
      for t in $(sed -n "s/^$ARCH [0-9]*: //p" "$R"); do THM[$t]=1; done
    else
      src="unknown: stale record (record ${rrev:-none}, failed ${rfail:-?}; this tree $here_rev)"
    fi
  fi
  nthm=0; nplace=0
  for t in "${CHECKED[@]}"; do
    if [ -n "${THM[$t]:-}" ]; then
      nthm=$((nthm + 1)); echo "--   cert $t: correct by theorem (path ${PATHOF[$t]:-?}; $src)"
    else
      nplace=$((nplace + 1))
      echo "--   cert $t: placement and lowerability checked, no correctness theorem (certify.sh path: ${PATHOF[$t]:-unknown})"
    fi
  done
  [ -n "$src" ] || src="unknown: no certify_test.sh record (.lake/certify/theorem_record), and RUN_CERTIFY is not 1"
  echo "$((pass + fail + uncertifiable)) checks: $pass passed, $fail failed, $uncertifiable not certifiable;" \
    "certificates: $nthm correct by theorem ($src), $nplace placement and lowerability checked," \
    "no correctness theorem, $uncertifiable outside ($nostack no stack need table, $placefail placeOK fails)"
  [ $fail -eq 0 ]
}
avail_gb() { awk '/^MemAvailable:/ {print int($2 / 1048576)}' /proc/meminfo; }

# Assemble and link $1.s into $1 (arm: wake and hello pinned, `Scc/Test/a64link.sh`).
link() {
  if [ "$ARCH" = x64 ]; then
    as -o "$1.o" "$1.s" && ld -static -o "$1" "$1.o"
  else
    local pin=0
    case "$1" in wake|hello) pin=1 ;; esac
    $A64_CC $(a64_flags $pin) -o "$1" "$1.s"
  fi
}

# Run binary $1 (with a timeout), stdout to $2, stderr to $3; prints the status.
runbin() {
  if [ "$ARCH" = x64 ]; then
    timeout 20 "./$1" >"$2" 2>"$3"
  else
    arm_exec "./$1" >"$2" 2>"$3"
  fi
  echo $?
}

# How many times test $1 runs (T.runs, default 1).
runsof() { if [ -f "$TESTS/$1.runs" ]; then cat "$TESTS/$1.runs"; else echo 1; fi; }

# Run binary $2 as test $1 expects (T.code, T.out, T.stderr, T.runs); prints
# the first failure, or nothing.
runcheck() {
  local t=$1 b=$2 code=0 runs i rc
  [ -f "$TESTS/$t.code" ] && code=$(cat "$TESTS/$t.code")
  runs=$(runsof "$t")
  if [ -f "$TESTS/$t.out" ]; then cp "$TESTS/$t.out" "$b.out.expected"; else : >"$b.out.expected"; fi
  for i in $(seq 1 "$runs"); do
    rc=$(runbin "$b" "$b.out.actual" "$b.stderr.actual")
    if [ "$rc" != "$code" ]; then echo "run $i: exit $rc, expected $code"; return; fi
    if ! cmp -s "$b.out.actual" "$b.out.expected"; then echo "run $i: stdout differs"; return; fi
    if [ -f "$TESTS/$t.stderr" ] && ! cmp -s "$b.stderr.actual" "$TESTS/$t.stderr"; then
      echo "run $i: stderr differs"; return
    fi
  done
}

# The address of symbol $2 in executable $1 (`nm`), in decimal; empty if absent.
symaddr() {
  local a
  a=$(nm "$1" 2>/dev/null | awk -v s="$2" '$3 == s { print $1; exit }')
  [ -n "$a" ] && echo $((16#$a))
}

# Certificates: each checks, with the digests of the embedded texts. A file
# for a program outside the certified fragment (its marker line,
# `Scc.Cert.Gen.outsideMark`) embeds the source only, and must check too.
OUTSIDE="-- outside the certified fragment: no stack need table (non-tail recursion)"
# The check's time and peak memory: the peak RssAnon of its `lean` child
# (`rssanon.sh`, the budget's measure, untrusted), else GNU time's max RSS.
# Each certificate's files are named after its test (T.cert.rss, T.cert.time,
# T.cert.diag.lean, T.fails.*), so that lanes do not share a file.
check_cert() {  # check_cert T: check T.cert.lean, counting into pass/fail/certified/uncertifiable
  # and the classes (CHECKED, nostack, placefail); `certified` counts the certificates that check
  local t=$1 cert=$1.cert.lean
  local hs ha secs ra kb an timer=""
  [ -x /usr/bin/time ] && timer="/usr/bin/time -f %e:%M -o $t.cert.time"
  hs=$(sha256sum "$t.w" | cut -d' ' -f1); ha=$(sha256sum "$t.s" | cut -d' ' -f1)
  if grep -qxF -- "$OUTSIDE" "$cert"; then
    if [ "$(grep -c "^-- SHA-256 (UTF-8): $hs\$" "$cert")" != 1 ]; then
      bad "cert $t" "source digest differs from sha256sum"; return
    fi
    if LAKE="$LAKE" "$SCC" --arch "$ARCH" --check "$cert" >"$t.check.out" 2>&1; then
      uncertifiable=$((uncertifiable + 1)); nostack=$((nostack + 1))
      echo "--   cert $t: not certifiable (outside: no stack need table)"
    else bad "cert $t" "does not check: $(head -c 2000 "$t.check.out")"; fi
    return
  fi
  if [ "$(grep -c "^-- SHA-256 (UTF-8): \($hs\|$ha\)\$" "$cert")" != 2 ]; then
    bad "cert $t" "digests differ from sha256sum"; return
  fi
  rm -f "$t.cert.rss" "$t.cert.time"
  if LAKE="$LAKE" "$ROOT/Scc/Test/rssanon.sh" "$t.cert.rss" $timer "$SCC" --arch "$ARCH" --check "$cert" >"$t.check.out" 2>&1; then
    secs=""; ra=""; kb=""
    [ -f "$t.cert.rss" ] && IFS=: read -r secs ra <"$t.cert.rss"
    [ -f "$t.cert.time" ] && IFS=: read -r _ kb <"$t.cert.time"
    if [ -n "$ra" ]; then ok "cert $t (${secs} s, $((ra / 1024)) MB RssAnon peak)"
    elif [ -n "$kb" ]; then ok "cert $t (${secs} s, $((kb / 1024)) MB)"
    else ok "cert $t"; fi
    certified=$((certified + 1)); CHECKED+=("$t")
    return
  fi
  # It does not check: is it `placeOK` that fails, and at which component?
  an=$(LAKE="$LAKE" "$ROOT/Scc/Test/placediag.sh" --arch "$ARCH" "$cert" 2>"$t.diag.err")
  case "$an" in
    a[0-9]*)
      if "$SCC" --arch "$ARCH" --cert "$t.fails.cert.lean" --cert-fails "${an#a}" -o "$t.fails.s" "$t.w" \
            >/dev/null 2>"$t.fails.err" \
          && LAKE="$LAKE" "$SCC" --arch "$ARCH" --check "$t.fails.cert.lean" >"$t.fails.check.out" 2>&1; then
        uncertifiable=$((uncertifiable + 1)); placefail=$((placefail + 1))
        echo "--   cert $t: not certifiable (outside: fails PlaceOK: $an)"
      else bad "cert $t" "placeOK fails at $an, but its certificate does not check: \
$(head -c 2000 "$t.fails.check.out" 2>/dev/null)$(cat "$t.fails.err")"; fi ;;
    *) bad "cert $t" "does not check (placeOK: ${an:-?}): $(head -c 2000 "$t.check.out")" ;;
  esac
}

# RUN_JOBS > 1 checks the certificates in that many lanes at once: a lane is
# started only when MemAvailable >= RUN_MINAVAIL_GB (default 30); each lane's
# lines are collected and printed afterwards in the serial order, so the log
# is the serial run's. The counts (certificates that check, outside) must then be
# RUN_EXPECT ("C U"; default per ISA below; "none" skips the comparison), so
# that a lane lost or a certificate moved between the classes fails the run.
cert_phase() {
  local certs=() pids=() cert t p n a b c d e f
  for cert in *.cert.lean; do [ -e "$cert" ] && certs+=("$cert"); done
  if [ "$RUN_JOBS" -le 1 ]; then
    for cert in "${certs[@]}"; do check_cert "${cert%.cert.lean}"; done
  else
    for cert in "${certs[@]}"; do
      t=${cert%.cert.lean}
      while :; do
        n=0; for p in "${pids[@]}"; do kill -0 "$p" 2>/dev/null && n=$((n + 1)); done
        [ "$n" -lt "$RUN_JOBS" ] && [ "$(avail_gb)" -ge "$RUN_MINAVAIL_GB" ] && break
        sleep 2
      done
      rm -f "$t.lane.out" "$t.lane.cnt"
      ( pass=0; fail=0; certified=0; uncertifiable=0; nostack=0; placefail=0; check_cert "$t"
        echo "$pass $fail $certified $uncertifiable $nostack $placefail" >"$t.lane.cnt" ) >"$t.lane.out" 2>&1 &
      pids+=($!)
    done
    wait
    for cert in "${certs[@]}"; do
      t=${cert%.cert.lean}
      cat "$t.lane.out" 2>/dev/null
      if [ -s "$t.lane.cnt" ] && read -r a b c d e f <"$t.lane.cnt"; then
        pass=$((pass + a)); fail=$((fail + b)); certified=$((certified + c)); uncertifiable=$((uncertifiable + d))
        nostack=$((nostack + e)); placefail=$((placefail + f)); [ "$c" = 1 ] && CHECKED+=("$t")
      else bad "cert $t" "its lane did not finish"; fi
    done
  fi
  local expect=${RUN_EXPECT:-}
  if [ -z "$expect" ] && [ "$RUN_JOBS" -gt 1 ]; then
    # The corpus (both ISAs): 31 certificates check, 8 are outside
    # (6 no stack need table, tailwide and sum_niche fail placeOK at a12); plus
    # loc_mixed and sum_locmixed (mixed locatives), whose certificates check. Not derived
    # from the files: which certificates check is what this comparison tests.
    case "$ARCH" in x64) expect="33 8" ;; arm) expect="33 8" ;; esac
  fi
  if [ -n "$expect" ] && [ "$expect" != none ]; then
    read -r a b <<<"$expect"
    if [ "$certified" != "$a" ] || [ "$uncertifiable" != "$b" ]; then
      bad "certificate counts" "$certified that check, $uncertifiable outside; expected $a and $b (RUN_EXPECT)"
    fi
  fi
}

# --certs-only DIR: only the certificate checks, on the *.cert.lean (with
# their T.w and T.s) already in DIR, e.g. a copy of a run's work directory.
if [ -n "$CERTS_ONLY" ]; then cert_phase; summary; exit; fi

for src in "$TESTS"/*.w; do
  t=$(basename "$src" .w)
  cp "$src" .
  if [[ "$t" == reject_* ]]; then
    "$SCC" --arch "$ARCH" "$t.w" >/dev/null 2>"$t.err.actual"; rc=$?
    if [ $rc -ne 1 ]; then bad "$t" "scc exit $rc, expected 1"; continue; fi
    if ! cmp -s "$t.err.actual" "$TESTS/$t.err"; then
      bad "$t" "diagnostic differs: $(cat "$t.err.actual")"; continue
    fi
    ok "$t"; continue
  fi
  "$SCC" --arch "$ARCH" --report --cert "$t.cert.lean" -o "$t.s" "$t.w" >"$t.report.actual" 2>"$t.scc.err" \
    || { bad "$t" "scc failed: $(cat "$t.scc.err")"; continue; }
  if [ -f "$TESTS/$t.report" ] && ! cmp -s "$t.report.actual" "$TESTS/$t.report"; then
    bad "$t" "report differs: $(cat "$t.report.actual")"; continue
  fi
  link "$t" 2>"$t.link.err" || { bad "$t" "assemble/link failed: $(cat "$t.link.err")"; continue; }
  runs=$(runsof "$t"); failed=$(runcheck "$t" "$t")
  if [ -n "$failed" ]; then bad "$t" "$failed"; else ok "$t (x$runs)"; fi
  # The same program through the granule pass.
  g="$t.g"
  "$SCC" --arch "$ARCH" --granule -o "$g.s" "$t.w" 2>"$g.scc.err" \
    || { bad "$t --granule" "scc failed: $(cat "$g.scc.err")"; continue; }
  link "$g" 2>"$g.link.err" || { bad "$t --granule" "assemble/link failed: $(cat "$g.link.err")"; continue; }
  lo=$(symaddr "$g" scc_text_start); hi=$(symaddr "$g" scc_text_end)
  if [ -z "$lo" ] || [ -z "$hi" ] || [ $((lo % 65536)) -ne 0 ] || [ $((hi % 65536)) -ne 0 ]; then
    bad "$t --granule" "scc_text_start ${lo:-?}, scc_text_end ${hi:-?}: not on 64 KiB granules"; continue
  fi
  failed=$(runcheck "$t" "$g")
  if [ -n "$failed" ]; then bad "$t --granule" "$failed"; else ok "$t --granule (x$runs, granules: $(( (hi - lo) / 65536 )))"; fi
done

# Restricted functions (Scc/Test/restricted, `Scc.Lower.Restricted`): no
# certificate and no granule run.
RTESTS="$TESTS/restricted"
for src in "$RTESTS"/*.w; do
  t=$(basename "$src" .w)
  cp "$src" .
  if [[ "$t" == reject_* ]]; then
    "$SCC" --arch "$ARCH" "$t.w" >/dev/null 2>"$t.err.actual"; rc=$?
    if [ $rc -ne 1 ]; then bad "restricted/$t" "scc exit $rc, expected 1"; continue; fi
    if ! cmp -s "$t.err.actual" "$RTESTS/$t.$ARCH.err"; then
      bad "restricted/$t" "diagnostic differs: $(cat "$t.err.actual")"; continue
    fi
    ok "restricted/$t"; continue
  fi
  "$SCC" --arch "$ARCH" -o "$t.s" "$t.w" 2>"$t.scc.err" \
    || { bad "restricted/$t" "scc failed: $(cat "$t.scc.err")"; continue; }
  link "$t" 2>"$t.link.err" || { bad "restricted/$t" "assemble/link failed: $(cat "$t.link.err")"; continue; }
  runs=$(TESTS="$RTESTS" runsof "$t"); failed=$(TESTS="$RTESTS" runcheck "$t" "$t")
  if [ -n "$failed" ]; then bad "restricted/$t" "$failed"; else ok "restricted/$t (x$runs)"; fi
done

cert_phase

# A tampered certificate does not check: one instruction of the embedded
# assembler text made unlowerable (x64: `lock xaddq` -> `xaddq`, an unlocked
# RMW; arm: `ldaddal x9, x11` -> `ldaddal x9, xzr`, a no-return atomic). Both
# the reproducibility check and the lowerability proof must fail.
if [ "$ARCH" = x64 ]; then
  sed '0,/\\tlock xaddq/s//\\txaddq/' hello.cert.lean >tampered.cert.lean
else
  sed '0,/\\tldaddal x9, x11,/s//\\tldaddal x9, xzr,/' hello.cert.lean >tampered.cert.lean
fi
if cmp -s hello.cert.lean tampered.cert.lean; then bad "tampered cert" "nothing was changed"
else
  LAKE="$LAKE" "$SCC" --arch "$ARCH" --check tampered.cert.lean >tampered.out 2>&1; rc=$?
  # The lowerability failure is reported either by `decide`'s diagnosis or,
  # when the diagnosis gives up on a large program, as the kernel's mismatch.
  if [ $rc -eq 1 ] && grep -q "reproduces config source asm" tampered.out \
      && { grep -q "Tactic \`decide\` proved that the proposition" tampered.out \
           || grep -q "WCLowerable.* = true →" tampered.out; }; then
    ok "tampered cert does not check (exit 1: reproducibility and lowerability fail)"
  else bad "tampered cert" "exit $rc: $(head -c 2000 tampered.out)"; fi
fi

# The IR-level stack relocation test (Scc/Test/StackTest.lean): stack
# addresses held across calls and prologue checks while the stack grows.
if [ "$ARCH" = x64 ]; then RELOC=X64; else RELOC=Arm; fi
printf 'import Scc.Test.Stack%s\ndef main (args : List String) : IO UInt32 :=\n  Scc.Test.Stack.%s.writeReloc args\n' \
  "$RELOC" "$RELOC" >reloc_driver.lean
if (cd "$ROOT" && $LAKE build "Scc.Test.Stack$RELOC") >/dev/null \
    && (cd "$ROOT" && $LAKE env lean --run "$WORK/reloc_driver.lean" "$WORK") >reloc.gen.err 2>&1; then
  cp "reloc_$ARCH.s" reloc.s
  if link reloc 2>reloc.link.err; then
    rc=$(runbin reloc reloc.out.actual reloc.stderr.actual)
    if [ "$rc" = 0 ] && [ "$(cat reloc.out.actual)" = "reloc ok" ]; then ok "reloc (IR-level stack addresses)"
    else bad "reloc" "exit $rc, stdout $(cat reloc.out.actual)"; fi
  else bad "reloc" "assemble/link failed: $(cat reloc.link.err)"; fi
else bad "reloc" "could not build or write the program: $(cat reloc.gen.err)"; fi

# The definite-assignment refusal (Scc/Test/DefAssignRefuseX64.lean, DefAssignRefuseA64.lean):
# scc's emission refuses an IR program whose root map lists a heap slot before it is written on
# every path (an address-taken slot), with status 2 and the message in defassign_refuse.<arch>.err.
if [ "$ARCH" = x64 ]; then DA=X64; else DA=A64; fi
printf 'import Scc.Test.DefAssignRefuse%s\ndef main (args : List String) : IO UInt32 :=\n  Scc.Test.DefAssignRefuse.%s.refuse args\n' \
  "$DA" "$DA" >da_driver.lean
if (cd "$ROOT" && $LAKE build "Scc.Test.DefAssignRefuse$DA") >/dev/null; then
  (cd "$ROOT" && $LAKE env lean --run "$WORK/da_driver.lean") >da.out 2>da.err; rc=$?
  if [ $rc -eq 2 ] && cmp -s da.err "$TESTS/defassign_refuse.$ARCH.err"; then
    ok "defassign refusal (exit 2: a heap slot not written on every path)"
  else bad "defassign refusal" "exit $rc: $(head -c 2000 da.err)"; fi
else bad "defassign refusal" "could not build Scc.Test.DefAssignRefuse$DA"; fi

# Index arithmetic keeps its overflow check (printidx's `printL` has `iv + 1`).
if [ "$ARCH" = x64 ]; then
  if [[ "$(cat printidx.s)" == *"jb .Lwc_printL.ovf"* ]]; then ok "printidx: index + keeps its check"
  else bad "printidx" "no overflow check on printL's +"; fi
else
  if [[ "$(cat printidx.s)" =~ b\.hs\ \.L[0-9]+_wc_printL\.abort_overflow ]]; then
    ok "printidx: index + keeps its check"
  else bad "printidx" "no overflow check on printL's +"; fi
fi

# The listing on standard output, piped into the assembler.
if [ "$ARCH" = x64 ]; then
  if "$SCC" -S hello.w 2>/dev/null | as -o pipe.o - && ld -static -o pipe pipe.o \
      && [ "$(./pipe)" = "Hello, world" ]; then ok "scc -S hello.w | as"; else bad "scc -S" "pipe failed"; fi
else
  if "$SCC" --arch arm -S hello.w 2>/dev/null >pipe.s && link pipe \
      && [ "$(arm_exec ./pipe)" = "Hello, world" ]; then ok "scc -S hello.w"; else bad "scc -S" "failed"; fi
fi

# Command-line errors: exit status 2 and the message.
cli() {  # name, expected message, args...
  local name="$1" msg="$2"; shift 2
  "$SCC" "$@" >/dev/null 2>cli.err; rc=$?
  if [ $rc -eq 2 ] && [ "$(head -n 1 cli.err)" = "$msg" ]; then ok "$name"
  else bad "$name" "exit $rc: $(cat cli.err)"; fi
}
cli "--host raw --cert" "scc: --host raw: --cert, --blocks and --code are not available (a raw unit is not certified)" \
  --host raw --cert raw.lean hello.w
cli "--granule --blocks" "scc: --granule: --blocks and --code are not available yet" \
  --granule --blocks blocks.lean hello.w
cli "restricted --cert" "scc: a program with a restricted function is not certified yet (--cert, --cert-fails, --blocks, --code and --granule are not available)" \
  --cert r.lean restricted1.w
cli "--gc unknown" "scc: --gc copying: unknown collector (available: none, lvb)" --gc copying hello.w
cli "--arch unknown" "scc: --arch sparc: unknown architecture (available: x64, arm)" --arch sparc hello.w
cli "no input" "scc: no input file"

# Compile time on one long function (Scc/Test/armtime.sh, untrusted): within 4 times the
# post-fix median. It times scc-arm, so it runs once, in the arm run.
if [ "$ARCH" = arm ]; then
  if SCC="$SCC" "$ROOT/Scc/Test/armtime.sh" >armtime.log 2>&1; then ok "$(tail -n 1 armtime.log)"
  else bad "armtime" "$(tail -n 1 armtime.log)"; fi
fi

# The manual (Scc/Manual/manual.tex): every block must check (Scc/Manual/build.sh).
# It does not depend on the ISA, so it is checked once, in the x64 run.
if [ "$ARCH" = x64 ]; then
  if LAKE="$LAKE" "$ROOT/Scc/Manual/build.sh" --check >manual.log 2>&1; then ok "manual.tex checks"
  else bad "manual.tex" "$(tail -5 manual.log | tr '\n' ' ')"; fi
fi

summary
