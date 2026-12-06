#!/usr/bin/env bash
# scc's `.unit` input (Scc/Test/units), for one architecture: a unit file is
# elaborated with WeakCore's `elaborateUnit` (Scc/UFront.lean), then compiled
# as its core text; and `--check-only` on programs that are not whole.
#
# Usage: Scc/Test/units.sh [--arch x64|arm] [--arm-run qemu|native|auto]
#
# Needs the scc executables (`lake build scc scc_x64 scc_arm`; SCC overrides
# the driver's path).  Runs from the package root, so that the header line of
# the core text (`-- sce: from Scc/Test/units/T.unit`) matches the twins.
#
# Cases:
#   1. per twin T.unit (ring, handoff), with T.w sce's output for it (checked
#      in; generated with `sce Scc/Test/units/T.unit`): `scc --emit-w` writes
#      exactly T.w, and `scc -S T.unit` is byte-identical to `scc -S T.w`;
#   2. the twins assembled, linked and run: exit status 42 (handoff spawns a
#      thread whose entry is an interface item, `W.worker`);
#   3. `--check-only` exits 0 with standard output and error empty on a whole
#      unit (ring), on a unit with no root (lib) and on a root whose interface
#      has no implementation in the unit (ionly);
#   4. each reject_*.unit, and lib.unit and ionly.unit without
#      `--check-only`: `scc -S` exits 1 with standard error equal to T.err and
#      standard output empty.  sce's messages: no root, an N4 name, a `uses`
#      cycle, a missing file, an interface item with no implementation;
#      scc's: the output extern in a unit (refused), and a sum type in a
#      signature (scc's frontend, the block named by its source name);
#   5. `-I` with a unit is a usage error (exit 2);
#   6. `--report` on ring.unit equals ring.report: the blocks named by their
#      source names (`RingImpl.step`), never by their core names;
#   7. a `.u` whose import has an interface and no implementation
#      (ionly/prog.u): `scc -S` exits 1 with sce's message, which points to
#      `--check-only`; `--check-only` exits 0 with standard output and error
#      empty; and ionly/bad.u, whose call does not match the interface:
#      `--check-only` exits 1 with standard error equal to ionly/bad.err;
#   8. a certificate for a unit: `scc --cert` on ring.unit embeds the core text
#      (`--emit-w`'s, the checked-in ring.w) as its `source`, with the SHA-256 of
#      that text and of the assembly, says the text was elaborated from
#      ring.unit, and `scc --check` checks it (CERT=0 skips this case: the
#      check takes minutes and a few GB).
set -u

ARCH=x64
while [ $# -gt 0 ]; do
  case "$1" in
    --arch) ARCH="$2"; shift 2 ;;
    --arm-run) ARM_RUN="$2"; shift 2 ;;
    *) echo "usage: $0 [--arch x64|arm] [--arm-run qemu|native|auto]" >&2; exit 2 ;;
  esac
done
case "$ARCH" in x64|arm) ;; *) echo "unknown arch $ARCH" >&2; exit 2 ;; esac
. "$(dirname "$0")/armrun.sh"
. "$(dirname "$0")/a64link.sh"
[ "$ARCH" = arm ] && arm_run_resolve

ROOT=$(cd "$(dirname "$0")/../.." && pwd)
cd "$ROOT" || exit 2
SCC=${SCC:-$ROOT/.lake/build/bin/scc}
LAKE=${LAKE:-lake}
CERT=${CERT:-1}
U=Scc/Test/units
WORK="$ROOT/.lake/scc-units/$ARCH"
rm -rf "$WORK"; mkdir -p "$WORK"
fail=0
bad() { echo "FAIL: units ($ARCH): $*"; fail=1; }

# Assemble and link $1.s into $1 (lld's default layout on arm, `Scc/Test/a64link.sh`).
link() {
  if [ "$ARCH" = x64 ]; then
    as -o "$1.o" "$1.s" && ld -static -o "$1" "$1.o"
  else
    # shellcheck disable=SC2086
    $A64_CC $(a64_flags 0) -o "$1" "$1.s"
  fi
}

# Run binary $1 with a timeout; prints its exit status.
runbin() {
  if [ "$ARCH" = x64 ]; then timeout 20 "$1" >/dev/null 2>&1; else arm_exec "$1" >/dev/null 2>&1; fi
  echo $?
}

for t in ring handoff; do
  # 1. --emit-w is sce's output; the same assembly as the checked-in core text
  "$SCC" --arch "$ARCH" --emit-w "$WORK/$t.w" -S "$U/$t.unit" >"$WORK/$t.unit.s" 2>"$WORK/$t.unit.err" \
    || bad "$t.unit: exit $? ($(head -3 "$WORK/$t.unit.err"))"
  cmp -s "$WORK/$t.w" "$U/$t.w" || bad "$t.unit: --emit-w differs from $U/$t.w"
  "$SCC" --arch "$ARCH" -S "$U/$t.w" >"$WORK/$t.w.s" 2>"$WORK/$t.w.err" || bad "$t.w: exit $?"
  cmp -s "$WORK/$t.unit.s" "$WORK/$t.w.s" || bad "$t: scc -S $t.unit differs from scc -S $t.w"
  # 2. runs
  cp "$WORK/$t.unit.s" "$WORK/$t.s"
  if link "$WORK/$t" 2>"$WORK/$t.link.err"; then
    rc=$(runbin "$WORK/$t")
    [ "$rc" = 42 ] || bad "$t: exit $rc when run (expected 42)"
  else
    bad "$t: assemble/link failed: $(head -3 "$WORK/$t.link.err")"
  fi
done

# 3. --check-only: silent success, whole or not
for f in "$U/ring.unit" "$U/lib.unit" "$U/ionly.unit"; do
  out=$("$SCC" --arch "$ARCH" --check-only "$f" 2>&1); rc=$?
  [ $rc -eq 0 ] && [ -z "$out" ] || bad "--check-only $f: exit $rc: $out"
done

# 4. rejections
for f in "$U"/reject_*.unit "$U/lib.unit" "$U/ionly.unit"; do
  [ -e "$f" ] || continue
  e="${f%.unit}.err"
  "$SCC" --arch "$ARCH" -S "$f" >"$WORK/rej.out" 2>"$WORK/rej.err"; rc=$?
  [ $rc -eq 1 ] || bad "$f: exit $rc (expected 1)"
  [ -s "$WORK/rej.out" ] && bad "$f: standard output not empty"
  cmp -s "$WORK/rej.err" "$e" || bad "$f: standard error differs from $e: $(head -3 "$WORK/rej.err")"
done

# 5. -I with a unit
"$SCC" --arch "$ARCH" -I "$U" --check-only "$U/ring.unit" >/dev/null 2>"$WORK/incl.err"; rc=$?
[ $rc -eq 2 ] || bad "-I with a unit: exit $rc (expected 2)"
head -1 "$WORK/incl.err" | cmp -s - <(echo "scc: -I: a unit file names its files") \
  || bad "-I with a unit: $(head -1 "$WORK/incl.err")"

# 6. --report in source names
"$SCC" --arch "$ARCH" --report -o "$WORK/ring.r.s" "$U/ring.unit" >"$WORK/ring.report" 2>"$WORK/ring.r.err" \
  || bad "--report ring.unit: exit $?"
cmp -s "$WORK/ring.report" "$U/ring.report" || bad "--report ring.unit differs from $U/ring.report: $(head -3 "$WORK/ring.report")"

# 7. an interface-only import of a .u: refused for compilation, checked by --check-only
"$SCC" --arch "$ARCH" -S "$U/ionly/prog.u" >"$WORK/io.out" 2>"$WORK/io.err"; rc=$?
[ $rc -eq 1 ] || bad "ionly/prog.u: exit $rc (expected 1)"
[ -s "$WORK/io.out" ] && bad "ionly/prog.u: standard output not empty"
cmp -s "$WORK/io.err" "$U/ionly/prog.err" || bad "ionly/prog.u: standard error differs from $U/ionly/prog.err: $(head -3 "$WORK/io.err")"
out=$("$SCC" --arch "$ARCH" --check-only "$U/ionly/prog.u" 2>&1); rc=$?
[ $rc -eq 0 ] && [ -z "$out" ] || bad "--check-only ionly/prog.u: exit $rc: $out"
"$SCC" --arch "$ARCH" --check-only "$U/ionly/bad.u" >"$WORK/iob.out" 2>"$WORK/iob.err"; rc=$?
[ $rc -eq 1 ] || bad "--check-only ionly/bad.u: exit $rc (expected 1)"
[ -s "$WORK/iob.out" ] && bad "ionly/bad.u: standard output not empty"
cmp -s "$WORK/iob.err" "$U/ionly/bad.err" || bad "ionly/bad.u: standard error differs from $U/ionly/bad.err: $(head -3 "$WORK/iob.err")"

# 8. a certificate for a unit (`Placement.elabFrom`)
if [ "$CERT" != 0 ]; then
  if "$SCC" --arch "$ARCH" --emit-w "$WORK/ring.c.w" --cert "$WORK/ring.cert.lean" -o "$WORK/ring.c.s" \
      "$U/ring.unit" >/dev/null 2>"$WORK/ring.c.err"; then
    cmp -s "$WORK/ring.c.w" "$U/ring.w" || bad "--cert ring.unit: --emit-w differs from $U/ring.w"
    hs=$(sha256sum "$WORK/ring.c.w" | cut -d' ' -f1); ha=$(sha256sum "$WORK/ring.c.s" | cut -d' ' -f1)
    [ "$(grep -c "^-- SHA-256 (UTF-8): \($hs\|$ha\)\$" "$WORK/ring.cert.lean")" = 2 ] \
      || bad "--cert ring.unit: digests differ from sha256sum"
    grep -qF 'elaborator produced from `ring.unit`' "$WORK/ring.cert.lean" \
      || bad "--cert ring.unit: the certificate does not name ring.unit as the elaborated input"
    if ! LAKE="$LAKE" "$SCC" --arch "$ARCH" --check "$WORK/ring.cert.lean" >"$WORK/ring.check.out" 2>&1; then
      bad "--check ring.unit's certificate: $(head -c 2000 "$WORK/ring.check.out")"
    fi
  else
    bad "--cert ring.unit: exit $? ($(head -3 "$WORK/ring.c.err"))"
  fi
fi

if [ $fail -eq 0 ]; then echo "units ($ARCH): all passed"; fi
exit $fail
