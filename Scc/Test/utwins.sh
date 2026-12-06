#!/usr/bin/env bash
# The `.u` twins (Scc/Test/u): scc's `.u` path against sce's output, for one
# architecture.  Seconds, not minutes; nothing is assembled or run.
#
# Usage: Scc/Test/utwins.sh [--arch x64|arm]
#
# Needs the scc executables (`lake build scc scc_x64 scc_arm`; SCC overrides
# the driver's path).  Runs from the package root, so that the header line of
# sce's output (`-- sce: from Scc/Test/u/T.u`) matches.
#
# Per twin T.u, with T.w sce's output for it (checked in; generated with
# `sce [-I Scc/Test/u/lib] -o Scc/Test/u/T.w Scc/Test/u/T.u`):
#   1. `scc --emit-w` writes exactly T.w;
#   2. `scc -S T.u` is byte-identical to `scc -S T.w`;
#   3. `--check-only` on T.u and on T.w: exit 0, standard output and error empty.
# Also:
#   4. each twin gives the same assembly as its original, Scc/Test/T.w
#      (WeakCore's native spawn form against the provisional
#      `spawn{f}(a)`; hello's output extern imported from lib/Print.u);
#   5. each reject_*.u: `--check-only` exits 1 with standard error equal to
#      reject_*.err and nothing on standard output (sce's diagnostics for a
#      parse or import error; scc's, placed at the block's name in the `.u`,
#      for a fragment or entry error);
#   6. each warn_*.u: `--check-only` exits 0 with standard error equal to
#      warn_*.err and nothing on standard output (a diagnostic scc has no
#      position for, such as the device declaration's warning, is reported on
#      the file alone);
#   7. `-I` or `--emit-w` with a `.w` input is a usage error (exit 2, with
#      the option's own message);
#   8. bytes.u (byte-string and constant-array literals) and bytes_hand.u
#      (the same program expanded by hand): the same core text but for the
#      header line, and the same assembly.
#   9. legacy interface files (`import X` finding X.i and X.u; fixtures in
#      Scc/Test/u/iface): importers see X.i, the program is built from X.u.
#      a. accept_*.u: accepted (`--check-only` silent, exit 0), and `--emit-w`
#         and `-S` are byte-identical to a copy of the fixtures without any
#         `.i` file; accept_unused.u imports interfaces that disagree with
#         their modules but calls only the blocks that agree: accepted today,
#         refused once an interface is checked against its module;
#         accept_split.u finds Split.i and impl/Split.u in different
#         directories (accepted by design);
#      b. each n*_*.u: exit 1, standard error equal to n*_*.err, nothing on
#         standard output (n4_noimpl.u compiled with `-S`, the others with
#         `--check-only`): a private block called (n1), a call matching the
#         interface but not the module (n2), a block the interface names and
#         the module lacks (n3), an interface without a module (n4), an import
#         cycle (n5), the private block of a split pair (n7), a unit-mode
#         header line in a legacy interface (n8);
#      c. sampled library programs (a crypto test, a frame test, a ping test):
#         `--emit-w` and `-S` with the modules' `.i` files equal those of a
#         copy of the sources without them.  hello.u (checks 1-4) already
#         imports lib/Print.u through lib/Print.i.
set -u

ARCH=x64
while [ $# -gt 0 ]; do
  case "$1" in
    --arch) ARCH="$2"; shift 2 ;;
    *) echo "usage: $0 [--arch x64|arm]" >&2; exit 2 ;;
  esac
done
case "$ARCH" in x64|arm) ;; *) echo "unknown arch $ARCH" >&2; exit 2 ;; esac

ROOT=$(cd "$(dirname "$0")/../.." && pwd)
cd "$ROOT" || exit 2
SCC=${SCC:-$ROOT/.lake/build/bin/scc}
U=Scc/Test/u
WORK="$ROOT/.lake/scc-utwins/$ARCH"
rm -rf "$WORK"; mkdir -p "$WORK"
fail=0
bad() { echo "FAIL: utwins ($ARCH): $*"; fail=1; }
inc() { [ "$1" = hello ] && echo "-I $U/lib"; }

for t in ret0 handoff hello; do
  # 1. --emit-w is sce's output
  # shellcheck disable=SC2046
  "$SCC" --arch "$ARCH" $(inc $t) --emit-w "$WORK/$t.w" -S "$U/$t.u" >"$WORK/$t.u.s" 2>"$WORK/$t.u.err" \
    || bad "$t.u: exit $? ($(head -3 "$WORK/$t.u.err"))"
  cmp -s "$WORK/$t.w" "$U/$t.w" || bad "$t.u: --emit-w differs from $U/$t.w"
  # 2. the same assembly as the checked-in core text
  "$SCC" --arch "$ARCH" -S "$U/$t.w" >"$WORK/$t.w.s" 2>"$WORK/$t.w.err" || bad "$t.w: exit $?"
  cmp -s "$WORK/$t.u.s" "$WORK/$t.w.s" || bad "$t: scc -S $t.u differs from scc -S $t.w"
  # 3. --check-only: silent success on both inputs
  for f in "$U/$t.u" "$U/$t.w"; do
    # shellcheck disable=SC2046
    out=$("$SCC" --arch "$ARCH" $(case "$f" in *.u) inc $t ;; esac) --check-only "$f" 2>&1); rc=$?
    [ $rc -eq 0 ] && [ -z "$out" ] || bad "--check-only $f: exit $rc: $out"
  done
done

# 4. native spawn and the imported extern: the same assembly as the original tests
for t in ret0 handoff hello; do
  "$SCC" --arch "$ARCH" -S "Scc/Test/$t.w" >"$WORK/$t.orig.s" 2>/dev/null || bad "Scc/Test/$t.w: exit $?"
  cmp -s "$WORK/$t.u.s" "$WORK/$t.orig.s" || bad "$t: scc -S $U/$t.u differs from scc -S Scc/Test/$t.w"
done

# 5. rejections: placed diagnostics
for f in "$U"/reject_*.u; do
  [ -e "$f" ] || continue
  e="${f%.u}.err"
  "$SCC" --arch "$ARCH" --check-only "$f" >"$WORK/rej.out" 2>"$WORK/rej.err"; rc=$?
  [ $rc -eq 1 ] || bad "$f: exit $rc (expected 1)"
  [ -s "$WORK/rej.out" ] && bad "$f: standard output not empty"
  cmp -s "$WORK/rej.err" "$e" || bad "$f: standard error differs from $e: $(head -3 "$WORK/rej.err")"
done

# 6. warnings: placed like the errors, the program accepted
for f in "$U"/warn_*.u; do
  [ -e "$f" ] || continue
  e="${f%.u}.err"
  "$SCC" --arch "$ARCH" --check-only "$f" >"$WORK/warn.out" 2>"$WORK/warn.err"; rc=$?
  [ $rc -eq 0 ] || bad "$f: exit $rc (expected 0)"
  [ -s "$WORK/warn.out" ] && bad "$f: standard output not empty"
  cmp -s "$WORK/warn.err" "$e" || bad "$f: standard error differs from $e: $(head -3 "$WORK/warn.err")"
done

# 7. the .u-only options on a .w input
for opt in "-I $U/lib" "--emit-w $WORK/x.w"; do
  # shellcheck disable=SC2086
  "$SCC" --arch "$ARCH" $opt --check-only Scc/Test/ret0.w >/dev/null 2>"$WORK/opt.err"; rc=$?
  [ $rc -eq 2 ] || bad "$opt with a .w input: exit $rc (expected 2)"
  case "$opt" in
    -I*) want="scc: -I needs a .u input" ;;
    *) want="scc: --emit-w needs a .u or .unit input" ;;
  esac
  head -1 "$WORK/opt.err" | cmp -s - <(echo "$want") || bad "$opt with a .w input: $(head -1 "$WORK/opt.err")"
done

# 8. literals (`Scc.UBytes`): bytes.u and its hand expansion bytes_hand.u give the
#    same core text (but for the header line) and the same assembly
"$SCC" --arch "$ARCH" --emit-w "$WORK/bytes.w" -S "$U/bytes.u" >"$WORK/bytes.s" 2>"$WORK/bytes.err" \
  || bad "bytes.u: exit $? ($(head -3 "$WORK/bytes.err"))"
"$SCC" --arch "$ARCH" --emit-w "$WORK/bytes_hand.w" -S "$U/bytes_hand.u" >"$WORK/bytes_hand.s" 2>"$WORK/bytes_hand.err" \
  || bad "bytes_hand.u: exit $? ($(head -3 "$WORK/bytes_hand.err"))"
cmp -s <(tail -n +2 "$WORK/bytes.w") <(tail -n +2 "$WORK/bytes_hand.w") \
  || bad "bytes.u: core text differs from bytes_hand.u's"
cmp -s "$WORK/bytes.s" "$WORK/bytes_hand.s" || bad "bytes.u: assembly differs from bytes_hand.u's"

# 9. legacy interface files
I=$U/iface
noi() { # copy directories (relative to the root) into $1 without their .i files
  local dst=$1; shift
  for d in "$@"; do mkdir -p "$dst/$d"; cp -r "$d/." "$dst/$d/"; done
  find "$dst" -name '*.i' -delete
}
NOI="$WORK/noi"
noi "$NOI" "$I" wifi/crypto wifi/frame Scc/Test/ping
same_out() { # name cwd-relative-dir args...: --emit-w and -S here and in $NOI
  local name=$1 cwd=$2; shift 2
  (cd "$ROOT/$cwd" && "$SCC" --arch "$ARCH" --emit-w "$WORK/$name.i.w" -S "$@" >"$WORK/$name.i.s" 2>"$WORK/$name.i.err") \
    || bad "$name: exit $? ($(head -3 "$WORK/$name.i.err"))"
  (cd "$NOI/$cwd" && "$SCC" --arch "$ARCH" --emit-w "$WORK/$name.noi.w" -S "$@" >"$WORK/$name.noi.s" 2>"$WORK/$name.noi.err") \
    || bad "$name without .i: exit $? ($(head -3 "$WORK/$name.noi.err"))"
  cmp -s "$WORK/$name.i.w" "$WORK/$name.noi.w" || bad "$name: --emit-w differs without the .i files"
  cmp -s "$WORK/$name.i.s" "$WORK/$name.noi.s" || bad "$name: -S differs without the .i files"
}
#  a. accepted
for t in accept_num accept_unused accept_split; do
  out=$("$SCC" --arch "$ARCH" -I "$I/impl" --check-only "$I/$t.u" 2>&1); rc=$?
  [ $rc -eq 0 ] && [ -z "$out" ] || bad "--check-only $I/$t.u: exit $rc: $out"
  same_out "$t" . -I "$I/impl" "$I/$t.u"
done
#  b. refused
for f in "$I"/n*_*.u; do
  [ -e "$f" ] || continue
  e="${f%.u}.err"
  case "$f" in */n4_*) mode=-S ;; *) mode=--check-only ;; esac
  "$SCC" --arch "$ARCH" -I "$I/impl" "$mode" "$f" >"$WORK/if.out" 2>"$WORK/if.err"; rc=$?
  [ $rc -eq 1 ] || bad "$f: exit $rc (expected 1)"
  [ -s "$WORK/if.out" ] && bad "$f: standard output not empty"
  cmp -s "$WORK/if.err" "$e" || bad "$f: standard error differs from $e: $(head -3 "$WORK/if.err")"
done
#  c. sampled library programs
same_out crypto_test_hmac . -I wifi/crypto -I wifi/frame wifi/crypto/test_hmac.u
same_out frame_test_rsn . -I wifi/frame -I wifi/crypto wifi/frame/test_rsn.u
same_out ping_t_ring Scc/Test/ping t_ring.u

if [ $fail -eq 0 ]; then echo "utwins ($ARCH): all passed"; fi
exit $fail
