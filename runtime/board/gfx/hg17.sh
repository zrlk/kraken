#!/bin/sh
# HG-17: render-engine work under execlists with the GuC disabled.
#
# Usage: sudo sh hg17.sh
#
# Run it twice, once per boot: first a default boot (GuC submission, the
# control), then a boot with i915.enable_guc=0 added to the kernel command
# line in GRUB (execlists). Each run installs the stock IGT tests if they are
# missing, records the GPU state, runs three IGT render-engine tests, records
# the state again and writes hg17-<mode>-<UTC stamp>.tar.gz in the current
# directory. It only reads the machine, apart from the apt install and its own
# output.

set -u

PKG=igt-gpu-tools-tests
GUC_PARAM=/sys/module/i915/parameters/enable_guc
# Bound in seconds for each IGT test. HG17_TEST_TIMEOUT exists only to test
# this script with stub binaries; do not set it on the board.
TMO=${HG17_TEST_TIMEOUT:-300}

case ${1:-} in
-h | --help)
  sed -n '2,12p' "$0"
  exit 0
  ;;
esac

if [ "$(id -u)" -ne 0 ]; then
  echo "hg17: run as root: sudo sh $0" >&2
  exit 1
fi

# 1. Which boot this is.
GUC=$(cat "$GUC_PARAM" 2>/dev/null)
if [ "$GUC" = 0 ]; then MODE=execlists; else MODE=default; fi
[ -n "$GUC" ] || echo "hg17: cannot read $GUC_PARAM (is i915 loaded?)"
echo "hg17: enable_guc=${GUC:-?}: this is the $MODE boot"

# 2. The IGT tests. The live image keeps nothing across a reboot, so this
# normally installs them again in every boot.
installed() { dpkg -s "$PKG" 2>/dev/null | awk '/^Status:/ && / installed$/ {f=1} END {exit !f}'; }
install_pkg() { apt-get update && apt-get install -y "$PKG"; }
if ! installed; then
  echo "hg17: installing $PKG"
  if ! install_pkg; then
    echo "hg17: install failed; enabling the universe component and retrying"
    add-apt-repository -y universe && install_pkg
  fi
fi
if ! installed; then
  echo "hg17: STOP: package $PKG is not installed. Nothing was run." >&2
  echo "hg17: send the output of: apt-cache search igt-gpu-tools" >&2
  exit 2
fi
VERSION=$(dpkg -s "$PKG" | awk '/^Version:/ {print $2}')

find_bin() { dpkg -L "$PKG" 2>/dev/null | awk -v n="/$1" 'substr($0, length($0) - length(n) + 1) == n {print; exit}'; }
GPGPU=$(find_bin gem_gpgpu_fill)
RCOPY=$(find_bin gem_render_copy)
for b in "$GPGPU" "$RCOPY"; do
  if [ -z "$b" ] || [ ! -x "$b" ]; then
    echo "hg17: STOP: $PKG $VERSION does not provide gem_gpgpu_fill and gem_render_copy" >&2
    echo "hg17: (found: '${GPGPU}' '${RCOPY}'). Nothing was run; send this output." >&2
    exit 2
  fi
done

STAMP=$(date -u +%Y%m%d-%H%M%S)
NAME=hg17-$MODE-$STAMP
# The current directory may be read-only (for example the boot stick): then
# write to the invoking user's home directory.
BASE=$PWD
if ! mkdir -p "$BASE/$NAME" 2>/dev/null; then
  BASE=
  [ -n "${SUDO_USER:-}" ] && BASE=$(getent passwd "$SUDO_USER" | awk -F: '{print $6}')
  [ -n "$BASE" ] || BASE=/root
  echo "hg17: $PWD is not writable; writing to $BASE"
  mkdir -p "$BASE/$NAME" || exit 1
fi
OUT=$BASE/$NAME
cd "$OUT" || exit 1

log() { echo "$*" | tee -a hg17.log; }
# Kernel log lines that report a GPU hang, an engine or GT reset or an error
# state. Matched on the lowered line at word starts, so that "changed" and
# "preset" do not count (awk has no \b).
HANGRE='(^|[^a-z])hang|(^|[^a-z])reset|error state'

# 3. State before the tests.
log "hg17: $MODE boot, $PKG $VERSION, $(date -u)"
{
  echo "cmdline=$(cat /proc/cmdline)"
  echo "enable_guc=$GUC"
  echo "tainted=$(cat /proc/sys/kernel/tainted)"
  echo "igt=$PKG $VERSION"
  for a in heartbeat_interval_ms preempt_timeout_ms timeslice_duration_ms; do
    for f in /sys/class/drm/card*/engine/rcs0/$a; do
      [ -r "$f" ] && echo "rcs0 $a=$(cat "$f") ($f)"
    done
  done
} >pre.txt
DMESG_LINES=$(dmesg 2>/dev/null | wc -l)
dmesg 2>&1 | awk 'tolower($0) ~ /i915|guc|huc|dmc/' >dmesg-pre.txt
cat /sys/kernel/debug/dri/*/gt*/uc/guc_info 2>/dev/null >guc_info.txt

# 4. The tests, all on the render engine (RCS0).
run_test() { # name, command...
  n=$1
  shift
  log "hg17: running $*"
  timeout -k 10 "$TMO" "$@" >"$n.txt" 2>&1
  rc=$?
  echo "exit=$rc" >>"$n.txt"
  case $rc in
  0) v=PASS ;;
  98) v="FAIL (exit 98)" ;;
  77) v="SKIP (exit 77)" ;;
  124 | 137) v="TIMEOUT (${TMO} s)" ;;
  *) v="rc=$rc" ;;
  esac
  printf '%-26s %s\n' "$n" "$v" >>verdict.txt
  log "hg17: $n: $v"
}
: >verdict.txt
run_test gpgpu-basic "$GPGPU" --run-subtest basic
run_test gpgpu-offset-16x16 "$GPGPU" --run-subtest offset-16x16
# -a is required: without it gem_render_copy checks two pixels and compares
# the destination with itself, so it cannot fail on wrong pixels; -a compares
# every pixel with the reference.
run_test rcopy-linear "$RCOPY" -a --run-subtest linear

# 5. State after the tests.
dmesg 2>&1 | awk 'tolower($0) ~ /i915|guc|huc|gpu hang|reset|error/' >dmesg-post.txt
dmesg 2>/dev/null | tail -n +"$((DMESG_LINES + 1))" |
  awk 'tolower($0) ~ /i915|drm|igt|guc|huc|hang|reset|error/' >dmesg-new.txt
for f in /sys/class/drm/card*/error; do
  [ -r "$f" ] && { echo "== $f"; head -n 5 "$f"; }
done >error.txt 2>&1
echo "tainted=$(cat /proc/sys/kernel/tainted)" >post.txt

# With enable_guc=0 i915 does not print its "submission enabled|disabled"
# line at all, so the parameter itself is the evidence there.
has_line() { awk -v re="$1" 'tolower($0) ~ re {f=1} END {exit !f}' dmesg-pre.txt; }
WARN=
if has_line 'submission enabled'; then
  SUBV=enabled
  [ "$MODE" = execlists ] &&
    WARN="WARNING: enable_guc=0 but dmesg reports GuC submission enabled: the GRUB edit did not take effect."
elif [ "$MODE" = execlists ]; then
  SUBV="disabled (enable_guc=0; GuC not used)"
elif has_line 'submission disabled'; then
  SUBV=disabled
else
  SUBV="not reported by dmesg"
fi
HANG=no
awk -v re="$HANGRE" 'tolower($0) ~ re {f=1} END {exit !f}' dmesg-new.txt && HANG=yes
awk '/^== /{next} NF {if ($0 !~ /[Nn]o error state collected/) f=1} END {exit !f}' error.txt && HANG=yes
{
  echo "GuC submission:            $SUBV"
  echo "hang or reset seen:        $HANG"
  [ -z "$WARN" ] || echo "$WARN"
} >>verdict.txt
log "hg17: done $(date -u)"

# 6. One tarball to send back.
cd .. || exit 1
tar -czf "$NAME.tar.gz" "$NAME" || exit 1

echo
echo "Wrote $PWD/$NAME.tar.gz"
echo
echo "HG-17 verdict, $MODE boot (enable_guc=${GUC:-?}):"
cat "$NAME/verdict.txt"
echo
if [ "$MODE" = default ]; then
  echo "Next: copy the tarball off the board, reboot, press e in GRUB, append ' i915.enable_guc=0' to the linux line, press F10, and run 'sudo sh hg17.sh' again."
else
  echo "Done: copy the tarball off the board and send both tarballs; reboot normally to revert."
fi
