#!/bin/sh
# Validate the model's declared expectations against the official ARM and
# x86-TSO memory models.
#
# This closes the loop that used to be open.  Previously each test was written
# twice -- as `Instr` lists in WeakMem.lean and as assembly here -- with nothing
# forcing the two to describe the same test.  Now:
#
#   WeakMem.lean  --emit-->  litmus/{aarch64,x86_64}/*.litmus  --herd7-->  verdicts
#                 --emit-->  litmus/{aarch64,x86_64}/expected.txt
#                                          |
#                                          +--> compared here
#
# so the assembly herd7 checks is generated from the same `Instr` lists the
# model executes, and `expected.txt` is generated from the same `archAllows` /
# `states` fields the model is tested against.  A disagreement between the model
# and the architecture can no longer hide behind two descriptions that have
# quietly drifted apart.
#
# litmus/{aarch64,x86_64,aarch64-pair,aarch64-wide}/ are GENERATED from
# WeakMem.lean.  Do not hand-edit them; edit the `Litmus` values and re-run this
# script.
#
# litmus/gen/, litmus/gen-x86/ and litmus/aarch64-lse2/ are NOT.  The first two
# came out of `diy7' -- AArch64 and x86-64 respectively -- are checked in as
# source, and `emit' does not touch them.  Their
# expected.txt is herd7's answer rather than the model's claim, so for those two
# groups this script re-derives the oracle rather than validating a prediction.
#
# litmus/aarch64-lse2/ is hand-written rather than diy7-generated, but has the
# same standing: it probes a property of the *model file*
# cats/aarch64-lse2.cat, not of WeakMem.lean, so its expected.txt is likewise
# herd7's answer and this script is what keeps that answer honest.
#
# litmus/aarch64-acq/ is hand-written with herd7's answer as expected.txt, the
# same standing as aarch64-lse2 but under the unmodified M.d aarch64.cat.
#
# Which model, exactly.  The AArch64 groups are checked against one fixed
# edition of the Arm ARM's model, ArmARM-M.d, as shipped in herdtools7's
# library (aarch64/ArmARM-M.d/), not against herd's top-level development
# aarch64.cat: the model file is named by absolute path and its directory is
# given with -I, so that its `include's (and the `include "aarch64.cat"' of
# cats/aarch64-pair.cat and cats/aarch64-lse2.cat) resolve in that edition.
# herd7 is run from a fresh empty directory, with absolute test paths, so that
# no stray .cat file in the current directory can stand in for a library file.
# Before anything runs, the script checks the exact `herd7 -version' string and
# a digest over the model directory's .cat files (names and contents), and the
# same for the top-level library the x86 models include.  There is no default
# herd7: HERD must be set, so that a missing build fails loudly instead of
# falling back silently to another release.  HERD may be relative or a name on
# PATH; it is made absolute before the script changes directory.  HERDLIB is
# unset, so that herd7's library search path is only what is named here.  To
# check against another herd7 or edition on purpose, set the expected version,
# the model directory and the digests explicitly (the variables below).
#
# Exits nonzero on any mismatch, so it is usable as a test.
#
# Usage:
#   HERD=$HOME/.local/herd-master/bin/herd7 ./check-herd.sh              # all eight groups
#   HERD=... ./check-herd.sh aarch64      # just one
#   HERD=... ./check-herd.sh gen gen-x86  # re-derive the two diy7 oracles

set -e
# herd7 reads HERDLIB for its default library directory; the pinned -I
# directories below take precedence over it, but leave nothing to chance.
unset HERDLIB
if [ -z "$HERD" ]; then
  echo "HERD is not set; set HERD=/path/to/herd7 (no default, no fallback;" >&2
  echo "the verdicts were last checked with herdtools7 master, see below)" >&2
  exit 1
fi
# Make HERD absolute (relative to the caller's directory, or found on PATH)
# before any cd; the herd7 runs below happen in a fresh empty directory.
h=$(command -v -- "$HERD" 2>/dev/null) || h=
if [ -z "$h" ] || [ ! -f "$h" ] || [ ! -x "$h" ]; then
  echo "herd7 not found at $HERD" >&2
  exit 1
fi
HERD=$(cd "$(dirname -- "$h")" && pwd)/$(basename -- "$h")
LEAN=${LEAN:-$HOME/.elan/bin/lean}
# Pins: the exact herd7 build, and digests over the two library directories.
EXPECT_HERD_VERSION=${EXPECT_HERD_VERSION:-"7.58+1, Rev: ad8e24e26eaaea14bf19bb40dee3ff2ce241c4ba"}
EXPECT_MD_DIGEST=${EXPECT_MD_DIGEST:-a493815b0230e60e2dfd7192ad2f17e48b509b735297f70477c60a37484fec6f}
EXPECT_SHARE_DIGEST=${EXPECT_SHARE_DIGEST:-cead107d9a917ea7c1d62de356915e9b830cf3a8e2a4640e1089ac3e65a7ab9c}
v=$("$HERD" -version 2>&1 | head -1)
if [ "$v" != "$EXPECT_HERD_VERSION" ]; then
  echo "herd7 at $HERD reports '$v', expected '$EXPECT_HERD_VERSION'" >&2
  exit 1
fi
# Where herd7's bundled .cat files live; our x86 model `include's several.
SHARE=${SHARE:-$(dirname "$HERD")/../share/herdtools7/herd}
# The AArch64 model edition (see the header).
AARCH64_MODEL_DIR=${AARCH64_MODEL_DIR:-$SHARE/aarch64/ArmARM-M.d}
for dir in "$SHARE" "$AARCH64_MODEL_DIR"; do
  if [ ! -d "$dir" ]; then echo "herd library directory $dir not found" >&2; exit 1; fi
done
SHARE=$(cd "$SHARE" && pwd -P)
MD=$(cd "$AARCH64_MODEL_DIR" && pwd -P)

# sha256 over "name  sha256(content)" lines of a directory's .cat files, in C order.
catdigest() {
  (cd "$1" && for f in $(ls ./*.cat | LC_ALL=C sort); do
     printf '%s  %s\n' "$(basename "$f")" "$(sha256sum < "$f" | cut -d' ' -f1)"
   done) | sha256sum | cut -d' ' -f1
}

d=$(catdigest "$MD")
if [ "$d" != "$EXPECT_MD_DIGEST" ]; then
  echo "AArch64 model directory $MD: .cat digest $d, expected $EXPECT_MD_DIGEST" >&2
  exit 1
fi
s=$(catdigest "$SHARE")
if [ "$s" != "$EXPECT_SHARE_DIGEST" ]; then
  echo "herd library $SHARE: .cat digest $s, expected $EXPECT_SHARE_DIGEST" >&2
  exit 1
fi
echo "herd7: $HERD ($v)"
echo "AArch64 model: $MD/aarch64.cat (.cat digest $d)"
echo "library: $SHARE (.cat digest $s)"

ROOT=$(cd "$(dirname "$0")" && pwd -P)

# Regenerate, so a stale .litmus file can never be what gets checked.
(cd "$ROOT" && "$LEAN" --run WeakMem.lean emit litmus)

# Outputs go to a fresh temporary directory; herd7 runs in an empty one below it.
OUT=$(mktemp -d "${TMPDIR:-/tmp}/check-herd.XXXXXX")
if [ -z "$KEEP_OUT" ]; then trap 'rm -rf "$OUT"' EXIT; else echo "outputs kept in $OUT"; fi
mkdir "$OUT/run"
cd "$OUT/run"

status=0
for a in ${*:-aarch64 x86_64 aarch64-pair aarch64-lse2 aarch64-wide gen gen-x86 aarch64-acq}; do
  # aarch64, gen and aarch64-acq use the Arm ARM M.d model unchanged.  x86
  # does not: neither x86tso.cat nor x86tso-mixed.cat places `rmw' in its
  # ordering relation, so both admit two concurrent swaps of one location each
  # reading the other's value.  cats/x86tso-mixed-rmw.cat is the bundled mixed
  # model with `rmw' added to `lob', transcribed from aarch64's `aob'; see the
  # header comment there.  -I supplies the bundled files it
  # includes.
  #
  # aarch64-pair needs both a different model and `-variant mixed'.  Stock
  # aarch64.cat decomposes a CASP into independent per-word events and lets a
  # *successful* one partially commit; cats/aarch64-pair.cat adds two axioms
  # that stop it.  `-variant mixed' is not optional -- herd7 rejects a pair
  # access outright without it -- and it must NOT be applied to the plain
  # `aarch64' and `gen' groups, which is the whole reason this is a separate
  # directory.  Its `include "aarch64.cat"' resolves in the M.d directory (-I).
  #
  # aarch64-lse2 is the same arrangement one step further out.  Both of
  # cats/aarch64-pair.cat's axioms are stated over `range(rmw)', so they say
  # nothing about a plain LDP/STP; cats/aarch64-lse2.cat drops that restriction
  # to model FEAT_LSE2, under which an aligned LDP/STP that does not cross a
  # 16-byte boundary is single-copy atomic.  It likewise needs `-variant mixed'
  # (same reason: pair accesses), and it likewise must not be the model for any
  # other group -- aarch64-pair.cat's header explains at length why it declines
  # to make this change, and that refusal is only meaningful if the two models
  # stay separate files checked against separate directories.
  #
  # `gen' and `gen-x86' run the other way round (as does `aarch64-lse2', for
  # the different reason given above).  The four emitted directories are
  # emitted from WeakMem.lean and their expected.txt is what *the model*
  # claims; herd7 is the thing being asked to agree.  They were produced by
  # diy7, which knows nothing about this model, and their expected.txt is what
  # *herd7* says.  Re-deriving it here is what lets gate item 30 compare the
  # model against a checked-in file in five seconds instead of re-running herd7
  # every time: the file is a cache of this command, and this command is how the
  # cache is invalidated.  A herd7 upgrade that changes a verdict shows up here.
  #
  # `gen-x86' gets the same model as `x86_64', and unlike when this directory
  # was first written that is no longer a free choice.  The eleven `Exch'
  # tests are RMW cycles, so the axiom cats/x86tso-mixed-rmw.cat adds does
  # fire, and it changes the answer: stock x86tso.cat reports 5 states for
  # Exch+rmw-pos where this file reports 3, the two extra being outcomes in
  # which a swap reads from a write that is coherence-after the swap's own.
  # The verdict is Never either way, so a run that compared only verdicts
  # would see nothing.
  case "$a" in
    x86_64|gen-x86) model="-I $SHARE -model $ROOT/cats/x86tso-mixed-rmw.cat" ;;
    aarch64-pair)
      model="-I $MD -model $ROOT/cats/aarch64-pair.cat -variant mixed" ;;
    aarch64-lse2)
      model="-I $MD -model $ROOT/cats/aarch64-lse2.cat -variant mixed" ;;
    aarch64-wide)
      model="-I $MD -model $ROOT/cats/aarch64-lse2.cat -variant mixed" ;;
    *)   model="-I $MD -model $MD/aarch64.cat" ;;
  esac

  # shellcheck disable=SC2086
  "$HERD" $model "$ROOT"/litmus/"$a"/*.litmus 2>&1 |
    awk '/^States [0-9]+$/ { s = $2 }
         /^Observation / { print $2, ($3 == "Never" ? "forbidden" : "allowed"), s }' |
    sort > "$OUT/herd-actual-$a.txt"
  sort "$ROOT/litmus/$a/expected.txt" > "$OUT/herd-expected-$a.txt"

  n=$(wc -l < "$OUT/herd-expected-$a.txt")
  if diff -u "$OUT/herd-expected-$a.txt" "$OUT/herd-actual-$a.txt" \
       > "$OUT/herd-diff-$a.txt"; then
    echo "$a: $n tests agree with herd7 (verdict and state count)"
  else
    echo "$a: MISMATCH between WeakMem.lean and herd7"
    echo "  (- expected by WeakMem.lean, + reported by herd7)"
    sed -n '3,$p' "$OUT/herd-diff-$a.txt" | sed 's/^/  /'
    status=1
  fi
done

exit $status
