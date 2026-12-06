#!/bin/bash
# Litmus suite for the WeakCore lowering table (`../README.md`, `README.md`
# here): every row of the table, in the combinations lowered programs use,
# on AArch64 (`isaLSE2`) and x64 (TSO).
#
#   core              x64                    AArch64
#   load / load acq   mov / mov              ldr / ldar, ldapr (RCpc)
#   store / store rel mov / mov              str / stlr
#   cas p/acq/rel/ar  lock cmpxchg           cas / casa / casl / casal
#   fence st / full   nothing / mfence       dmb st / dmb sy
#   casPair, ldp/stp  cmpxchg16b, movdqa     casp*, LSE2 ldp/stp
#
# Parts:
# - `aarch64/`: diycross7 families (MP, SB, LB, S, R, 2+2W, IRIW, WRC, ISA2
#   over the table's orderings, and CAS as the writer's release or the
#   reader's acquire), then the hand-written tests in `aarch64/hand/`
#   (Treiber push/pop shapes, failing CAS controls, `LDAPR` vs `LDAR`, SB
#   through CAS), copied in. The barriers are spelt as scc emits them,
#   `DMB SY` for `fence full` and `DMB ST` for `fence st` (file names
#   `dmb.sy`, `dmb.st`): Arm ARM DDI 0487 M.d, C6.2.150, gives the `ISH`,
#   `OSH` and `NSH` options the same behavior as `SY` (and `ISHST` etc. as
#   `ST`) and deprecates them, and the pinned model below agrees
#   (`ArmARM-M.d/aarch64fences.cat`: `dmb.full = DMB.NSH | DMB.ISH |
#   DMB.OSH | DMB.SY`).
# - `x64/`: diycross7 families (plain `mov`, `mfence`, `xchg`), then the
#   hand-written tests in `x64/hand/` (`lock cmpxchg`), copied in. Kraken
#   reads AT&T (`lock cmpxchgq %rbx,(x)`); herd 7.58's X86_64 grammar has
#   `cmpxchg` with the memory operand first (`I_CMPXCHG effaddr COMMA reg`,
#   `lib/X86_64Parser.mly`), so herd runs on a twin of each test with the
#   two operands of `cmpxchg` swapped (same semantics: memory destination,
#   register source, comparand in `rax`).
# - Not generated: `aarch64/lse2/` (`.litmus.lse2`, FEAT_LSE2 pairs, which
#   herd does not model) and the vector tests in `x64/` that carry a
#   `.litmus.hand` (`cmpxchg16b`, `movdqa`, which herd 7.58 rejects). Their
#   oracles are hand-argued in `README.md`; this script never touches them.
#
# herd7's output on each test is cached as `<test>.litmus.herd` (`Time` and
# `Hash` lines removed). Any `Flag` line herd prints is kept; no test here
# prints one. `litmus_tests.py` accepts only the flags it lists and reports
# any other as a mismatch.
#
# Both models are pinned by content (`../../herdpin.sh`), from the install
# under BIN, not the binary's compiled-in libdir: AArch64 runs the Arm ARM
# M.d model (`aarch64/ArmARM-M.d`: `aarch64fences.cat` md5 192516e3... and a
# manifest digest over all its `.cat` files), x64 runs `x86tso-mixed.cat`
# (md5 79d9937d..., and md5s for every file it includes); herd gets `-I` and
# `-model` for both, and the script stops if any digest differs.
#
# Usage: gen.sh <herdtools7 install/bin dir>
set -euo pipefail
BIN=${1:?herdtools7 bin dir}
TOP=$(cd "$(dirname "$0")" && pwd)
. "$TOP/../../herdpin.sh"
herdpin_version "$BIN/herd7"
herdpin_aarch64 "$BIN/../share/herdtools7/herd"
herdpin_x64 "$BIN/../share/herdtools7/herd"

# ---------------------------------------------------------------- AArch64
DST=$TOP/aarch64
diy() {  # <arch> <family name> <edge alternatives...>
  # diycross7 exits 0 after `Fatal error: Bad edge` (no test written), so its
  # output is checked too: a family that vanishes is an error.
  local log
  log=$(cd "$DST" && "$BIN/diycross7" -arch "$@" 2>&1) \
    || { echo "diycross7 failed: $*: $log" >&2; exit 1; }
  case "$log" in
    *Fatal*|*"produced 0 tests"*) echo "diycross7 failed: $*: $log" >&2; exit 1 ;;
  esac
  rm -f "$DST/@all"
}
gen() { diy AArch64 -name "$@"; }  # <family name> <edge alternatives...>

WW=PodWWPL,DMB.STdWW,DMB.SYdWW,PodWW          # str;stlr  str;dmb st;str  dmb sy  plain
RR=PodRRAP,PodRRQP,DpAddrdR,PodRR             # ldar;ldr  ldapr;ldr  addr dep  plain
WR=PodWRLA,PodWRLQ,DMB.SYdWR,DMB.STdWR,PodWR  # stlr;ldar  stlr;ldapr (RCpc)  dmb sy  dmb st  plain
RW=PodRWAP,PodRWQP,PodRWPL,DMB.STdRW,PodRW    # ldar;str  ldapr;str  ldr;stlr  dmb st  plain
gen MP   $WW Rfe $RR Fre
gen SB   $WR Fre $WR Fre
gen LB   $RW Rfe $RW Rfe
gen S    PodWWPL,DMB.STdWW,DMB.SYdWW Rfe PodRWAP,PodRWQP,DpDatadW,PodRW Wse
gen R    PodWWPL,DMB.STdWW,DMB.SYdWW Wse PodWRLA,PodWRLQ,DMB.SYdWR,DMB.STdWR Fre
gen 2+2W PodWWPL,DMB.STdWW,DMB.SYdWW Wse PodWWPL,DMB.STdWW,DMB.SYdWW Wse
gen IRIW Rfe PodRRAP,PodRRQP,DMB.SYdRR,PodRR Fre Rfe PodRRAP,PodRRQP,DMB.SYdRR,PodRR Fre
gen WRC  Rfe PodRWPL,PodRWQP,DpDatadW Rfe PodRRAP,PodRRQP,DpAddrdR Fre
gen ISA2 PodWWPL,DMB.STdWW Rfe PodRWQL,PodRWAL Rfe PodRRQP,PodRRAP,DpAddrdR Fre
# CAS as the writer's release (`MPcw`: str; cas/casl/casal) and as the
# reader's acquire (`MPcr`: cas/casa/casal; ldr). diy cannot put a CAS's read
# at the end of an `Fre`, so SB through CAS is in `hand/`.
gen MPcw PodWR Amo.CasPL,Amo.CasAL,Amo.Cas Rfe PodRRAP,PodRRQP,DpAddrdR,PodRR Fre
gen MPcr PodWWPL,DMB.STdWW Rfe Amo.CasAP,Amo.CasAL,Amo.Cas PodWR Fre

cp "$DST"/hand/*.litmus "$DST"/

n=0
for t in "$DST"/*.litmus; do
  ( herdpin_run "$BIN/herd7" "${HERD_AARCH64[@]}" "$t" 2>/dev/null || true ) \
    | sed '/^Time /d; /^Hash=/d' > "$t.herd"
  n=$((n+1))
done
echo "lowering/aarch64: $n tests"

# -------------------------------------------------------------------- x64
DST=$TOP/x64
genx() { diy X86_64 -name "$@"; }  # <family name> <edge alternatives...>
# `fence st` lowers to nothing: TSO keeps W->W, R->R, R->W in order;
# `fence full` is `mfence`, the only W->R order; `xchg` (diy's `A` write) and
# `lock cmpxchg` (hand/) are locked, hence full fences too. `PodWRANa` is an
# `xchg` write then a plain read (diycross7 7.58 also took `PodWRAP`, which
# 7.58+1 rejects).
genx MP   PodWW Rfe PodRR Fre
genx SB   PodWR,MFencedWR,PodWRANa Fre PodWR,MFencedWR,PodWRANa Fre
genx LB   PodRW Rfe PodRW Rfe
genx S    PodWW Rfe PodRW Wse
genx R    PodWW Wse PodWR,MFencedWR,PodWRANa Fre
genx 2+2W PodWW Wse PodWW Wse
genx IRIW Rfe PodRR Fre Rfe PodRR Fre
genx WRC  Rfe PodRW Rfe PodRR Fre
genx ISA2 PodWW Rfe PodRW Rfe PodRR Fre
genx RWC  Rfe PodRR Fre PodWR,MFencedWR Fre

cp "$DST"/hand/*.litmus "$DST"/

TWIN=$(mktemp -d)
trap 'rm -rf "$TWIN"' EXIT
n=0
for t in "$DST"/*.litmus; do
  [ -e "$t.hand" ] && continue
  b=$(basename "$t")
  sed 's/\(cmpxchg[bwlq]\{0,1\}\)  *\(%[a-z0-9]*\) *, *\(([^)]*)\)/\1 \3,\2/g' "$t" > "$TWIN/$b"
  ( herdpin_run "$BIN/herd7" "${HERD_X64[@]}" "$TWIN/$b" 2>/dev/null || true ) \
    | sed '/^Time /d; /^Hash=/d' > "$t.herd"
  n=$((n+1))
done
echo "lowering/x64: $n tests with a herd oracle"
{
  echo "generated with $("$BIN/herd7" -version)"
  herdpin_oracle_aarch64
  herdpin_oracle_x64
} > "$TOP/ORACLE.txt"
