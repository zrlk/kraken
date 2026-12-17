#!/usr/bin/env bash
# Tests of Scc/Test/certify.sh: its verdict and exit status on x64 `ret0`
# (certified with --instantiate, placement decided without; the theorem over
# `Accepted1` with `prog_mainFrame1`, and with CERTIFY_X64_FRAGMENT=0 the one
# over `Accepted0`), on x64 `ifsub1` (certified, outside `Accepted0`), on two damaged copies of that executable (a truncated
# file; `scc_rt_heap`'s symbol size patched to 0), on a program outside the
# certified fragment (non-tail recursion) and on arm `ret0` (`ld.lld`'s
# default link: `.rodata` below the code, a build-id note; certified with
# --instantiate, placement decided without), and -v on x64 `ret0` (the
# command trace names scc and `lake env lean`; the verdict, up to time and
# memory, and the status are those without -v), and hello1 on both ISAs (the
# registry; cases below), and hello (the registry: certified on arm, on x64
# when its theorem's module is in the checkout; cases below), and a program with a device
# declaration (scc accepts it with a warning, and its --cert refuses it), and a program scc refuses
# (a device extern in a plain block), and a `spawnI` program (no proved
# theorem for a spawning program: not certifiable), and a program using the comparison form `iflt`
# (outside the certified fragments: not certifiable), and a program using `cas` (outside the
# proved fragment: not certifiable), and --granule (cases at the
# end).  `lake` from `$LAKE`, default
# `lake`.  Prints one line per case and exits 1 when a case differs.
#
# The record of the programs correct by theorem: every case expecting 0 at run.sh's link (with
# --instantiate, without --elf and --granule) on a program `Scc/Test/T.w` that passes adds
# `ARCH T`; at the end the script prints them per ISA, and writes them with the revision and the
# date to .lake/certify/theorem_record (read by Scc/Test/run.sh's summary).
#
# Parallel runs: CERTIFY_TEST_PAR (default 4) cases at once, CERTIFY_TEST_PAR=1 the cases one after
# another, as before. certify.sh's work directory is fixed per (arch, program[, -granule]), so the
# cases on one work directory, and the checks that read it, form a lane run in the script's order;
# the lanes run in parallel, the longest first, at most CERTIFY_TEST_PAR at once, and no certify.sh
# starts while MemAvailable is below CERTIFY_TEST_MINAVAIL_GB (default 20) GiB. The other steps
# (links, the linker matrix's tool probes and checks) run first, in order, as before. The output is
# the serial run's, line for line, in its order (times and memory aside); a step that does not run,
# or does not print its one result line, is a failure. Bookkeeping: .lake/certify/ctpar/ (`times`:
# each lane's wall seconds). First of all (before any step uses scc or the package), it must be
# built: `lake build --no-build` of every target certify.sh builds (CTP_UNION, checked against
# certify.sh), else one serial build.
# Parallel runs need bash 5.1 or later (`wait -n -p`).
set -u
ROOT=$(cd "$(dirname "$0")/../.." && pwd)
cd "$ROOT"
C=Scc/Test/certify.sh
N=.lake/certify/neg
fails=0
# The verdict-0 record (see the header): one file per passing case, so that parallel lanes do not
# share a file.
V0=.lake/certify/v0
rm -rf "$V0"; mkdir -p "$V0"

PAR=${CERTIFY_TEST_PAR:-4}
MINGB=${CERTIFY_TEST_MINAVAIL_GB:-20}
case "$PAR$MINGB" in *[!0-9]*) echo "certify_test: CERTIFY_TEST_PAR and CERTIFY_TEST_MINAVAIL_GB: integers" >&2; exit 2 ;; esac
[ "$PAR" -ge 1 ] || { echo "certify_test: CERTIFY_TEST_PAR must be at least 1" >&2; exit 2; }
# The targets certify.sh builds (its `build` calls; checked below), built before the lanes start.
CTP_UNION="scc scc_x64 scc_arm Scc.Cert.Elf Scc.Cert.SrcTerm Scc.Cert.X64 Scc.Cert.OutStageX64 \
Scc.Cert.E2EX64 Scc.Cert.SpawnX64 Scc.Cert.Arm Scc.Cert.OutStageA64 Scc.Cert.E2EA64 Scc.Cert.SpawnA64 \
Spike.Lib.LowerX64.Correct1 Spike.Lib.LowerA64.Correct1 Spike.Lib.LowerX64.CorrectFinal \
Spike.Lib.LowerA64.CorrectFinal Scc.Frontend Scc.Lower.Spec2 Spike.Test.X64Hello1FinalC \
Spike.Test.A64Hello1FinalCA Spike.Test.Cert.X64Hello1Cert Spike.Test.Cert.A64Hello1Cert \
Spike.Test.WakeLinkedX64Root Spike.Test.WakeLinkedA64Root Spike.Test.HelloLinkedX64Root \
Spike.Test.HelloLinkedA64Root Scc.Lower.Spec3 Spike.Lib.LowerX64.G1Closed3Final \
Spike.Lib.LowerA64.G1Closed3Final Spike.Lib.LowerX64.G1Closed3PostFinal \
Spike.Lib.LowerA64.G1Closed3PostFinal Scc.Cert.ElfBytesX64 Scc.Cert.ElfBytesA64"
P=.lake/certify/ctpar
slot=0; SCMD=(); SLANE=(); SONE=(); LKEYS=(); declare -A LIDX=() LW=()
if [ "$PAR" -gt 1 ]; then
  # The record pass: this script's output goes to slot files, a slot of its own for each lane step.
  rm -rf "$P"; mkdir -p "$P"
  # Build first, before the record pass uses scc or the package (in the serial run the first
  # case's certify.sh builds them): one serial build unless all is up to date; no lane builds.
  u=(); for t in $CTP_UNION; do
    [ "$t" = Spike.Test.HelloLinkedX64Root ] && [ ! -f Spike/Test/HelloLinkedX64Root.lean ] && continue
    u+=("$t"); done
  if ! "${LAKE:-lake}" build --no-build "${u[@]}" >"$P/preflight.log" 2>&1; then
    echo "certify_test: building first (lake build, LEAN_NUM_THREADS=1; log: $P/prebuild.log)" >&2
    ( date '+start %T.%N'; env LEAN_NUM_THREADS=1 "${LAKE:-lake}" build "${u[@]}"; r=$?; date '+end %T.%N'
      exit $r ) >"$P/prebuild.log" 2>&1 ||
      echo "certify_test: that build failed (log: $P/prebuild.log); the cases report it" >&2
  fi
  exec 3>&1 4>&2 >"$P/0.out" 2>&1
  # Every target certify.sh's `build` calls name (literal, or a variable's literal values, or
  # `${V%SUFFIX}TAIL` of them) must be in CTP_UNION.
  miss=$(python3 - "$C" $CTP_UNION <<'EOF'
import re, sys
src = open(sys.argv[1]).read()
union = set(sys.argv[2:])
def vals(v):
    out = []
    for a, b in re.findall(r'\b' + v + r'=(?:"([^"]*)"|([^\s;"]+))', src):
        out += (a or b).split()
    return out
want, calls = set(), 0
for m in re.finditer(r'^\s*build "[^"]*" "[^"]*" (.*?)\s*(?:\|\|.*|\\)?$', src, re.M):
    calls += 1
    for tok in m.group(1).split():
        tok = tok.strip('"')
        v = re.fullmatch(r'\$\{?(\w+)\}?', tok)
        if not v:
            want.add(tok)
            continue
        for t in vals(v.group(1)):
            d = re.fullmatch(r'\$\{(\w+)%([^}]*)\}(\S*)', t)
            if d:
                want.update(u[:len(u) - len(d.group(2))] + d.group(3)
                            for u in vals(d.group(1)) if u.endswith(d.group(2)) and '$' not in u)
            elif '$' in t:
                want.add('?' + t)
            else:
                want.add(t)
print(' '.join(sorted(want - union)) if calls >= 5 else '? (fewer than 5 build calls found)')
EOF
  )
  if [ -n "$miss" ]; then
    echo "FAIL certify_test: certify.sh builds targets not in CTP_UNION (not built first): $miss"
    fails=$((fails+1))
  fi
fi
# lane DIR ONE WEIGHT CMD...: CMD is a step of work directory DIR's lane (ONE = 1: it prints one
# result line; WEIGHT: its share of the lane's length, for the order). CERTIFY_TEST_PAR=1: run now.
lane() {
  local k=$1 one=$2 w=$3 c; shift 3
  [ "$PAR" = 1 ] && { "$@"; return; }
  printf -v c ' %q' "$@"
  [ -n "${CERTIFY_X64_FRAGMENT+x}" ] && c="CERTIFY_X64_FRAGMENT=$(printf %q "$CERTIFY_X64_FRAGMENT")$c"
  [ -n "${LIDX[$k]+x}" ] || { LIDX[$k]=${#LKEYS[@]}; LKEYS+=("$k"); LW[$k]=0; }
  LW[$k]=$(( LW[$k] + w ))
  SCMD[++slot]=$c; SLANE[$slot]=${LIDX[$k]}; SONE[$slot]=$one
  exec >"$P/$((++slot)).out" 2>&1
}
# No certify.sh starts while MemAvailable is below CERTIFY_TEST_MINAVAIL_GB (parallel runs only).
memgate() {
  [ "$PAR" = 1 ] && return 0
  local m
  while m=$(awk '/^MemAvailable:/ {print int($2 / 1048576)}' /proc/meminfo 2>/dev/null) &&
        [ -n "$m" ] && [ "$m" -lt "$MINGB" ]; do sleep 15; done
}

run() { # expected-status expected-verdict-prefix args...: a step of its work directory's lane
  [ "$PAR" = 1 ] && { run_now "$@"; return; }
  local a=x64 g="" p="" i=3 w=0
  while [ $i -le $# ]; do
    case "${!i}" in
      --arch) i=$((i+1)); a=${!i} ;; --elf) i=$((i+1)) ;; --granule) g=-granule ;; -*) ;; *) p=${!i} ;;
    esac; i=$((i+1))
  done
  p=${p##*/}; p=${p%.w}
  case "$1:$2" in 0:*|10:*|3:*"placeOKAt fails"*) w=1 ;; esac
  case "$p:$1" in hello1:*|wake:0|hello:0) w=0 ;; esac
  lane "$a/$p$g" 1 $w run_now "$@"
}
# v0rec status args...: a passing case with status 0 at run.sh's link on Scc/Test/T.w goes in
# the verdict-0 record.
v0rec() {
  local want=$1 a=x64 p="" inst=0; shift
  [ "$want" = 0 ] || return 0
  while [ $# -gt 0 ]; do
    case "$1" in
      --arch) a=$2; shift ;; --elf|--granule) return 0 ;; --instantiate) inst=1 ;; -*) ;; *) p=$1 ;;
    esac; shift
  done
  [ $inst = 1 ] || return 0
  case "$p" in Scc/Test/*.w) ;; *) return 0 ;; esac
  p=${p#Scc/Test/}; case "$p" in */*) return 0 ;; esac
  : >"$V0/$a.${p%.w}"
}
run_now() {
  local want=$1 pre=$2; shift 2
  local out rc
  memgate
  out=$(bash "$C" "$@" 2>&1); rc=$?
  out=$(printf '%s\n' "$out" | tail -n 1)
  case "$out" in
    *": $pre"*) [ "$rc" = "$want" ] && { echo "ok   $*: $out"; v0rec "$want" "$@"; return; } ;;
  esac
  echo "FAIL $* (status $rc, want $want, '$pre'): $out"; fails=$((fails+1))
}

run 0 "certified" --instantiate Scc/Test/ret0.w
# x64 instantiates the theorem over `Accepted1` with `main`'s frame bound.
thm() { local k=${2#.lake/certify/}; lane "${k%/*}" 1 0 thm_now "$@"; } # in the post file's lane
thm_now() { # case, post file, expected theorem, expected frame-bound flag (1/0), [configuration (config)]
  local t=$1 f=$2 want=$3 hfr=$4 cfg=${5:-config} n
  n=$(grep -c "^theorem prog_mainFrame1 " "$f" 2>/dev/null)
  if grep -Eq "^  Spike\.Lib\.Lower(X64|A64)\.$want \(cfg := $cfg\)" "$f" && [ "$n" = "$hfr" ]; then
    echo "ok   $t: $want"
  else echo "FAIL $t: not $want (prog_mainFrame1: $n)"; fails=$((fails+1)); fi
}
thm "x64 ret0" .lake/certify/x64/ret0/ret0.post.lean x64_scc_correctE_text_closedAt1 1
run 0 "certified" --instantiate Scc/Test/ifsub1.w
thm "x64 ifsub1" .lake/certify/x64/ifsub1/ifsub1.post.lean x64_scc_correctE_text_closedAt1 1
# An `Accepted0` program without `MainFrame1Ok` takes the theorem over
# `Accepted0` (forced: no `Accepted0` program found has a frame above 4096
# bytes; `maxAdds0` checked `+`s give 4064, evidence only, not a proof).
CERTIFY_X64_FRAGMENT=0 run 0 "certified" --instantiate Scc/Test/ret0.w
# The path taken is in T.post.lean's header.
hdr() {
if grep -q '^-- certify.sh: theorem path: closedAt fallback ' .lake/certify/x64/ret0/ret0.post.lean; then
  echo "ok   x64 ret0, CERTIFY_X64_FRAGMENT=0: header names the closedAt fallback"
else echo "FAIL x64 ret0, CERTIFY_X64_FRAGMENT=0: header does not name the closedAt fallback"; fails=$((fails+1)); fi
}
lane x64/ret0 1 0 hdr
thm "x64 ret0, CERTIFY_X64_FRAGMENT=0" .lake/certify/x64/ret0/ret0.post.lean x64_scc_correctE_text_closedAt 0
run 10 "placement decided" Scc/Test/ret0.w
rm -rf "$N"; mkdir -p "$N"
mkneg() { # the damaged copies of x64 ret0's executable (its lane)
cp .lake/certify/x64/ret0/ret0 "$N/good"
head -c 12288 "$N/good" >"$N/trunc"
python3 - "$N/good" "$N/heap0" <<'EOF'
import struct, sys
b = bytearray(open(sys.argv[1], 'rb').read())
shoff, = struct.unpack_from('<Q', b, 0x28)
shentsize, shnum = struct.unpack_from('<HH', b, 0x3a)
sh = [struct.unpack_from('<IIQQQQIIQQ', b, shoff + i * shentsize) for i in range(shnum)]
done = False
for s in sh:
    if s[1] != 2:  # SHT_SYMTAB
        continue
    strtab = sh[s[6]]
    for off in range(s[4], s[4] + s[5], 24):
        name, = struct.unpack_from('<I', b, off)
        p = strtab[4] + name
        if bytes(b[p:b.index(0, p)]) == b'scc_rt_heap':
            struct.pack_into('<Q', b, off + 16, 0)
            done = True
assert done, 'scc_rt_heap not found'
open(sys.argv[2], 'wb').write(b)
EOF
}
lane x64/ret0 0 0 mkneg
run 1 "failed: the ELF reader refuses ret0: truncated" --elf "$ROOT/$N/trunc" Scc/Test/ret0.w
run 1 "failed: the ELF reader refuses ret0: scc_rt_heap has size 0" --elf "$ROOT/$N/heap0" Scc/Test/ret0.w
run 3 "not certifiable" Scc/Test/deeprec.w
# Programs scc refuses: certify.sh fails at its first step, with scc's diagnostic (a device
# declaration: scc accepts the program with a warning but `--cert` refuses it, status 2, before
# the warning, `Scc/Cli.lean`; the acceptance and the warning are devpage.sh's device_decl case;
# a device extern in a plain block, refused as an extern call; a plain spawn with
# index arguments, refused by WeakCore's checker).  A `spawnI`
# program is accepted and lowered as a spawn; its certificate states `placeOK2`, and no compiler
# theorem covers a spawning program but the registry's wake and hello.
for A in x64 arm; do
  run 1 "failed: scc: scc: a program with a device declaration is not certified yet (--cert, --cert-fails, --blocks, --code and --granule are not available)" \
    --arch $A Scc/Test/devpage/device_decl.w
  run 1 "failed: scc: reject_devext.w:4:3: error: an extern call is not in the accepted fragment" \
    --arch $A Scc/Test/reject_devext.w
  run 1 "failed: scc: reject_spawnidx.w:4:1: error: type error in 'par': spawn: a spawn takes no index arguments" \
    --arch $A Scc/Test/reject_spawnidx.w
  run 3 "not certifiable: no proved theorem for a program that takes its thread id or spawns" \
    --arch $A --instantiate Scc/Test/spawni.w
  # The comparison form `iflt` is lowered but outside the certified fragments (`Spec1`/`Spec2`
  # refuse it): no compiler theorem is instantiated for a program that uses it.
  run 3 "not certifiable: outside the certified fragment (not Scc.Lower.Accepted1; no proved theorem for this program/text)" \
    --arch $A --instantiate Scc/Test/iflt1.w
  # `cas` is lowered but outside the proved fragment: no correctness theorem covers a program
  # that uses it.
  run 3 "not certifiable: outside the certified fragment (not Scc.Lower.Accepted1; no proved theorem for this program/text)" \
    --arch $A --instantiate Scc/Test/cas_lock.w
done
# The closed3 path for run.sh's corpus (certify.sh's header): `call1`, `chain5` (`Accepted1` with
# calls, `mainRetOk`) and `hello1L` (below) certified at run.sh's link, both ISAs, with the theorem
# named in T.post.lean; and arm `ifsub1` (closedAt1), so that each ISA's record holds the same
# programs.
thmG() { local k=${2#.lake/certify/}; lane "${k%/*}" 1 0 thmG_now "$@"; } # in the post file's lane
thmG_now() { # case, post file, expected theorem[, its configuration (default config)]
  if grep -Eq "^  Spike\.Lib\.Lower(X64|A64)\.$3 ${4:-config} prog_hobj placeCfg prog_src" "$2" 2>/dev/null; then
    echo "ok   $1: $3"
  else echo "FAIL $1: not $3"; fails=$((fails+1)); fi
}
for A in x64 arm; do
  I=${A/arm/a64}
  for p in call1 chain5; do
    run 0 "certified" --arch $A --instantiate Scc/Test/$p.w
    thmG "$A $p" .lake/certify/$A/$p/$p.post.lean ${I}_scc_correctE_text_closed3
  done
done
run 0 "certified" --arch arm --instantiate Scc/Test/ifsub1.w
run 10 "placement decided" --arch arm Scc/Test/ret0.w
run 0 "certified" --arch arm --instantiate Scc/Test/ret0.w
# Programs that take their thread id and spawn: `placeOK2At` decided
# (`Scc/Cert/Spawn*.lean`), no theorem to instantiate.
for A in x64 arm; do
  run 10 "placement decided" --arch $A Scc/Test/wake.w
  run 10 "placement decided" --arch $A Scc/Test/hello.w
done
# wake (the registry's entry), both ISAs: certified at run.sh's link.
run 0 "certified" --arch arm --instantiate Scc/Test/wake.w
run 0 "certified" --arch x64 --instantiate Scc/Test/wake.w

# hello1 (the registry), both ISAs: certified at run.sh's link and at a link moved by the
# linker (--elf); exit 3 naming the component at a link above 4 GiB (A1); exit 3 for hello1.w
# with one byte changed (`13` -> `12`: no proved theorem). `hello1L.w`, an `Accepted2` program
# with `mainRetOk` (so `Accepted3a`), is certified on the closed3 path.
sed 's/let n = 13/let n = 12/' Scc/Test/hello1.w >"$N/hello1.w"
cmp -s Scc/Test/hello1.w "$N/hello1.w" && { echo "FAIL hello1 variant: unchanged"; fails=$((fails+1)); }
for a in x64 arm; do
  s=Scc/Test/elf/hello1${a/arm/a64}/hello1.s
  if [ $a = x64 ]; then
    as -o "$N/h1.o" "$s" && ld -static -Ttext-segment=0x800000 -o "$N/h1_${a}_moved" "$N/h1.o" \
      && ld -static -Ttext-segment=0x100000000 -o "$N/h1_${a}_high" "$N/h1.o"
  else
    for b in moved:0x800000 high:0x100000000; do
      clang --target=aarch64-linux-gnu -march=armv8.4-a -nostdlib -static -fuse-ld=lld \
        -Wl,--image-base=${b#*:} -o "$N/h1_${a}_${b%%:*}" "$s"
    done
  fi
  run 0 "certified" --arch $a --instantiate Scc/Test/hello1.w
  run 0 "certified" --arch $a --instantiate --elf "$ROOT/$N/h1_${a}_moved" Scc/Test/hello1.w
  run 3 "not certifiable: placeOKAt fails at the executable's layout (component A1" \
    --arch $a --instantiate --elf "$ROOT/$N/h1_${a}_high" Scc/Test/hello1.w
  run 0 "certified" --arch $a --instantiate Scc/Test/hello1L.w
  thmG "$a hello1L" .lake/certify/$a/hello1L/hello1L.post.lean ${a/arm/a64}_scc_correctE_text_closed3
  run 3 "not certifiable: outside the certified fragment (not Scc.Lower.Accepted1; no proved theorem" \
    --arch $a --instantiate "$N/hello1.w"
done

# The closed3 path (`Scc.Lower.Accepted3a` with `Scc.Lower.mainRetOk`), both ISAs: `units/ring.w`
# (tail calls between blocks; `main` ends `let a = f(40)  ret a`) is certified; the same program with
# `main` ending `let b = a + 1  ret b` is `Accepted3a` but not `mainRetOk` (the theorem's coverage
# condition), exit 3 naming it; without --instantiate, ring.w's placement is decided (exit 10: the
# placement-only file imports `Scc.Lower.Spec3` for `prog_accepted3a`). At a link above 4 GiB
# (--elf, scc's own output linked with `.text` at 0x100000000, as hello1's high case above),
# `placeOKAt` fails at component A1 (exit 3): the closed3 path refuses a moved link too.
sed 's/^  ret a$/  let b = a + 1\n  ret b/' Scc/Test/units/ring.w >"$N/ring_noret.w"
cmp -s Scc/Test/units/ring.w "$N/ring_noret.w" && { echo "FAIL ring variant: unchanged"; fails=$((fails+1)); }
for a in x64 arm; do
  if "$ROOT/.lake/build/bin/scc" --arch $a -o "$N/ring_$a.s" Scc/Test/units/ring.w; then
    if [ $a = x64 ]; then
      as -o "$N/ring_x64.o" "$N/ring_x64.s" && ld -static -Ttext-segment=0x100000000 -o "$N/ring_x64_high" "$N/ring_x64.o"
    else
      clang --target=aarch64-linux-gnu -march=armv8.4-a -nostdlib -static -fuse-ld=lld \
        -Wl,--image-base=0x100000000 -o "$N/ring_arm_high" "$N/ring_arm.s"
    fi || { echo "FAIL ring $a: high link"; fails=$((fails+1)); }
  else echo "FAIL ring $a: scc"; fails=$((fails+1)); fi
  run 0 "certified" --arch $a --instantiate Scc/Test/units/ring.w
  thmG "$a units/ring" .lake/certify/$a/ring/ring.post.lean ${a/arm/a64}_scc_correctE_text_closed3
  # after thmG: the high case rewrites ring.post.lean in the same work directory
  run 3 "not certifiable: placeOKAt fails at the executable's layout (component A1" \
    --arch $a --instantiate --elf "$ROOT/$N/ring_${a}_high" Scc/Test/units/ring.w
  run 10 "placement decided" --arch $a Scc/Test/units/ring.w
  run 3 "not certifiable: outside the certified fragments (Scc.Lower.Accepted3a but not Scc.Lower.mainRetOk" \
    --arch $a --instantiate "$N/ring_noret.w"
done

# hello (the registry's entry): certified on arm at its theorem's link (`.text` and `.rodata`
# placed as `Scc/Test/elf/helloa64/hello`); exit 3 at arm's default `ld.lld` link (--elf: not
# the theorem's executable) and for hello.w with one byte changed (`13` -> `12`: no proved
# theorem). On x64, certified at run.sh's link and exit 3 at a link moved by the linker (--elf:
# not the theorem's executable) when `Spike/Test/HelloLinkedX64Root.lean` is in the checkout;
# else exit 3 in both (no proved theorem: the module is not in this checkout).
run 0 "certified" --arch arm --instantiate Scc/Test/hello.w
clang --target=aarch64-linux-gnu -march=armv8.4-a -nostdlib -static -fuse-ld=lld \
  -o "$N/hello_arm_default" Scc/Test/elf/helloa64/hello.s
run 3 "not certifiable: no proved theorem at this executable's layout" \
  --arch arm --instantiate --elf "$ROOT/$N/hello_arm_default" Scc/Test/hello.w
mkdir -p "$N/hv"
sed 's/let n = 13/let n = 12/' Scc/Test/hello.w >"$N/hv/hello.w"
cmp -s Scc/Test/hello.w "$N/hv/hello.w" && { echo "FAIL hello variant: unchanged"; fails=$((fails+1)); }
run 3 "not certifiable: no proved theorem for a program that takes its thread id" \
  --arch arm --instantiate "$N/hv/hello.w"
as -o "$N/hello_x64.o" Scc/Test/elf/hellox64/hello.s \
  && ld -static -Ttext-segment=0x800000 -o "$N/hello_x64_moved" "$N/hello_x64.o"
if [ -f Spike/Test/HelloLinkedX64Root.lean ]; then
  run 0 "certified" --arch x64 --instantiate Scc/Test/hello.w
  run 3 "not certifiable: no proved theorem at this executable's layout" \
    --arch x64 --instantiate --elf "$ROOT/$N/hello_x64_moved" Scc/Test/hello.w
else
  X64NO="not certifiable: no proved theorem for a program that takes its thread id or spawns (hello on x64: \
Spike/Test/HelloLinkedX64Root.lean is not in this checkout"
  run 3 "$X64NO" --arch x64 --instantiate Scc/Test/hello.w
  run 3 "$X64NO" --arch x64 --instantiate --elf "$ROOT/$N/hello_x64_moved" Scc/Test/hello.w
fi

# The linker matrix (--elf): hello1 (the registry), ret0 (`Accepted0`) and ifsub1 (`Accepted1`,
# outside `Accepted0`), each linked from its listing by every linker at hand. x64: GNU ld (bfd),
# gold and ld.lld at their defaults. arm: only ld.lld links AArch64 here (no aarch64 binutils), so
# the layout varies instead: lld's default, the 3-pin of `Scc/Test/a64link.sh`, and the image above
# 4 GiB. Each case is certified or refused with a named reason, never anything else:
#   - gold puts `.rodata` in the executable PT_LOAD: the reader refuses (exit 1);
#   - x64 ld.lld places `.text` right after `.rodata`, at the listing's alignment (1), so whether
#     the code base is 16-aligned depends on lld's default section order (`.rodata` before
#     `.text`) and on the size of `.rodata`, which changes with the runtime and the tables. The
#     expected verdict of each x64 ld.lld case is therefore taken from readelf's code base
#     (`textcheck.py --layout`; printed with the verdict): 16-aligned, certified (wake: exit 3, no
#     proved theorem at that layout); else the reader refuses (`wfB`, exit 1). The x64 ld.lld
#     cases (hello1, ret0, ifsub1, wake) must include at least one of each, or the step fails, so
#     the matrix cannot quietly settle on one verdict. The refusal message is also checked word
#     for word on a link misaligned on purpose (`ld.lld -z separate-code -Ttext` at 0x203008);
#   - arm above 4 GiB: `placeOKAt` fails, component A1 (exit 3).
# The expected verdicts were recorded with GNU ld (GNU Binutils for Debian) 2.47, GNU gold (GNU
# Binutils for Debian 2.44) 1.16, Debian LLD 21.1.8 and Debian clang version 21.1.8 (the versions in
# use are printed first). A linker (ld.bfd, ld.gold, ld.lld) or the AArch64 clang (`A64_CC`, which
# links with ld.lld) that is not installed skips every case that needs it, with a SKIP line and a
# count. A skipped case is a failure unless CERTIFY_TEST_SKIP_MISSING=1, so a missing or misnamed
# tool cannot pass silently. A tool that is installed must give the verdicts below.
# Every case goes through --elf, also those linked as run.sh links them (bfd, lld's default).
# Two harness-only checks (certify.sh itself does not compare `.text` with the listing, and its
# verdicts do not depend on these): what the ELF reader reads (`.text`, `.rodata`, `.data`'s base)
# equals what readelf reads, for every executable the reader accepts (a difference is a FAIL: a
# misread); and `.text` equals the assembled listing outside the relocated fields
# (`Scc/Test/textcheck.py`; a difference is printed as TEXT DIFFERS and is a FAIL, as is an x86-64
# relocation type textcheck.py does not know, which it reports as DIFFERENT rather than mask).
. Scc/Test/a64link.sh
L=$N/lm; mkdir -p "$L"
LAKE=${LAKE:-lake}
SCC="$ROOT/.lake/build/bin/scc"
textdiff=0
declare -A LMT=([bfd]=ld.bfd [gold]=ld.gold [lld]=ld.lld [clang]="${A64_CC%% *}") LMSKIP=()
lmhas() { # tool (clang: the AArch64 link, `A64_CC`, which also needs ld.lld)
  command -v "${LMT[$1]}" >/dev/null 2>&1 && { [ "$1" != clang ] || lmhas lld; }
}
lmneed() { # tool: true when it is installed; else one more case skipped for it
  lmhas "$1" && return 0
  LMSKIP[$1]=$(( ${LMSKIP[$1]:-0} + 1 )); return 1
}
lmname() { if [ "$1" = clang ]; then echo "${LMT[clang]} or ld.lld (A64_CC)"; else echo "${LMT[$1]}"; fi; }
for t in bfd gold lld clang; do
  if lmhas $t; then echo "info linker matrix: ${LMT[$t]}: $(${LMT[$t]} --version 2>&1 | head -n 1)"
  else echo "SKIP linker matrix: $(lmname $t) not found (its cases are skipped; counts at the end)"; fi
done
tcheck() { # object executable
  local r; r=$(python3 Scc/Test/textcheck.py "$1" "$2"); case "$r" in
    same:*) echo "ok   .text of $2 = its listing's: ${r#same: }" ;;
    *) echo "TEXT DIFFERS: $2: $r"; textdiff=$((textdiff+1)); fails=$((fails+1)) ;;
  esac
}
lmexes=() lmok=0 lmno=0
lmlo() { # executable: readelf's code base (`textcheck.py --layout`), or -1
  local w; w=$(python3 Scc/Test/textcheck.py --layout "$1") && set -- $w && [ "$1" = code ] \
    && echo "$2" || echo -1
}
lmcase() { # tool arch prog link-name expected-status expected-verdict-prefix
  lmneed "$1" || return 0
  local a=$2 p=$3 n=$4 e="$L/$3.$2.$4"
  tcheck "$L/$p.$a.o" "$e"
  run "$5" "$6" --arch "$a" --instantiate --elf "$ROOT/$e" "Scc/Test/$p.w"
  [ "$5" = 1 ] || lmexes+=("$e")
}
for p in hello1 ret0 ifsub1; do
  "$SCC" --arch x64 -o "$L/$p.x64.s" "Scc/Test/$p.w" && as -o "$L/$p.x64.o" "$L/$p.x64.s" \
    && "$SCC" --arch arm -o "$L/$p.arm.s" "Scc/Test/$p.w" \
    || { echo "FAIL linker matrix: $p: scc or as"; fails=$((fails+1)); continue; }
  for l in bfd gold lld; do
    lmhas $l || continue
    ${LMT[$l]} -static -o "$L/$p.x64.$l" "$L/$p.x64.o" || { echo "FAIL $p: ld.$l"; fails=$((fails+1)); }
  done
  if lmhas clang; then
    $A64_CC -Wno-unused-command-line-argument -c -o "$L/$p.arm.o" "$L/$p.arm.s" \
      && $A64_CC -o "$L/$p.arm.default" "$L/$p.arm.s" \
      && $A64_CC $A64_PIN -o "$L/$p.arm.pin" "$L/$p.arm.s" \
      && $A64_CC -Wl,--image-base=0x100000000 -o "$L/$p.arm.high" "$L/$p.arm.s" \
      || { echo "FAIL $p: arm link"; fails=$((fails+1)); }
  fi
  lmcase bfd x64 $p bfd 0 "certified"
  lmcase gold x64 $p gold 1 "failed: the ELF reader refuses $p: .rodata: its PT_LOAD has flags 5, not 4"
  if lmhas lld; then
    lo=$(lmlo "$L/$p.x64.lld")
    if [ $((lo % 16)) = 0 ]; then
      echo "info x64 ld.lld $p: code.lo $lo, 16-aligned: expect certified"; lmok=$((lmok+1))
      lmcase lld x64 $p lld 0 "certified"
    else
      echo "info x64 ld.lld $p: code.lo $lo, not 16-aligned: expect the wfB refusal"; lmno=$((lmno+1))
      lmcase lld x64 $p lld 1 "failed: the ELF reader refuses $p: the layout is not well-formed (wfB): code.lo $lo is not 16-aligned"
    fi
  else lmneed lld; fi
  lmcase clang arm $p default 0 "certified"
  lmcase clang arm $p pin 0 "certified"
  lmcase clang arm $p high 3 "not certifiable: placeOKAt fails at the executable's layout (component A1"
done
# The reader against readelf, on every executable above it accepts; and the refusal message's
# conjuncts against `wfB` (`Link.wfBWhy Λ = [] ↔ Link.wfB Λ`): `[]` and true on each accepted
# layout, and on hello1 linked by x64 ld.lld with `.text` misaligned on purpose (refused by `wfB`)
# exactly the message naming the alignment conjunct, not "out of step". One `lake env lean`.
lmwf=() lmmislo=
if lmneed lld; then
  lmlink() { "$@" || { echo "FAIL linker matrix: $*"; fails=$((fails+1)); }; }
  lmlink ld.lld -static -z separate-code -Ttext=0x203008 -o "$L/hello1.x64.lldmis" "$L/hello1.x64.o"
  lmmislo=$(lmlo "$L/hello1.x64.lldmis")
  if [ "$lmmislo" = 2109448 ]; then
    echo "info x64 ld.lld hello1 misaligned: code.lo $lmmislo: expect the wfB refusal"
    lmwf=("$L/hello1.x64.lldmis")
    run 1 "failed: the ELF reader refuses hello1: the layout is not well-formed (wfB): code.lo 2109448 is not 16-aligned" \
      --arch x64 --instantiate --elf "$ROOT/$L/hello1.x64.lldmis" Scc/Test/hello1.w
  else echo "FAIL linker matrix: misaligned hello1 link: code.lo '$lmmislo', want 2109448"; fails=$((fails+1)); fi
fi
if [ $(( ${#lmexes[@]} + ${#lmwf[@]} )) -gt 0 ]; then
  { echo "import Scc.Cert.Elf"; echo "open Scc.Cert"; echo "#eval show IO Unit from do"
    for e in ${lmexes[@]+"${lmexes[@]}"} ${lmwf[@]+"${lmwf[@]}"}; do
      echo "  match Elf.elfParts (← IO.FS.readBinFile \"$e\") with"
      echo "  | .error r => IO.println s!\"$e: refused: {r}\""
      printf '  | .ok l => do\n    IO.println s!"%s: code {l.code.lo} {l.code.size} ' "$e"
      echo 'rodata {l.rodata.lo} {l.rodata.size} data {l.data.lo}"'
      printf '    IO.println s!"%s: wf {Link.wfB l.toLayout} {Link.wfBWhy l.toLayout}"\n' "$e"
    done; } >"$L/read.lean"
  "$LAKE" env lean "$L/read.lean" >"$L/read.out" 2>&1
  for e in ${lmexes[@]+"${lmexes[@]}"}; do
    got=$(sed -n "s|^$e: code |code |p" "$L/read.out"); want=$(python3 Scc/Test/textcheck.py --layout "$e")
    if [ "$got" = "$want" ]; then echo "ok   reader = readelf on $e: $got"
    else echo "FAIL reader on $e: '$got', readelf: '$want'"; fails=$((fails+1)); fi
    wf=$(sed -n "s|^$e: wf ||p" "$L/read.out")
    if [ "$wf" = "true []" ]; then echo "ok   wfB and wfBWhy agree on $e: $wf"
    else echo "FAIL wfB/wfBWhy on $e: '$wf', want 'true []'"; fails=$((fails+1)); fi
  done
  for e in ${lmwf[@]+"${lmwf[@]}"}; do
    r=$(sed -n "s|^$e: refused: ||p" "$L/read.out")
    want="the layout is not well-formed (wfB): code.lo $lmmislo is not 16-aligned"
    if [ "$r" = "$want" ]
    then echo "ok   wfBWhy names the conjunct on $e: $r"
    else echo "FAIL wfBWhy on $e: '$r', want '$want'"; fails=$((fails+1)); fi
  done
fi

# Refusals: wake and hello linked by a linker or at a layout other than their registry entry's
# (exit 3: no proved theorem at that layout, or the reader's refusal), and a dynamic executable or
# PIE (the reader refuses: no PT_INTERP, ET_EXEC only). arm PIE: ld.lld does not link the listing
# as PIE (absolute relocations in `.rodata`), so there is no such executable to refuse. Each case
# needs one tool and is skipped alone when it is not installed.
as -o "$L/wake.x64.o" Scc/Test/elf/wakex64/wake.s \
  || { echo "FAIL refusal cases: as wake"; fails=$((fails+1)); }
lmlink() { "$@" || { echo "FAIL refusal cases: $*"; fails=$((fails+1)); }; }
if lmneed gold; then
  lmlink ld.gold -static -o "$L/wake.x64.gold" "$L/wake.x64.o"
  run 1 "failed: the ELF reader refuses wake: .rodata: its PT_LOAD has flags 5, not 4" \
    --arch x64 --instantiate --elf "$ROOT/$L/wake.x64.gold" Scc/Test/wake.w
fi
if lmneed lld; then
  lmlink ld.lld -static -o "$L/wake.x64.lld" "$L/wake.x64.o"
  # ld.lld's default layout puts .text in the segment after .rodata's, at the file offset
  # that follows .rodata; the listing's .text has alignment 1, so code.lo is 16-aligned only
  # when .rodata's end is (see the linker matrix above): aligned, no proved theorem at that
  # layout (exit 3); else the reader refuses by wfB (exit 1).
  lo=$(lmlo "$L/wake.x64.lld")
  if [ $((lo % 16)) = 0 ]; then
    echo "info x64 ld.lld wake: code.lo $lo, 16-aligned: expect no proved theorem at that layout"
    lmok=$((lmok+1))
    run 3 "not certifiable: no proved theorem at this executable's layout (wake's theorem" \
      --arch x64 --instantiate --elf "$ROOT/$L/wake.x64.lld" Scc/Test/wake.w
  else
    echo "info x64 ld.lld wake: code.lo $lo, not 16-aligned: expect the wfB refusal"; lmno=$((lmno+1))
    run 1 "failed: the ELF reader refuses wake: the layout is not well-formed (wfB): code.lo $lo is not 16-aligned" \
      --arch x64 --instantiate --elf "$ROOT/$L/wake.x64.lld" Scc/Test/wake.w
  fi
  if [ $lmok -gt 0 ] && [ $lmno -gt 0 ]; then
    echo "ok   x64 ld.lld cases: $lmok 16-aligned, $lmno refused by wfB (both verdicts present)"
  else echo "FAIL x64 ld.lld cases: $lmok 16-aligned, $lmno refused by wfB (want at least one of each)"
    fails=$((fails+1)); fi
fi
# wake on x86-64 at a layout other than its theorem's (GNU ld, moved): exit 3.
lmlink ld -static -Ttext-segment=0x800000 -o "$L/wake.x64.moved" "$L/wake.x64.o"
run 3 "not certifiable: no proved theorem at this executable's layout (wake's theorem" \
  --arch x64 --instantiate --elf "$ROOT/$L/wake.x64.moved" Scc/Test/wake.w
if lmneed clang; then
  lmlink $A64_CC -Wl,--image-base=0x800000 -o "$L/wake.arm.moved" Scc/Test/elf/wakea64/wake.s
  run 3 "not certifiable: no proved theorem at this executable's layout (wake's theorem" \
    --arch arm --instantiate --elf "$ROOT/$L/wake.arm.moved" Scc/Test/wake.w
fi
if lmneed clang; then
  lmlink $A64_CC -o "$L/hello.arm.default" Scc/Test/elf/helloa64/hello.s
  run 3 "not certifiable: no proved theorem at this executable's layout (hello's theorem" \
    --arch arm --instantiate --elf "$ROOT/$L/hello.arm.default" Scc/Test/hello.w
fi
if lmneed bfd; then
  lmlink ld.bfd -pie --no-dynamic-linker -o "$L/ret0.x64.pie" "$L/ret0.x64.o" 2>/dev/null
  run 1 "failed: the ELF reader refuses ret0: not an executable (ET_EXEC)" \
    --arch x64 --instantiate --elf "$ROOT/$L/ret0.x64.pie" Scc/Test/ret0.w
fi
if lmneed lld; then
  lmlink ld.lld -dynamic-linker /lib64/ld-linux-x86-64.so.2 --export-dynamic \
    -o "$L/ret0.x64.dyn" "$L/ret0.x64.o"
  run 1 "failed: the ELF reader refuses ret0: unexpected program header type 3" \
    --arch x64 --instantiate --elf "$ROOT/$L/ret0.x64.dyn" Scc/Test/ret0.w
fi
if lmneed clang; then
  lmlink $A64_CC -Wl,-dynamic-linker,/lib/ld-linux-aarch64.so.1,--export-dynamic -o "$L/ret0.arm.dyn" \
    "$L/ret0.arm.s"
  run 1 "failed: the ELF reader refuses ret0: unexpected program header type 3" \
    --arch arm --instantiate --elf "$ROOT/$L/ret0.arm.dyn" Scc/Test/ret0.w
fi
[ "$textdiff" = 0 ] && echo "ok   linker matrix: no linker changed .text outside relocated fields" \
  || echo "FAIL linker matrix: TEXT DIFFERS in $textdiff executables (each counted as a failure above)"
# --granule (the output after the granule pass: its certificate, the `_final` theorem of
# `Spike.Lib.Lower{X64,A64}.CorrectFinal`, and the post file's byte check of the granule words,
# `Scc.Cert.ElfBytes`): ret0 on both ISAs (arm over `Accepted1`; x64 over `Accepted1` with
# `main`'s frame bound, and with CERTIFY_X64_FRAGMENT=0 over `Accepted0`), ifsub1 on x64
# (`Accepted1`, outside `Accepted0`), and ret0's post-pass listing linked by x64 `ld.lld` (--elf;
# the pass aligns `.text` to a granule), and the closed3 path (below). A registry program with
# --granule is not certifiable: the registry's theorems are about the text without the pass.
G=.lake/certify
run 0 "certified" --arch arm --granule --instantiate Scc/Test/ret0.w
thm "arm ret0 --granule" $G/arm/ret0-granule/ret0.post.lean a64_scc_correctE_text_closedAt1_final 0 configW
run 0 "certified" --arch x64 --granule --instantiate Scc/Test/ifsub1.w
thm "x64 ifsub1 --granule" $G/x64/ifsub1-granule/ifsub1.post.lean x64_scc_correctE_text_closedAt1_final 1 configW
CERTIFY_X64_FRAGMENT=0 run 0 "certified" --arch x64 --granule --instantiate Scc/Test/ret0.w
thm "x64 ret0 --granule, CERTIFY_X64_FRAGMENT=0" $G/x64/ret0-granule/ret0.post.lean \
  x64_scc_correctE_text_closedAt_final 0 configW
run 0 "certified" --arch x64 --granule --instantiate Scc/Test/ret0.w
thm "x64 ret0 --granule" $G/x64/ret0-granule/ret0.post.lean x64_scc_correctE_text_closedAt1_final 1 configW
if lmneed lld; then
  ret0g() { # links the post-pass listing (its lane)
  lmlink as -o "$N/ret0g.o" $G/x64/ret0-granule/ret0.s
  lmlink ld.lld -static -o "$N/ret0g.lld" "$N/ret0g.o"
  }
  lane x64/ret0-granule 0 0 ret0g
  run 0 "certified" --arch x64 --granule --instantiate --elf "$ROOT/$N/ret0g.lld" Scc/Test/ret0.w
fi
for a in x64 arm; do
  run 3 "not certifiable: no proved theorem for the post-pass text (--granule" \
    --arch $a --granule --instantiate Scc/Test/hello1.w
done
# --granule on the closed3 path (`Spike.Lib.Lower{X64,A64}.G1Closed3PostFinal`, the `_final`
# theorems at `configW`): hello1L, call1 and chain5, both ISAs.
for A in x64 arm; do
  I=${A/arm/a64}
  for p in hello1L call1 chain5; do
    run 0 "certified" --arch $A --granule --instantiate Scc/Test/$p.w
    thmG "$A $p --granule" $G/$A/$p-granule/$p.post.lean ${I}_scc_correctE_text_closed3_final configW
  done
done
# Refusals on the closed3 --granule path, both ISAs, as on the plain closed3 path above: ring_noret.w
# (Accepted3a, not mainRetOk) is outside the fragments (exit 3); ring.w's post-pass listing linked with
# `.text` at 0x100000000 fails placeOKAt at A1 (exit 3); ring.w without --instantiate is placement
# decided (exit 10); and call1's certified post-pass executable with one byte flipped in what the post
# file's byte check (`Scc.Cert.ElfBytes`) compares fails it (exit 1): the byte at `.text` + 0xfffa, inside
# the first granule's word (at `.text` + 0xfff8, the word `.quad scc_gc_desc - .`), and a byte of `.rodata`.
# Ordinary `.text` bytes are NOT compared (the byte check covers `.rodata` and the granule words only;
# the verdict's "the .text bytes are not compared with the encoding of asm" states this non-claim), so
# no case here flips one.
# Each runs in the lane of the work directory it reuses, after that lane's certified case.
ringg() { # the post-pass ring listing linked high (its lane); $1 = arch
  if "$ROOT/.lake/build/bin/scc" --arch $1 --granule -o "$N/ringg_$1.s" Scc/Test/units/ring.w; then
    if [ $1 = x64 ]; then
      as -o "$N/ringg_x64.o" "$N/ringg_x64.s" && ld -static -Ttext-segment=0x100000000 -o "$N/ringg_x64_high" "$N/ringg_x64.o"
    else
      clang --target=aarch64-linux-gnu -march=armv8.4-a -nostdlib -static -fuse-ld=lld \
        -Wl,--image-base=0x100000000 -o "$N/ringg_arm_high" "$N/ringg_arm.s"
    fi || { echo "FAIL ring --granule $1: high link"; fails=$((fails+1)); }
  else echo "FAIL ring --granule $1: scc"; fails=$((fails+1)); fi
}
flipg() { # call1's post-pass executable with one byte flipped (its lane); $1 = arch, $2 = word | rodata
  local e=$G/$1/call1-granule/call1 sec=.text add=65530 off
  [ $2 = rodata ] && { sec=.rodata; add=16; }
  off=$(readelf -SW "$e" 2>/dev/null | awk -v s=$sec '{sub(/^ *\[ *[0-9]+\] */, "")} $1 == s {print strtonum("0x" $4); exit}')
  # The word case runs first in the lane, right after the certified case: it keeps the executable
  # that case linked, before its own --elf run overwrites $e; every flip starts from that copy.
  [ $2 = word ] && cp "$e" "$N/call1g_$1_orig"
  if [ -n "$off" ] && cp "$N/call1g_$1_orig" "$N/call1g_$1_$2"; then
    python3 -c 'import sys; p, o = sys.argv[1], int(sys.argv[2]); b = bytearray(open(p, "rb").read()); b[o] ^= 0xff; open(p, "wb").write(b)' \
      "$N/call1g_$1_$2" $((off + add))
  else echo "FAIL call1 --granule $1: no $sec to flip"; fails=$((fails+1)); fi
}
for a in x64 arm; do
  run 3 "not certifiable: outside the certified fragments (Scc.Lower.Accepted3a but not Scc.Lower.mainRetOk" \
    --arch $a --granule --instantiate "$N/ring_noret.w"
  lane $a/ring-granule 0 0 ringg $a
  run 3 "not certifiable: placeOKAt fails at the executable's layout (component A1" \
    --arch $a --granule --instantiate --elf "$ROOT/$N/ringg_${a}_high" Scc/Test/units/ring.w
  run 10 "placement decided" --arch $a --granule Scc/Test/units/ring.w
  lane $a/call1-granule 0 0 flipg $a word
  run 1 "byte check: .text word of granule 0" \
    --arch $a --granule --instantiate --elf "$ROOT/$N/call1g_${a}_word" Scc/Test/call1.w
  lane $a/call1-granule 0 0 flipg $a rodata
  run 1 "byte check: .rodata byte 16" \
    --arch $a --granule --instantiate --elf "$ROOT/$N/call1g_${a}_rodata" Scc/Test/call1.w
done

lmskips=0
for t in bfd gold lld clang; do
  [ -n "${LMSKIP[$t]:-}" ] || continue
  echo "SKIP linker matrix: $(lmname $t) not found (${LMSKIP[$t]} cases)"; lmskips=$((lmskips + LMSKIP[$t]))
done

# -v on x64 ret0: the `+ cd DIR && CMD` trace on stderr names scc and `lake env lean`; the
# verdict line (time and memory masked) and the exit status are those of the run without -v.
vcase() { # (x64 ret0's lane)
mask() { printf '%s\n' "$1" | tail -n 1 | sed -E 's/\([0-9.]+ s, [0-9]+ MB RssAnon peak\)/(TIME, MEM)/'; }
memgate
plain=$(bash "$C" --instantiate Scc/Test/ret0.w 2>&1); prc=$?
plain=$(mask "$plain")
memgate
verr=$(bash "$C" -v --instantiate Scc/Test/ret0.w 2>&1 >"$N/v.out"); vrc=$?
vout=$(cat "$N/v.out")
vlast=$(mask "$vout")
if printf '%s\n' "$verr" | grep -q '^+ cd /.* && .*/scc --arch x64 ' &&
   printf '%s\n' "$verr" | grep -q '^+ cd /.* && .*lake env lean /' &&
   [ "$vlast" = "$plain" ] && [ "$vrc" = "$prc" ]; then
  echo "ok   -v --instantiate Scc/Test/ret0.w: $vlast (status $vrc, as without -v)"
else
  echo "FAIL -v --instantiate Scc/Test/ret0.w (status $vrc, want $prc): '$vlast' vs '$plain'"
  fails=$((fails+1))
fi
}
lane x64/ret0 1 2 vcase

if [ "$PAR" -gt 1 ]; then
  exec >&3 2>&4 3>&- 4>&-
  # A lane: its steps in order, in one shell; then its failure count and wall time.
  ctp_lane() {
    local j=$1 i t0=$SECONDS; fails=0
    echo "$BASHPID ${LKEYS[j]}" >"$P/lane.$j.pid"
    for ((i = 1; i <= slot; i++)); do
      [ "${SLANE[i]:-}" = "$j" ] || continue
      eval "${SCMD[i]}" >"$P/$i.out" 2>&1 </dev/null
      echo $? >"$P/$i.rc"
    done
    echo "$fails" >"$P/lane.$j.fails"
    echo "${LKEYS[j]} $((SECONDS - t0))" >>"$P/times"
  }
  # The lanes, the heaviest first, at most CERTIFY_TEST_PAR at once; lane.J.end when one exits.
  ctp_pool() {
    local j n=0 pid; declare -A pj=()
    for j in $(for j in "${!LKEYS[@]}"; do echo "${LW[${LKEYS[j]}]} $j"; done |
               sort -k1,1nr -k2,2n | cut -d' ' -f2); do
      while [ $n -ge "$PAR" ]; do wait -n -p pid; echo $? >"$P/lane.${pj[$pid]}.end"; n=$((n-1)); done
      ctp_lane "$j" & pj[$!]=$j; n=$((n+1))
    done
    while [ $n -gt 0 ]; do wait -n -p pid; echo $? >"$P/lane.${pj[$pid]}.end"; n=$((n-1)); done
  }
  ctp_tree() { local c; for c in $(pgrep -P "$1"); do ctp_tree "$c"; done; echo "$1"; }
  ctp_pool & pool=$!
  trap 'kill $(ctp_tree $pool) 2>/dev/null; exit 130' INT TERM
  # The slots in order, each when it is done; a step its lane did not finish, or one without
  # exactly one result line, is a failure.
  for ((i = 0; i <= slot; i++)); do
    if [ -z "${SLANE[i]:-}" ]; then cat "$P/$i.out"; continue; fi
    while [ ! -e "$P/$i.rc" ] && [ ! -e "$P/lane.${SLANE[i]}.end" ]; do sleep 2; done
    [ -e "$P/$i.out" ] && cat "$P/$i.out"
    if [ ! -e "$P/$i.rc" ]; then
      echo "FAIL certify_test: not run to its end (lane ${LKEYS[SLANE[i]]}):${SCMD[i]}"; fails=$((fails+1))
    elif [ "${SONE[i]}" = 1 ] && [ "$(grep -cE '^(ok   |FAIL)' "$P/$i.out")" != 1 ]; then
      echo "FAIL certify_test: not one result line (lane ${LKEYS[SLANE[i]]}):${SCMD[i]}"; fails=$((fails+1))
    fi
  done
  wait $pool
  trap - INT TERM
  for j in "${!LKEYS[@]}"; do
    if [ -s "$P/lane.$j.fails" ]; then fails=$((fails + $(cat "$P/lane.$j.fails")))
    else echo "FAIL certify_test: lane ${LKEYS[j]} wrote no failure count"; fails=$((fails+1)); fi
  done
fi

sk=""
if [ "$lmskips" != 0 ]; then
  if [ "${CERTIFY_TEST_SKIP_MISSING:-0}" = 1 ]; then
    sk=" ($lmskips linker matrix cases skipped: a tool not found; CERTIFY_TEST_SKIP_MISSING=1)"
  else
    echo "FAIL linker matrix: $lmskips cases skipped, each counted as a failure (a tool not found; set CERTIFY_TEST_SKIP_MISSING=1 to allow)"
    fails=$((fails+lmskips)); sk=" ($lmskips linker matrix cases skipped: a tool not found)"
  fi
fi
# The verdict-0 record (see the header).
rec=""
for A in x64 arm; do
  l=$(cd "$V0" && ls 2>/dev/null | sed -n "s/^$A\.//p" | sort | tr '\n' ' '); l=${l% }
  n=0; [ -n "$l" ] && n=$(echo "$l" | wc -w)
  rec="$rec$A $n: $l
"
  echo "certify_test: correct by theorem (verdict 0 at run.sh's link, --instantiate), $A: $n${l:+ ($l)}"
done
{ echo "revision $(git rev-parse --short=8 HEAD 2>/dev/null)$(git diff --quiet HEAD -- 2>/dev/null || echo '+dirty')"
  echo "date $(date -u '+%F %TZ')"
  echo "failed $fails"
  printf '%s' "$rec"; } >.lake/certify/theorem_record
[ "$fails" = 0 ] && echo "certify_test: all passed$sk" || { echo "certify_test: $fails failed$sk"; exit 1; }
