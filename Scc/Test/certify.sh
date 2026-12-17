#!/usr/bin/env bash
# Certification after the link: compile a program with scc, link it as
# Scc/Test/run.sh does, read the layout the linker gave it from the ELF file,
# and check, in the kernel, the placement check at that layout and (with
# --instantiate) the compiler theorem at it.
#
# Usage: Scc/Test/certify.sh [--arch x64|arm] [--instantiate] [--granule] [--elf EXE] [-v|--verbose] PROG.w
#
# First it builds what it needs (`lake build`: scc and the certificate
# modules, and with --instantiate the compiler theorem's module), printing
# one line per build; on a fresh checkout that is most of the package and
# takes long (the line says how long). The build output is appended to
# .lake/certify/ARCH/T/build.log; a failed build's verdict names it, after
# its last lines.
#
# -v, --verbose: print every command the script runs to standard error, before
# it runs, as a shell line to rerun by hand (`+ cd DIR && CMD ...`, absolute
# paths), and `# wrote PATH (...)` for each Lean file it generates (rerun with
# `lake env lean PATH` from the package root). Otherwise the same: outputs,
# verdict and exit status.
#
# Steps, in the work directory .lake/certify/ARCH/T/ (T = PROG's base name):
#   1. `scc --arch ARCH --cert T.cert.lean -o T.s PROG.w`; the certificate's
#      digests of the source and the text must be `sha256sum`'s.
#   2. Assemble and link T.s into T with run.sh's commands (x64: GNU `as`,
#      `ld -static`; arm: clang with lld, `Scc/Test/a64link.sh`: when PROG.w
#      is `Scc/Test/wake.w` or `Scc/Test/hello.w` byte for byte, `.text` pinned
#      at their proofs' code base `0x210550`), so that the executable certified
#      is the one run.sh runs. With --elf EXE,
#      EXE is taken as the executable
#      instead (a file linked otherwise, or a damaged one for the tests).
#   3. The ELF layout reader (`Scc.Cert.Elf.elfParts`) on T, by evaluation,
#      for its refusal, if any, in a few seconds.
#   4. T.post.lean (with --instantiate its header comment, and a line of
#      output before the verdict, name the theorem's path, below): the
#      certificate without its decisions at the static link
#      (`prog_placeOK*`, `prog_cert_ready`), then the layout of T as a literal
#      (`scc_elf_layout%`, with the executable's SHA-256 checked by `#guard`),
#      `placeOKAt` at it decided component by component (`decide +kernel`) and,
#      with --instantiate, the compiler theorem at that layout
#      (`prog_correct_linked`, with `#print axioms`). The file is checked with
#      `lake env lean` in the Kraken package (`lake` from `$LAKE`, default
#      `lake`); its time and peak RssAnon are printed (`rssanon.sh`).
#   5. When T.post.lean does not check: the first component of `placeOKAt`
#      that fails at T's layout, by evaluation (untrusted, as placediag.sh).
#
# Verdicts (the last line of output, `certify: T (ARCH): VERDICT`) and exit
# status:
#   0  certified: the compiler theorem holds at the executable's layout
#      (--instantiate, and T.post.lean checks); the theorem is the
#      `Accepted1`/`Accepted0` one, a registry entry's, or (path closed3,
#      below) the `Accepted3a` one;
#   10 placement decided: acceptance and `placeOKAt` at the executable's
#      layout check, the theorem is not instantiated (no --instantiate);
#   3  not certifiable: outside the certified fragment (non-tail recursion:
#      no stack need table; or neither `Scc.Lower.Accepted1` nor
#      `Scc.Lower.Accepted3a` with `Scc.Lower.mainRetOk`; on x64 with
#      --instantiate, `main`'s frame above 4096 bytes and not
#      `Scc.Lower.Accepted0`), or a component AN
#      of `placeOKAt` fails at the executable's layout;
#   1  failed: scc, the assembler, the linker or the reader fails (a damaged
#      executable), or T.post.lean does not check for another reason;
#   2  usage.
#
# --granule: `scc --granule` (the granule pass), in the work directory
# .lake/certify/ARCH/T-granule. The path is chosen by the certificate: one with
# `final_check` (the certificate of the output after the pass) takes the
# post-pass path below, any other the plain path. On the post-pass path the theorem is
# the `_final` twin of the one named below (`Spike.Lib.Lower{X64,A64}.CorrectFinal`:
# `*_closedAt1_final`, `x64_scc_correctE_text_closedAt_final`; on the closed3 path
# `Spike.Lib.Lower{X64,A64}.G1Closed3PostFinal`: `*_scc_correctE_text_closed3_final`), about the
# certificate's `outF` (`Scc.Cert.Granule.*.ofFinal`), from its `lowered_eq`,
# `emitted_eq`, `tables_eq`, `final_check`, on x64 `cells_eq`, and `blocksF_eq`
# (the closed3 twin: `lowered_eq`, `emitted_eq`, `tables_eq`, `final_check`);
# T.post.lean also runs the byte check of the executable against `outFLit`
# (`Scc.Cert.ElfBytes.{X64,A64}.check`, an `#eval` that throws on a mismatch).
# A registry program (hello1, wake, hello, below) with --granule is not
# certifiable (exit 3): no proved theorem for the post-pass text.
#
# The theorem instantiated: on arm `a64_scc_correctE_text_closedAt1`
# (fragment `Scc.Lower.Accepted1`, `prog_accepted1`). On x64
# `x64_scc_correctE_text_closedAt1` (`prog_accepted1`) when `main`'s frame is
# at most 4096 bytes (`Spike.Lib.LowerX64.MainFrame1Ok`: evaluated to choose,
# untrusted, then `prog_mainFrame1` by `decide +kernel`), else, for an
# `Scc.Lower.Accepted0` program, `x64_scc_correctE_text_closedAt`
# (`prog_accepted`). CERTIFY_X64_FRAGMENT=0 in the environment takes the
# latter for every `Accepted0` program (a test of that path: no `Accepted0`
# program found exceeds the bound; one with `maxAdds0` checked `+`s has a
# frame of 4064 bytes, evidence that the fallback is rarely taken, not a
# proof that it is never needed).
#
# closed3: a program that is not `Scc.Lower.Accepted1` but is
# `Scc.Lower.Accepted3a` (tail calls between blocks, setup blocks, `print`;
# every `Accepted2` program is one, `Spike.Lib.LowerNode.accepted3a_of_accepted2`)
# with `Scc.Lower.mainRetOk` takes `Spike.Lib.LowerX64.x64_scc_correctE_text_closed3`
# (arm: `Spike.Lib.LowerA64.a64_scc_correctE_text_closed3`, both in
# `G1Closed3Final`) at `config`. Its premises are decided in T.post.lean:
# `prog_hobj` (`Scc.Obj.nShift config.layout.obj < 22`, `decide`),
# `prog_accepted3a` and `prog_mainRetOk` (`decide +kernel` on `prog_src`),
# `prog_placeOKAt` (as on every path), `prog_cfgNeed` (`CfgNeedOk`, arm
# `CfgNeedOkA`, of `placeCfg`, `decide +kernel`), `hpa` (the `#guard`) and the
# budget `allocCells`. The path is chosen by evaluating the two Booleans
# (untrusted); the kernel decides them. With --granule (a certificate with
# `final_check`) the theorem is the `_final` twin
# `Spike.Lib.LowerX64.x64_scc_correctE_text_closed3_final` (arm:
# `Spike.Lib.LowerA64.a64_scc_correctE_text_closed3_final`, both in
# `G1Closed3PostFinal`) at `configW`, from the certificate's `lowered_eq`,
# `emitted_eq`, `tables_eq` and `final_check`, with `prog_placeOKAt` and `hpa` on
# `outF` (`prog_hobj` at `configW`). An `Accepted3a` program without `mainRetOk`
# is not certifiable (exit 3: the theorem's coverage condition).
#
# hello1 (the registry of programs outside `Scc.Lower.Accepted1` with a
# proved theorem; its other entries are wake and hello, below): when PROG.w is `Scc/Test/hello1.w` byte
# for byte and T.s is the text that theorem is about byte for byte
# (`Scc/Test/elf/hello1x64/hello1.s`, `Scc/Test/elf/hello1a64/hello1.s`, the
# checked-in certificate's `asm`), the theorem instantiated is
# `Spike.Lib.LowerX64.hello1_finalC_gen` (arm: `Spike.Lib.LowerA64.hello1_finalCA_gen`)
# at the executable's layout, with the stack witness
# `hello1_ok_witness_of_placeOKAt` (arm: `hello1_ok_witness_of_placeOKAtA`)
# there, so that its entry quantifier is not vacuous, and the code filling the
# executable's code region (`codeFills`, `e2eOk`). That theorem is about the
# checked-in program (`Spike.Test.Hello1MainSrc.hello1o`) and the checked-in
# certificate (`Spike.Test.Cert.X64Hello1Cert`, `Spike.Test.Cert.A64Hello1Cert`):
# T.post.lean imports them and never this run's certificate. Its parse premise
# `hpa` is checked by evaluation (`#guard`), its budget is `allocCells`
# (4194304 cells), and the `.text` bytes of the executable are not compared
# with the assembler's encoding of `asm`. Its build (`lake build
# Spike.Test.X64Hello1FinalC`, arm `Spike.Test.A64Hello1FinalCA`, with
# LEAN_NUM_THREADS=1) took, measured on a checkout with nothing under Spike
# built: x64 47 minutes (1323 jobs, peak RssAnon 4.0 GiB: leave 4.5 GiB free),
# then arm 31 more minutes (peak RssAnon 3.1 GiB; alone, at most the sum). Another program
# outside `Accepted1`, or hello1.w with another text, is not certifiable
# (exit 3: no proved theorem).
#
# A program that takes its thread id or spawns (`wake.w`, `hello.w`): its
# certificate states `placeOK2` (`Scc/Cert/SpawnX64.lean`,
# `Scc/Cert/SpawnA64.lean`: `prog_placeOK2`) instead of `placeOK`, and
# T.post.lean decides `placeOK2At` at the executable's layout (A11', A12' in
# its two parts and A13 in place of A11 and A12). No compiler theorem covers
# such a program but wake and hello (the registry's other entries): without
# --instantiate the verdict is 10 (placement decided) whatever its fragment;
# with --instantiate, 3 (no proved theorem).
#
# wake (registry, --instantiate only): when PROG.w is
# `Scc/Test/wake.w` byte for byte, T.s is `Scc/Test/elf/wakea64/wake.s` (the
# checked-in certificate's `asm`, `Spike.Test.Cert.A64WakeCert`) byte for
# byte and the executable is `Scc/Test/elf/wakea64/wake` byte for byte (its
# SHA-256, compared by the script: the theorem is at that executable's
# layout `Spike.Test.WakeLinkedA64.Λe` only, not at every layout), the
# theorem instantiated is `Spike.Test.WakeLinkedA64.wake_linkedU`
# (`CorrectE 2`) about `Spike.Lib.WakeT1.wakeSrc`, the frontend's reading
# of T.w (`Scc.Cert.SrcTerm.reads`, by evaluation). T.post.lean imports it
# (`Spike.Test.WakeLinkedA64Root`) and never this run's certificate; the
# kernel checks that the layout read from the executable is `Λe` (`rfl`).
# On x64 the same with `Scc/Test/elf/wakex64/wake.s` (the checked-in
# certificate `Spike.Test.Cert.X64WakeCert`'s `asm`), the executable
# `Scc/Test/elf/wakex64/wake` (layout `Spike.Test.WakeLinkedX64.Λe`), and the
# theorem `Spike.Test.WakeLinkedX64Root.wake_linkedX` (`CorrectE 2` about
# `Spike.Test.WakeLinkedX64.wakeSX`, the source semantics of the
# certificate's `prog_src`, the frontend's reading of T.w).
# As for hello1: `hpa` by evaluation
# (`#guard`), budget `allocCells`, the `.text` bytes not compared with the
# encoding of `asm`. Its build (with LEAN_NUM_THREADS=1) takes hours on a
# fresh checkout (not measured here). Another executable (a link moved by
# the linker, --elf, another toolchain's bytes) is not certifiable (exit 3).
#
# hello (registry, --instantiate only): as wake, with `Scc/Test/hello.w`
# byte for byte, T.s `Scc/Test/elf/helloa64/hello.s` (hello's listing
# `SccCode.helloAsm`, verbatim) and the executable
# `Scc/Test/elf/helloa64/hello` byte for byte (layout
# `Spike.Test.HelloLinkedA64.Λe`); the theorem is
# `Spike.Test.HelloLinkedA64.hello_linkedA` (`CorrectE 2` about
# `Spike.Lib.HelloSrc.helloS`, the frontend's reading of T.w, at the layout
# with the root's immediates `A64.HelloPh.ImmsMe.iRdM`), from
# `Spike.Test.HelloLinkedA64Root`. As for wake, the arm link of step 2 is
# run.sh's with the code base pinned (`Scc/Test/a64link.sh`, as
# `Scc/Test/elf.sh` links `wakea64/wake` and `helloa64/hello`): hello's own
# default `.text` is not its theorem's `0x210550`. On x64 the
# same with `Scc/Test/elf/hellox64/hello.s` (`SccCode.helloText`), the
# executable `Scc/Test/elf/hellox64/hello` (run.sh's link; layout
# `Spike.Test.HelloLinkedX64.Λe`), and the theorem
# `Spike.Test.HelloLinkedX64.hello_linkedX` (`CorrectE 2` about
# `Spike.Test.HelloLinkedX64.helloSX` with the immediates
# `X64.HelloImms.iRdM`), only when its module
# `Spike/Test/HelloLinkedX64Root.lean` is in the checkout (else exit 3, no
# proved theorem; when it is, the kernel checks the theorem and its axioms
# in T.post.lean, as for wake). The theorem names the listing (`SccCode.*`),
# not `SccCertificate.*`: T.post.lean does not import this run's certificate
# or the checked-in one. As for wake: `hpa` by evaluation, budget
# `allocCells`, the `.text` bytes not compared with the encoding of the
# listing, the build with LEAN_NUM_THREADS=1 (hours on a fresh checkout, not
# measured here), another executable not certifiable (exit 3).
set -u

ARCH=x64; INST=0; GRAN=0; ELF=""; SRC=""; VERBOSE=0
USAGE="usage: $0 [--arch x64|arm] [--instantiate] [--granule] [--elf EXE] [-v|--verbose] PROG.w"
while [ $# -gt 0 ]; do
  case "$1" in
    --arch) ARCH="${2:-}"; shift 2 ;;
    --instantiate) INST=1; shift ;;
    --granule) GRAN=1; shift ;;
    --elf) ELF="${2:-}"; shift 2 ;;
    -v|--verbose) VERBOSE=1; shift ;;
    -*) echo "$USAGE" >&2; exit 2 ;;
    *) [ -z "$SRC" ] || { echo "$0: more than one program" >&2; exit 2; }; SRC="$1"; shift ;;
  esac
done
case "$ARCH" in
  x64) NS=Scc.Cert.PlaceOK.X64; SNS=Scc.Cert.Spawn.X64 ;;
  arm) NS=Scc.Cert.PlaceOK.A64; SNS=Scc.Cert.Spawn.A64 ;;
  *) echo "unknown arch $ARCH" >&2; exit 2 ;;
esac
[ -n "$SRC" ] && [ -f "$SRC" ] || { echo "$USAGE" >&2; exit 2; }
if [ -n "$ELF" ]; then [ -f "$ELF" ] || { echo "$0: no file $ELF" >&2; exit 2; }; ELF=$(cd "$(dirname "$ELF")" && pwd)/$(basename "$ELF"); fi

ROOT=$(cd "$(dirname "$0")/../.." && pwd)
. "$ROOT/Scc/Test/a64link.sh"
LAKE=${LAKE:-lake}
SCC="$ROOT/.lake/build/bin/scc"
T=$(basename "$SRC" .w)
REL=".lake/certify/$ARCH/$T"
[ $GRAN = 1 ] && REL="$REL-granule"
SCCF=(); [ $GRAN = 1 ] && SCCF=(--granule)
WORK="$ROOT/$REL"
SRCABS=$(cd "$(dirname "$SRC")" && pwd)/$(basename "$SRC")

verdict() {  # status, text
  echo "certify: $T ($ARCH): $2"
  exit "$1"
}

# -v: the command about to run, in directory $1, as a shell line on stderr.
show() {
  [ $VERBOSE = 1 ] || return 0
  local d=$1; shift
  { printf '+ cd %q &&' "$d"; printf ' %q' "$@"; echo; } >&2
}
# -v: a Lean file the script wrote ($1) and what it is for ($2).
wrote() { [ $VERBOSE = 1 ] && echo "# wrote $1 ($2)" >&2; return 0; }

rm -rf "$WORK"; mkdir -p "$WORK"; cd "$WORK" || exit 1
show "$ROOT" mkdir -p "$WORK"
BLOG="$WORK/build.log"
BENV=""
# Build targets $3... ($1: what, $2: the time a fresh checkout takes); on
# failure the verdict names the log, after its last lines.
build() {
  local what=$1 time=$2; shift 2
  echo "certify: building $what (lake build $*; a first run on a fresh checkout takes $time); log: $BLOG"
  show "$ROOT" ${BENV:+env $BENV} $LAKE build "$@"
  (cd "$ROOT" && ${BENV:+env $BENV} $LAKE build "$@") >>"$BLOG" 2>&1 && return 0
  tail -n 20 "$BLOG"
  return 1
}

if [ "$ARCH" = x64 ]; then CERT_MODS="Scc.Cert.X64 Scc.Cert.OutStageX64 Scc.Cert.E2EX64 Scc.Cert.SpawnX64"
else CERT_MODS="Scc.Cert.Arm Scc.Cert.OutStageA64 Scc.Cert.E2EA64 Scc.Cert.SpawnA64"; fi
build "scc and the certificate modules" "about 15 minutes on 64 cores" scc scc_x64 scc_arm Scc.Cert.Elf Scc.Cert.SrcTerm $CERT_MODS \
  || verdict 1 "failed: lake build scc (log: $BLOG)"
# (hello1.w builds its own theorem's module instead, below.)
if [ $INST = 1 ] && ! cmp -s "$SRCABS" "$ROOT/Scc/Test/hello1.w"; then
  if [ "$ARCH" = x64 ]; then THM_MOD=Spike.Lib.LowerX64.Correct1; else THM_MOD=Spike.Lib.LowerA64.Correct1; fi
  [ $GRAN = 1 ] && THM_MOD=${THM_MOD%.Correct1}.CorrectFinal
  build "the compiler theorem" "about 3 minutes" "$THM_MOD" || verdict 1 "failed: lake build $THM_MOD (log: $BLOG)"
fi
show "$WORK" cp "$SRCABS" "$T.w"
cp "$SRCABS" "$T.w"

# 1. Compile, with the certificate.
show "$WORK" "$SCC" --arch "$ARCH" "${SCCF[@]}" --cert "$T.cert.lean" -o "$T.s" "$T.w"
"$SCC" --arch "$ARCH" "${SCCF[@]}" --cert "$T.cert.lean" -o "$T.s" "$T.w" >"$T.scc.out" 2>"$T.scc.err" \
  || verdict 1 "failed: scc: $(head -c 2000 "$T.scc.err")"
OUTSIDE="-- outside the certified fragment: no stack need table (non-tail recursion)"
if grep -qxF -- "$OUTSIDE" "$T.cert.lean"; then
  verdict 3 "not certifiable: outside the certified fragment (no stack need table: non-tail recursion)"
fi
show "$WORK" sha256sum "$T.w" "$T.s"
hs=$(sha256sum "$T.w" | cut -d' ' -f1); ha=$(sha256sum "$T.s" | cut -d' ' -f1)
if [ "$(grep -c "^-- SHA-256 (UTF-8): \($hs\|$ha\)\$" "$T.cert.lean")" != 2 ]; then
  verdict 1 "failed: the certificate's digests differ from sha256sum"
fi
# The path: a certificate of the output after the granule pass has
# `final_check` (and its `outF`, `outFLit`, `outF_eq`); any other has `out`,
# `outLit`, `out_eq`.
FINAL=0
grep -q "^theorem final_check :" "$T.cert.lean" && FINAL=1
[ $FINAL = $GRAN ] || verdict 1 "failed: the certificate does not match --granule (final_check: $FINAL)"
O=out; OL=outLit; OEQ=out_eq; LITDOC='`out` as a literal'
if [ $FINAL = 1 ]; then O=outF; OL=outFLit; OEQ=outF_eq; LITDOC='`outF` as a literal'; fi
POSTPASS="not certifiable: no proved theorem for the post-pass text (--granule; the registry's \
theorems are about the text without the granule pass)"
# The fragment: `Scc.Lower.Accepted1` (`prog_accepted1`, which every
# `Accepted0` program has: `Scc.Lower.accepted1_of_accepted0`). On x64 the
# theorem over it also needs `main`'s frame within 4096 bytes
# (`MainFrame1Ok`); without it an `Accepted0` program takes the theorem over
# `Accepted0` (`prog_accepted`), which needs no such bound.
ACC="prog_accepted1"; ACCP="Scc.Lower.Accepted1"; IMMS="Scc.Lower.imms1Of prog_src"; HFR=""
PATHN="closedAt1"
HELLO1=0
WAKE=0
HELLO=0
# The `Accepted3a` path (see the header): 3, or empty.
GEN=""
# A program that takes its thread id or spawns: `placeOK2` (see the header).
SPAWN=0
grep -q "^theorem prog_placeOK2 : $SNS.placeOK2 placeCfg $O = true" "$T.cert.lean" && SPAWN=1
if [ $SPAWN = 1 ] && [ $INST = 1 ]; then
  # The registry's hello entry (see the header): `Scc/Test/hello.w` byte for byte.
  show "$WORK" cmp "$T.w" "$ROOT/Scc/Test/hello.w"
  cmp -s "$T.w" "$ROOT/Scc/Test/hello.w" && HELLO=1
fi
if [ $HELLO = 1 ]; then
  [ $FINAL = 1 ] && verdict 3 "$POSTPASS"
  if [ "$ARCH" = x64 ]; then
    HD=hellox64; HMOD=Spike.Test.HelloLinkedX64Root; HTHM=hello_linkedX
    [ -f "$ROOT/Spike/Test/HelloLinkedX64Root.lean" ] || verdict 3 "not certifiable: no proved \
theorem for a program that takes its thread id or spawns (hello on x64: Spike/Test/HelloLinkedX64Root.lean \
is not in this checkout; decide the placement without --instantiate)"
  else
    HD=helloa64; HMOD=Spike.Test.HelloLinkedA64Root; HTHM=hello_linkedA
  fi
  HS="Scc/Test/elf/$HD/hello.s"
  show "$WORK" cmp "$T.s" "$ROOT/$HS"
  cmp -s "$T.s" "$ROOT/$HS" \
    || verdict 3 "not certifiable: no proved theorem for this program/text \
($T.s is not $HS, the text of hello's theorem)"
  BENV="LEAN_NUM_THREADS=1"
  build "hello's theorem" "hours" "$HMOD" \
    || verdict 1 "failed: lake build $HMOD (log: $BLOG)"
  BENV=""
  PATHN="hello (registry): $HTHM"
elif [ $SPAWN = 1 ] && [ $INST = 1 ]; then
  # The registry's wake entry (see the header): arm or x64, `Scc/Test/wake.w` byte for byte.
  show "$WORK" cmp "$T.w" "$ROOT/Scc/Test/wake.w"
  cmp -s "$T.w" "$ROOT/Scc/Test/wake.w" || verdict 3 "not certifiable: no proved \
theorem for a program that takes its thread id or spawns (placeOK2; decide the placement without --instantiate)"
  [ $FINAL = 1 ] && verdict 3 "$POSTPASS"
  if [ "$ARCH" = x64 ]; then
    WD=wakex64; WMOD=Spike.Test.WakeLinkedX64Root; WTHM=wake_linkedX
  else
    WD=wakea64; WMOD=Spike.Test.WakeLinkedA64Root; WTHM=wake_linkedU
  fi
  WS="Scc/Test/elf/$WD/wake.s"
  show "$WORK" cmp "$T.s" "$ROOT/$WS"
  cmp -s "$T.s" "$ROOT/$WS" \
    || verdict 3 "not certifiable: no proved theorem for this program/text \
($T.s is not $WS, the text of wake's theorem)"
  WAKE=1
  BENV="LEAN_NUM_THREADS=1"
  build "wake's theorem" "hours" "$WMOD" \
    || verdict 1 "failed: lake build $WMOD (log: $BLOG)"
  BENV=""
  PATHN="wake (registry): $WTHM"
elif [ $SPAWN = 1 ]; then
  :
elif ! grep -q "^theorem $ACC : $ACCP prog_src = true" "$T.cert.lean"; then
  # The registry (see the header): `Scc/Test/hello1.w`, byte for byte.
  show "$WORK" cmp "$T.w" "$ROOT/Scc/Test/hello1.w"
  if cmp -s "$T.w" "$ROOT/Scc/Test/hello1.w"; then
    HELLO1=1
  else
    # `Scc.Lower.Accepted3a` and `Scc.Lower.mainRetOk` by evaluation, to choose
    # the path (untrusted: T.post.lean decides them in the kernel).
    build "the fragment check" "seconds" Scc.Frontend Scc.Lower.Spec3 \
      || verdict 1 "failed: lake build Scc.Lower.Spec3 (log: $BLOG)"
    cat >"$T.acc3.lean" <<EOF
import Scc.Frontend
import Scc.Lower.Spec3
#eval show IO Unit from do
  match Scc.Frontend.run (← IO.FS.readFile "$REL/$T.w") with
  | .ok c => IO.println s!"certify-acc3: {Scc.Lower.Accepted3a c.prog} {Scc.Lower.mainRetOk c.prog}"
  | .error _ => IO.println "certify-acc3: false false"
EOF
    wrote "$WORK/$T.acc3.lean" "Accepted3a and mainRetOk of the program, by evaluation: prints certify-acc3: and two Booleans"
    show "$ROOT" "$LAKE" env lean "$WORK/$T.acc3.lean"
    r=$(cd "$ROOT" && "$LAKE" env lean "$WORK/$T.acc3.lean" 2>&1 | sed -n 's/^certify-acc3: //p' | head -n 1)
    case "$r" in
      "true true") GEN=3 ;;
      "true false") verdict 3 "not certifiable: outside the certified fragments (Scc.Lower.Accepted3a \
but not Scc.Lower.mainRetOk, the coverage condition of the Accepted3a theorem: no proved theorem for this program/text)" ;;
      # Neither fragment: the message is the one before this path (certify_test.sh matches it).
      "false "*) verdict 3 "not certifiable: outside the certified fragment (not $ACCP; no proved theorem for this program/text)" ;;
      *) verdict 1 "failed: the fragment check could not be evaluated" ;;
    esac
    ACC=prog_accepted3a; ACCP="Scc.Lower.Accepted3a"; PATHN="closed3"
    # This run's certificate is renamed to the namespace `SccCertificateG` (below): refuse a
    # program that names it, so that the renamed file has exactly one such namespace.
    grep -qF SccCertificateG "$T.w" && verdict 3 "not certifiable: the program names \
SccCertificateG, the namespace of this run's certificate on the Accepted3a path (closed3)"
    if [ "$ARCH" = x64 ]; then GMOD=Spike.Lib.LowerX64.G1Closed3Final; else GMOD=Spike.Lib.LowerA64.G1Closed3Final; fi
    # The post-pass text (--granule): the `_final` twin (see the header).
    [ $FINAL = 1 ] && GMOD="${GMOD%.G1Closed3Final}.G1Closed3PostFinal"
    if [ $INST = 1 ]; then
      build "the Accepted3a compiler theorem" "hours on a fresh checkout" "$GMOD" \
        || verdict 1 "failed: lake build $GMOD (log: $BLOG)"
    fi
  fi
fi
if [ $HELLO1 = 1 ]; then
  [ $FINAL = 1 ] && verdict 3 "$POSTPASS"
  # hello1's theorem is about the checked-in text: T.s must be it, byte for byte.
  if [ "$ARCH" = x64 ]; then H1ISA=x64; else H1ISA=a64; fi
  H1S="Scc/Test/elf/hello1$H1ISA/hello1.s"
  show "$WORK" cmp "$T.s" "$ROOT/$H1S"
  cmp -s "$T.s" "$ROOT/$H1S" \
    || verdict 3 "not certifiable: no proved theorem for this program/text \
($T.s is not $H1S, the text of hello1's theorem)"
  if [ "$ARCH" = x64 ]; then
    H1CERT=Spike.Test.Cert.X64Hello1Cert; H1MOD=Spike.Test.X64Hello1FinalC
    H1COLD="47 minutes; 4.5 GiB free"
    H1GEN=Spike.Lib.LowerX64.hello1_finalC_gen; H1WIT=Spike.Lib.LowerX64.hello1_ok_witness_of_placeOKAt
    H1EQ=Spike.Lib.LowerX64.hello1_out_eq; H1LAY=Spike.Lib.LowerX64.lay2
    H1HPA="Scc.Cert.Link.X64.parsesTo ⟨asm, sizes, labelOffs⟩ outLit.prog outLit.secs"
  else
    H1CERT=Spike.Test.Cert.A64Hello1Cert; H1MOD=Spike.Test.A64Hello1FinalCA
    H1COLD="31 minutes after x64's, at most 78 alone"
    H1GEN=Spike.Lib.LowerA64.hello1_finalCA_gen; H1WIT=Spike.Lib.LowerA64.hello1_ok_witness_of_placeOKAtA
    H1EQ=Spike.Lib.LowerA64.hello1_out_eqA; H1LAY=Spike.Lib.LowerA64.lay2
    H1HPA="Scc.Cert.Link.A64.parsesTo asm outLit.prog outLit.secs"
  fi
  if [ $INST = 1 ]; then
    BENV="LEAN_NUM_THREADS=1"
    build "hello1's theorem" "$H1COLD" "$H1MOD" || verdict 1 "failed: lake build $H1MOD (log: $BLOG)"
    BENV=""
  else
    build "hello1's certificate" "about a minute" "$H1CERT" || verdict 1 "failed: lake build $H1CERT (log: $BLOG)"
  fi
  PATHN="hello1 (registry): ${H1GEN##*.}"
fi
if [ "$ARCH" = x64 ] && [ $INST = 1 ] && [ $HELLO1 = 0 ] && [ $WAKE = 0 ] && [ $HELLO = 0 ] && [ -z "$GEN" ]; then
  # `MainFrame1Ok` by evaluation, to choose the theorem (untrusted: the
  # kernel decides it below, `prog_mainFrame1`).
  {
    echo "import Scc.Frontend"
    echo "import Spike.Lib.LowerX64.MainCode1"
    grep '^def config : Scc.Config :=' "$T.cert.lean"
    cat <<EOF
#eval show IO Unit from do
  match Scc.Frontend.run (← IO.FS.readFile "$REL/$T.w") with
  | .ok c => match c.prog with
    | [d] => IO.println s!"certify-frame1: {Spike.Lib.LowerX64.MainFrame1Ok config d}"
    | _ => IO.println "certify-frame1: false"
  | .error _ => IO.println "certify-frame1: false"
EOF
  } >"$T.frame1.lean"
  wrote "$WORK/$T.frame1.lean" "MainFrame1Ok of main, by evaluation: prints certify-frame1: true or false"
  show "$ROOT" "$LAKE" env lean "$WORK/$T.frame1.lean"
  r=$(cd "$ROOT" && "$LAKE" env lean "$WORK/$T.frame1.lean" 2>&1 | sed -n 's/^certify-frame1: //p' | head -n 1)
  [ "${CERTIFY_X64_FRAGMENT:-}" = 0 ] && [ "$r" = true ] && r=false
  case "$r" in
    true) HFR=" prog_mainFrame1"; PATHN="closedAt1+MainFrame1Ok" ;;
    false)
      if grep -q "^theorem prog_accepted : Scc.Lower.Accepted0 prog_src = true" "$T.cert.lean"; then
        ACC="prog_accepted"; ACCP="Scc.Lower.Accepted0"; IMMS="Spike.Lib.LowerNode.immsOf main"
        PATHN="closedAt fallback"
      else
        verdict 3 "not certifiable: main's frame exceeds 4096 bytes (not MainFrame1Ok) and not Scc.Lower.Accepted0"
      fi ;;
    *) verdict 1 "failed: MainFrame1Ok could not be evaluated" ;;
  esac
fi
# The theorem's path, on stdout and in T.post.lean's header (chosen by
# evaluation, untrusted: the kernel checks the theorem instantiated).
[ $INST = 1 ] && echo "certify: $T ($ARCH): theorem: $PATHN"

# 2. Assemble and link (run.sh's commands), or take the given executable.
if [ -n "$ELF" ]; then
  show "$WORK" cp "$ELF" "$T"
  cp "$ELF" "$T"
elif [ "$ARCH" = x64 ]; then
  show "$WORK" as -o "$T.o" "$T.s"; show "$WORK" ld -static -o "$T" "$T.o"
  { as -o "$T.o" "$T.s" && ld -static -o "$T" "$T.o"; } 2>"$T.link.err" \
    || verdict 1 "failed: assemble/link: $(head -c 2000 "$T.link.err")"
else
  # wake and hello (the registry's sources, with or without --instantiate): `.text` pinned at their
  # proofs' code base, as run.sh links them (`Scc/Test/a64link.sh`).
  PIN=0
  { cmp -s "$T.w" "$ROOT/Scc/Test/wake.w" || cmp -s "$T.w" "$ROOT/Scc/Test/hello.w"; } && PIN=1
  show "$WORK" $A64_CC $(a64_flags $PIN) -o "$T" "$T.s"
  $A64_CC $(a64_flags $PIN) -o "$T" "$T.s" \
    2>"$T.link.err" || verdict 1 "failed: assemble/link: $(head -c 2000 "$T.link.err")"
fi
show "$WORK" sha256sum "$T"
he=$(sha256sum "$T" | cut -d' ' -f1)

# 3. The reader, by evaluation.
cat >"$T.elf.lean" <<EOF
import Scc.Cert.Elf
#eval show IO Unit from do
  match Scc.Cert.Elf.elfParts (← IO.FS.readBinFile "$REL/$T") with
  | .error e => IO.println s!"certify-elf: refused: {e}"
  | .ok _ => IO.println "certify-elf: ok"
EOF
wrote "$WORK/$T.elf.lean" "the ELF reader on $T, by evaluation: prints certify-elf: ok or the refusal"
show "$ROOT" "$LAKE" env lean "$WORK/$T.elf.lean"
r=$(cd "$ROOT" && "$LAKE" env lean "$WORK/$T.elf.lean" 2>&1 | sed -n 's/^certify-elf: //p' | head -n 1)
case "$r" in
  ok) ;;
  refused:*) verdict 1 "failed: the ELF reader refuses $T: ${r#refused: }" ;;
  *) verdict 1 "failed: the ELF reader could not be run" ;;
esac

# wake (registry): its theorem at the executable's layout, which must be `Λe`.
if [ $WAKE = 1 ]; then
  WE="Scc/Test/elf/$WD/wake"
  show "$WORK" cmp "$T" "$ROOT/$WE"
  cmp -s "$T" "$ROOT/$WE" || verdict 3 "not certifiable: no proved theorem at this executable's layout \
(wake's theorem is at the layout of $WE, and $T is not that executable byte for byte)"
  if [ "$ARCH" = x64 ]; then
  cat >"$T.post.lean" <<EOF
import Scc.Cert.Elf
import Scc.Cert.SrcTerm
import Spike.Test.WakeLinkedX64Root

-- certify.sh: theorem path: $PATHN. The theorem is about the checked-in program and
-- certificate (Spike.Test.Cert.X64WakeCert) at the checked-in executable's layout
-- (Spike.Test.WakeLinkedX64.Λe). This run's certificate is not pasted here, on purpose.

namespace SccCertificate

-- This run's text is the theorem's \`asm\`, verbatim (evaluation).
/-- info: true -/
#guard_msgs in
#eval do IO.println ((← IO.FS.readFile "$REL/$T.s") == asm)

-- The frontend reads this run's program as the theorem's source \`prog_src\` (evaluation).
/-- info: true -/
#guard_msgs in
#eval do IO.println (Scc.Cert.SrcTerm.reads (← IO.FS.readFile "$REL/$T.w") prog_src)

-- The executable's SHA-256: $he
/-- The layout of the executable and its SHA-256 (\`scc_elf_layout%\`: read at
elaboration time, the reader evaluated by the elaborator). -/
def elf : Scc.Sem.Layout × String := scc_elf_layout% "$REL/$T"

-- The file read is the executable linked (evaluation, not a proof).
#guard elf.2 == "$he"

/-- **The executable's layout is the theorem's** \`Λe\` (kernel-checked). -/
theorem prog_layout : elf.1 = Spike.Test.WakeLinkedX64.Λe := rfl

-- \`hpa\`, by compiled evaluation: the theorem's parse premise (the trust boundary).
#guard Scc.Cert.Link.X64.parsesTo ⟨asm, sizes, labelOffs⟩ outLit.prog outLit.secs

/-- **wake's theorem at the executable's layout** (\`wake_linkedX\`): \`asm\` is correct
for wake.w's two-thread source semantics at every admissible entry state, at the layout
read from the executable (with the root's immediates \`X64.WakeImms.iW\`), for every
memory model and every budget of \`allocCells\` cells, given the loader's parse of
\`asm\` (\`hpa\`, the \`#guard\` above). -/
theorem prog_correct_linked
    (hpa : Scc.Cert.Link.X64.parsesTo ⟨asm, sizes, labelOffs⟩ outLit.prog outLit.secs = true)
    {B : Scc.Sem.Budget} (hB : B.cells = Scc.Cert.PlaceOK.allocCells) {arch : WeakMem.Arch} :
    Scc.Sem.X64.CorrectE 2 (Spike.Test.WakeLinkedX64.wakeSX arch)
      { elf.1 with imms := Spike.Lib.X64.WakeImms.iW elf.1 } B ⟨asm, sizes, labelOffs⟩ := by
  rw [prog_layout]
  exact Spike.Test.WakeLinkedX64Root.wake_linkedX hpa hB

/--
info: 'SccCertificate.prog_correct_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prog_correct_linked

end SccCertificate
EOF
  else
  cat >"$T.post.lean" <<EOF
import Scc.Cert.Elf
import Scc.Cert.SrcTerm
import Spike.Test.WakeLinkedA64Root

-- certify.sh: theorem path: $PATHN. The theorem is about the checked-in program and
-- certificate (Spike.Test.Cert.A64WakeCert) at the checked-in executable's layout
-- (Spike.Test.WakeLinkedA64.Λe). This run's certificate is not pasted here, on purpose.

namespace SccCertificate

-- This run's text is the theorem's \`asm\`, verbatim (evaluation).
/-- info: true -/
#guard_msgs in
#eval do IO.println ((← IO.FS.readFile "$REL/$T.s") == asm)

-- The frontend reads this run's program as the theorem's source \`wakeSrc\` (evaluation).
/-- info: true -/
#guard_msgs in
#eval do IO.println (Scc.Cert.SrcTerm.reads (← IO.FS.readFile "$REL/$T.w") Spike.Lib.WakeT1.wakeSrc)

-- The executable's SHA-256: $he
/-- The layout of the executable and its SHA-256 (\`scc_elf_layout%\`: read at
elaboration time, the reader evaluated by the elaborator). -/
def elf : Scc.Sem.Layout × String := scc_elf_layout% "$REL/$T"

-- The file read is the executable linked (evaluation, not a proof).
#guard elf.2 == "$he"

/-- **The executable's layout is the theorem's** \`Λe\` (kernel-checked). -/
theorem prog_layout : elf.1 = Spike.Test.WakeLinkedA64.Λe := rfl

-- \`hpa\`, by compiled evaluation: the theorem's parse premise (the trust boundary).
#guard Scc.Cert.Link.A64.parsesTo asm outLit.prog outLit.secs

/-- **wake's theorem at the executable's layout** (\`wake_linkedU\`): \`asm\` is correct
for wake.w's two-thread source semantics at every admissible entry state, at the layout
read from the executable (with the root's immediates \`WakeFinalCAW.iW\`), for every
memory model and every budget of \`allocCells\` cells, given the loader's parse of
\`asm\` (\`hpa\`, the \`#guard\` above). -/
theorem prog_correct_linked
    (hpa : Scc.Cert.Link.A64.parsesTo asm outLit.prog outLit.secs = true)
    {B : Scc.Sem.Budget} (hB : B.cells = Scc.Cert.PlaceOK.allocCells) {arch : WeakMem.Arch} :
    Scc.Sem.A64.CorrectE 2 (Spike.Lib.WakeA64.wakeS arch)
      { elf.1 with imms := Spike.Lib.WakeFinalCAW.iW elf.1 } B asm := by
  rw [prog_layout]
  exact Spike.Test.WakeLinkedA64.wake_linkedU (fun _ _ => 0)
    (fun _ => ⟨"a", CoreTerm.Expr.ret CoreTerm.At.unit, [], [], CoreLang.Ty.unit⟩) hpa hB

/--
info: 'SccCertificate.prog_correct_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prog_correct_linked

end SccCertificate
EOF
  fi
  wrote "$WORK/$T.post.lean" "wake's theorem at the executable's layout"
  rm -f post.rss
  show "$ROOT" "$LAKE" env lean "$WORK/$T.post.lean"
  if (cd "$ROOT" && "$ROOT/Scc/Test/rssanon.sh" "$WORK/post.rss" "$LAKE" env lean "$WORK/$T.post.lean") \
      >"$T.post.out" 2>&1; then
    secs=""; ra=""; [ -f post.rss ] && IFS=: read -r secs ra <post.rss
    m=""; [ -n "$ra" ] && m=", $((ra / 1024)) MB RssAnon peak"; [ -n "$secs" ] && m=" (${secs} s$m)"
    verdict 0 "certified$m: $T.post.lean: $WTHM at the layout of $WE, wake only (registry: \
Scc/Test/wake.w, $WS and $WE byte for byte); hpa by evaluation; budget hB: 4194304 cells (allocCells); \
the .text bytes are not compared with the encoding of asm"
  fi
  verdict 1 "failed: $T.post.lean does not check: $(grep -m1 -A3 'error' "$T.post.out" | head -c 2000)"
fi

# hello (registry): its theorem at the executable's layout, which must be `Λe`.
if [ $HELLO = 1 ]; then
  HE="Scc/Test/elf/$HD/hello"
  show "$WORK" cmp "$T" "$ROOT/$HE"
  cmp -s "$T" "$ROOT/$HE" || verdict 3 "not certifiable: no proved theorem at this executable's layout \
(hello's theorem is at the layout of $HE, and $T is not that executable byte for byte)"
  if [ "$ARCH" = x64 ]; then
  cat >"$T.post.lean" <<EOF
import Scc.Cert.Elf
import Scc.Cert.SrcTerm
import Spike.Test.HelloLinkedX64Root

-- certify.sh: theorem path: $PATHN. The theorem is about hello's listing (SccCode.helloAsm)
-- at the checked-in executable's layout (Spike.Test.HelloLinkedX64.Λe). No certificate is
-- imported: neither this run's nor a checked-in one.

namespace SccCertificate

-- This run's text is the listing, verbatim (evaluation).
/-- info: true -/
#guard_msgs in
#eval do IO.println ((← IO.FS.readFile "$REL/$T.s") == SccCode.helloText)

-- The frontend reads this run's program as the theorem's source \`helloSrc\` (evaluation).
/-- info: true -/
#guard_msgs in
#eval do IO.println (Scc.Cert.SrcTerm.reads (← IO.FS.readFile "$REL/$T.w") Spike.Lib.X64HelloSrc.helloSrc)

-- The executable's SHA-256: $he
/-- The layout of the executable and its SHA-256 (\`scc_elf_layout%\`: read at
elaboration time, the reader evaluated by the elaborator). -/
def elf : Scc.Sem.Layout × String := scc_elf_layout% "$REL/$T"

-- The file read is the executable linked (evaluation, not a proof).
#guard elf.2 == "$he"

/-- **The executable's layout is the theorem's** \`Λe\` (kernel-checked). -/
theorem prog_layout : elf.1 = Spike.Test.HelloLinkedX64.Λe := rfl

-- \`hpa\`, by compiled evaluation: the theorem's parse premise (the trust boundary).
#guard Scc.Cert.Link.X64.parsesTo SccCode.helloAsm SccCode.helloCells SccCode.helloSecs

/-- **hello's theorem at the executable's layout** (\`hello_linkedX\`): the listing is correct
for hello.w's two-thread source semantics at every admissible entry state, at the layout
read from the executable (with the root's immediates \`X64.HelloImms.iRdM\`), for every
memory model and every budget of \`allocCells\` cells, given the loader's parse of the
listing (\`hpa\`, the \`#guard\` above). -/
theorem prog_correct_linked
    (hpa : Scc.Cert.Link.X64.parsesTo SccCode.helloAsm SccCode.helloCells SccCode.helloSecs = true)
    {B : Scc.Sem.Budget} (hB : B.cells = Scc.Cert.PlaceOK.allocCells) {arch : WeakMem.Arch} :
    Scc.Sem.X64.CorrectE 2 (Spike.Test.HelloLinkedX64.helloSX arch)
      { elf.1 with imms := Spike.Lib.X64.HelloImms.iRdM elf.1 } B SccCode.helloAsm := by
  rw [prog_layout]
  exact Spike.Test.HelloLinkedX64.hello_linkedX hpa hB

/--
info: 'SccCertificate.prog_correct_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prog_correct_linked

end SccCertificate
EOF
  else
  cat >"$T.post.lean" <<EOF
import Scc.Cert.Elf
import Scc.Cert.SrcTerm
import Spike.Test.HelloLinkedA64Root

-- certify.sh: theorem path: $PATHN. The theorem is about hello's listing (SccCode.helloAsm)
-- at the checked-in executable's layout (Spike.Test.HelloLinkedA64.Λe). No certificate is
-- imported: neither this run's nor a checked-in one.

namespace SccCertificate

-- This run's text is the listing, verbatim (evaluation).
/-- info: true -/
#guard_msgs in
#eval do IO.println ((← IO.FS.readFile "$REL/$T.s") == SccCode.helloAsm)

-- The frontend reads this run's program as the theorem's source \`helloSrc\` (evaluation).
/-- info: true -/
#guard_msgs in
#eval do IO.println (Scc.Cert.SrcTerm.reads (← IO.FS.readFile "$REL/$T.w") Spike.Lib.HelloSrc.helloSrc)

-- The executable's SHA-256: $he
/-- The layout of the executable and its SHA-256 (\`scc_elf_layout%\`: read at
elaboration time, the reader evaluated by the elaborator). -/
def elf : Scc.Sem.Layout × String := scc_elf_layout% "$REL/$T"

-- The file read is the executable linked (evaluation, not a proof).
#guard elf.2 == "$he"

/-- **The executable's layout is the theorem's** \`Λe\` (kernel-checked). -/
theorem prog_layout : elf.1 = Spike.Test.HelloLinkedA64.Λe := rfl

-- \`hpa\`, by compiled evaluation: the theorem's parse premise (the trust boundary).
#guard Scc.Cert.Link.A64.parsesTo SccCode.helloAsm SccCode.helloProg SccCode.helloSecs

/-- **hello's theorem at the executable's layout** (\`hello_linkedA\`): the listing is correct
for hello.w's two-thread source semantics at every admissible entry state, at the layout
read from the executable (with the root's immediates \`A64.HelloPh.ImmsMe.iRdM\`), for every
memory model and every budget of \`allocCells\` cells, given the loader's parse of the
listing (\`hpa\`, the \`#guard\` above). -/
theorem prog_correct_linked
    (hpa : Scc.Cert.Link.A64.parsesTo SccCode.helloAsm SccCode.helloProg SccCode.helloSecs = true)
    {B : Scc.Sem.Budget} (hB : B.cells = Scc.Cert.PlaceOK.allocCells) {arch : WeakMem.Arch} :
    Scc.Sem.A64.CorrectE 2 (Spike.Lib.HelloSrc.helloS arch)
      { elf.1 with imms := Spike.Lib.A64.HelloPh.ImmsMe.iRdM elf.1 } B SccCode.helloAsm := by
  rw [prog_layout]
  exact Spike.Test.HelloLinkedA64.hello_linkedA hpa hB

/--
info: 'SccCertificate.prog_correct_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prog_correct_linked

end SccCertificate
EOF
  fi
  wrote "$WORK/$T.post.lean" "hello's theorem at the executable's layout"
  rm -f post.rss
  show "$ROOT" "$LAKE" env lean "$WORK/$T.post.lean"
  if (cd "$ROOT" && "$ROOT/Scc/Test/rssanon.sh" "$WORK/post.rss" "$LAKE" env lean "$WORK/$T.post.lean") \
      >"$T.post.out" 2>&1; then
    secs=""; ra=""; [ -f post.rss ] && IFS=: read -r secs ra <post.rss
    m=""; [ -n "$ra" ] && m=", $((ra / 1024)) MB RssAnon peak"; [ -n "$secs" ] && m=" (${secs} s$m)"
    verdict 0 "certified$m: $T.post.lean: $HTHM at the layout of $HE, hello only (registry: \
Scc/Test/hello.w, $HS and $HE byte for byte); hpa by evaluation; budget hB: 4194304 cells (allocCells); \
the .text bytes are not compared with the encoding of the listing"
  fi
  verdict 1 "failed: $T.post.lean does not check: $(grep -m1 -A3 'error' "$T.post.out" | head -c 2000)"
fi

# 4. The certificate after the link.
if [ "$ARCH" = x64 ]; then
  HPA="Scc.Cert.Link.X64.parsesTo ⟨asm, sizes, labelOffs⟩ $O.prog $O.secs"; TEXT="⟨asm, sizes, labelOffs⟩"
  CORRECTE="Scc.Sem.X64.CorrectE"; THM="Spike.Lib.LowerX64.x64_scc_correctE_text_closedAt"
  [ "$ACC" = prog_accepted1 ] && THM="Spike.Lib.LowerX64.x64_scc_correctE_text_closedAt1"
  CODEEND="Scc.Sem.X64.codeEnd"; E2E="Scc.Cert.E2E.X64"; E2E_MOD="Scc.Cert.E2EX64"
else
  CODEEND="Scc.Sem.A64.codeEnd"; E2E="Scc.Cert.E2E.A64"; E2E_MOD="Scc.Cert.E2EA64"
  HPA="Scc.Cert.Link.A64.parsesTo asm $O.prog $O.secs"; TEXT="asm"
  CORRECTE="Scc.Sem.A64.CorrectE"; THM="Spike.Lib.LowerA64.a64_scc_correctE_text_closedAt1"
fi
# The `Accepted3a` path (see the header).
SZ=""; CNS=Spike.Lib.LowerA64; CN=CfgNeedOkA
[ "$ARCH" = x64 ] && { SZ=" sizes labelOffs"; CNS=Spike.Lib.LowerX64; CN=CfgNeedOk; }
if [ "$GEN" = 3 ]; then
  THM="$CNS.x64_scc_correctE_text_closed3"
  [ "$ARCH" = arm ] && THM="$CNS.a64_scc_correctE_text_closed3"
fi
L="⟨elf.1⟩"
# The theorem's arguments after the acceptance (and the frame bound): the plain path's, or
# on the post-pass path the certificate's stages, check, cells and block table.
# The configuration of the lowering: on the post-pass path the certificate's
# `lowered_eq` is at `configW` (`config` with the GC tables' witness).
THMARGS=" prog_placeOKAt$HFR hpa"; CFG=config; G3ARGS=""
if [ $FINAL = 1 ]; then
  CFG=configW
  THM="${THM}_final"; EB_MOD="Scc.Cert.ElfBytesX64"; EB="Scc.Cert.ElfBytes.X64"; HZ=" cells_eq"
  if [ "$ARCH" = arm ]; then EB_MOD="Scc.Cert.ElfBytesA64"; EB="Scc.Cert.ElfBytes.A64"; HZ=""; fi
  THMARGS="$HFR lowered_eq emitted_eq tables_eq final_check$HZ blocksF_eq
    prog_placeOKAt hpa"
  # The closed3 twin's stage arguments (after `prog_mainRetOk`).
  G3ARGS=" lowered_eq emitted_eq tables_eq final_check"
fi
# On both ISAs A9 is by its keyed form and A12 (the code of every user
# function) by its two keyed parts, each its own declaration
# (`Scc/Cert/A12StageA64.lean`, `Scc/Cert/A12StageX64.lean`: the kernel's
# peak is the largest of them).
A9PF="
  $NS.a9_of_fast (by decide +kernel)"
A2="a2"; A2PF="h1.1.1.2"
if [ "$ARCH" = arm ]; then
  # A2 by its keyed form (`a2fast`, `Scc/Cert/A2StageA64.lean`).
  A2="a2fast"; A2PF="($NS.a2_of_fast h1.1.1.2)"
fi
# A2 on x64 by its parts, each its own declaration (as the certificate's
# \`prog_placeOK_2\`: \`a2_of_partsAt\` over \`Link.X64.loadOk_ofR\`); on arm
# its keyed form decided whole.
A2SYMS="(Scc.Sem.loadSyms elf.1 $OL.secs.rodata)"
A2END="(Scc.Sem.X64.codeEnd elf.1.code.lo $OL.prog)"
A2THM="/-- A2 of \`$OL\` at the executable's layout (kernel-checked). -/
theorem prog_placeOKAt_1b : $NS.$A2 $OL $L = true := by
  decide +kernel"
[ "$ARCH" = x64 ] && A2THM="/-- A2's code sizes against the assembler's label offsets (kernel-checked). -/
theorem prog_placeOKAt_2w :
    Scc.Cert.Link.X64.sizeOkW (Int64.ofNat elf.1.code.lo) $OL.prog $OL.labelOffs = true := by
  decide +kernel

/-- A2's code labels, each once (kernel-checked). -/
theorem prog_placeOKAt_2l : Scc.Cert.Link.X64.labelsNodupL (Int64.ofNat elf.1.code.lo) $OL.prog = true := by
  decide +kernel

/-- A2's \`.quad\` labels resolve (kernel-checked, the code labels keyed:
\`Scc.Cert.Rt.X64.codeT_eq\`). -/
theorem prog_placeOKAt_2q :
    Scc.Sem.quadsResolve elf.1 $OL.secs.rodata (Scc.Sem.X64.codeLabel elf.1.code.lo $OL.prog) = true := by
  rw [← Scc.Cert.Rt.X64.codeT_eq]; decide +kernel

/-- A2's \`.rodata\` and data symbols against the layout and the code (kernel-checked). -/
theorem prog_placeOKAt_2r : (Scc.Sem.rodataFits elf.1 $OL.secs.rodata &&
    Scc.Sem.symsAgree elf.1 $OL.secs.rodata && Scc.Sem.symsAbove elf.1.code.lo $A2END $A2SYMS &&
    Scc.Cert.Link.X64.symsAround elf.1.code.lo $OL.prog $A2SYMS &&
    Scc.Cert.Link.X64.noClash elf.1.code.lo $OL.prog $A2SYMS && decide ($A2END < 2 ^ 64)) = true := by
  decide +kernel

/-- A2's abort labels in the cells (kernel-checked). -/
theorem prog_placeOKAt_2a : Scc.Cert.Link.X64.abortsIn $OL.prog elf.1 = true := by
  decide +kernel

/-- A2's image (kernel-checked). -/
theorem prog_placeOKAt_2i : Scc.Cert.Link.X64.imageIn $OL.prog $OL.secs elf.1 = true := by
  decide +kernel

/-- A2 of \`$OL\` at the executable's layout (its parts above). -/
theorem prog_placeOKAt_1b : $NS.a2 $OL $L = true :=
  $NS.a2_of_partsAt (Scc.Cert.Link.X64.loadOk_ofR prog_placeOKAt_2w prog_placeOKAt_2l prog_placeOKAt_2q
    prog_placeOKAt_2r) prog_placeOKAt_2a prog_placeOKAt_2i"
# A7 by its three conjuncts (as the certificate's \`prog_placeOK_7\`).
A7RT="$NS.mainRtOk $OL.prog $OL.place.tail"; STUBW="Spike.Lib.X64.StubW"
if [ "$ARCH" = arm ]; then
  A7RT="Scc.Cert.Rt.A64.rtIn $OL.prog (Scc.Cert.Rt.A64.RtIn.rtTab ($NS.mainGrps $OL.place.tail))"
  STUBW="Spike.Lib.A64.StubW"
fi
A12THM="
/-- A12's code part of \`$OL\` (kernel-checked). -/
theorem prog_placeOKAt_12c : $NS.a12code $OL = true := by
  decide +kernel

/-- A12's phase part of \`$OL\` at the executable's layout (kernel-checked). -/
theorem prog_placeOKAt_12p : $NS.a12ph $OL $L = true := by
  decide +kernel

/-- A12 of \`$OL\` at the executable's layout. -/
theorem prog_placeOKAt_12 : $NS.a12 $OL $L = true :=
  $NS.a12_of_split prog_placeOKAt_12c prog_placeOKAt_12p
"
A12ARG=" prog_placeOKAt_12"
A11THM="/-- A11 of \`$OL\` at the executable's layout (kernel-checked). -/
theorem prog_placeOKAt_11 : $NS.a11 $OL $L = true := by
  decide +kernel"
PNAME="placeOKAt"; PNS=$NS
if [ $SPAWN = 1 ]; then
  # `placeOK2At`: A11', A12' in its two parts and A13 (`Scc/Cert/Spawn*.lean`).
  A11THM="/-- A11' of \`$OL\` at the executable's layout (kernel-checked). -/
theorem prog_placeOKAt_11 : $SNS.a11' $OL $L = true := by
  decide +kernel"
  A12THM="
/-- A12''s code part of \`$OL\` (kernel-checked). -/
theorem prog_placeOKAt_12c : $SNS.a12code' $OL = true := by
  decide +kernel

/-- A12''s phase part of \`$OL\` at the executable's layout (kernel-checked). -/
theorem prog_placeOKAt_12p : $SNS.a12ph' $OL $L = true := by
  decide +kernel

/-- A13 of \`$OL\` at the executable's layout (kernel-checked). -/
theorem prog_placeOKAt_13 : $SNS.a13 $OL $L = true := by
  decide +kernel
"
  A12ARG=" prog_placeOKAt_12c prog_placeOKAt_12p prog_placeOKAt_13"
  PNAME="placeOK2At"; PNS=$SNS
fi
CODEFILLS="(by decide +kernel)"
[ $HELLO1 = 1 ] && CODEFILLS="prog_codeFills"
{
  echo "import Scc.Cert.Elf"
  echo "import $E2E_MOD"
  [ $FINAL = 1 ] && echo "import $EB_MOD"
  if [ $HELLO1 = 1 ]; then
    if [ $INST = 1 ]; then echo "import $H1MOD"; else echo "import $H1CERT"; fi
    cat <<EOF

-- certify.sh: theorem path: $PATHN. The theorem is about the checked-in program and
-- certificate ($H1CERT, imported). This run's certificate is not pasted here, on purpose:
-- its \`sizes\` and \`labelOffs\` are not the theorem's (T.s is the theorem's text: \`cmp\`).

namespace SccCertificate

-- This run's text is the theorem's \`asm\`, verbatim (evaluation).
/-- info: true -/
#guard_msgs in
#eval do IO.println ((← IO.FS.readFile "$REL/$T.s") == asm)

EOF
  elif [ $INST = 1 ]; then
    # (The Accepted3a path imports its own module, `GMOD`.)
    if [ -n "$GEN" ]; then echo "import $GMOD"; else echo "import $THM_MOD"; fi
    echo
    echo "-- certify.sh: theorem path: $PATHN (on x64 chosen by evaluating MainFrame1Ok,"
    echo "-- untrusted; the kernel checks the theorem instantiated, \`prog_correct_linked\`)."
  elif [ -n "$GEN" ]; then
    # Placement only (no --instantiate): `prog_accepted3a` names `Scc.Lower.Accepted3a`, which the
    # certificate's own imports do not reach.
    echo "import Scc.Lower.Spec3"
  fi
  # The certificate up to its decisions at the static link (they are not
  # needed: the decisions below are at the executable's layout).
  [ $HELLO1 = 1 ] || sed -e "/^\\/-- A1 of \`$OL\`/,\$d" "$T.cert.lean"
  cat <<EOF
/-! ## After the link

The executable \`$T\` that the linker wrote from \`asm\` (\`Scc/Test/certify.sh\`),
its layout read from its ELF file (\`Scc.Cert.Elf\`, fail closed), and the
placement check at that layout (\`placeOKAt\`) in place of the static link's.
-/

-- The executable's SHA-256: $he
/-- The layout of the executable and its SHA-256 (\`scc_elf_layout%\`: read at
elaboration time, the reader evaluated by the elaborator). -/
def elf : Scc.Sem.Layout × String := scc_elf_layout% "$REL/$T"

-- The file read is the executable linked (evaluation, not a proof).
#guard elf.2 == "$he"
EOF
  if [ $FINAL = 1 ]; then cat <<EOF

-- The executable's bytes against \`outFLit\` (\`$EB.check\`: evaluation, throws on a mismatch).
#eval $EB.check "$REL/$T" outFLit.prog outFLit.secs
EOF
  fi
  if [ $HELLO1 = 1 ]; then cat <<EOF

/-- \`$OL\`'s code fills the executable's code region (kernel-checked). -/
theorem prog_codeFills : $E2E.codeFills $OL elf.1 = true := by
  decide +kernel
EOF
  fi
  cat <<EOF

/-- The code the canonical loader lays out from \`$OL\` ends where the
executable's code region does (kernel-checked). -/
theorem prog_codeEnd : $CODEEND elf.1.code.lo $OL.prog = elf.1.code.lo + elf.1.code.size :=
  $E2E.codeEnd_eq_of_codeFills (o := $OL) (Λ := elf.1) $CODEFILLS

/-- A1 of \`$OL\` at the executable's layout (kernel-checked; A1, A2's parts, A4
and A7's three conjuncts are each their own declaration, so that the kernel keeps
one of them alive at a time). -/
theorem prog_placeOKAt_1a : $NS.a1 $OL $L = true := by
  decide +kernel

$A2THM

/-- A4 of \`$OL\` at the executable's layout (kernel-checked). -/
theorem prog_placeOKAt_1c : $NS.a4 placeCfg $OL $L = true := by
  decide +kernel

/-- A7's runtime code of \`$OL\` (kernel-checked). -/
theorem prog_placeOKAt_7rt : $A7RT = true := by
  decide +kernel

/-- A7's abort phases of \`$OL\` at the executable's layout (kernel-checked). -/
theorem prog_placeOKAt_7ab : $STUBW.abortPhC elf.1.code.lo elf.1 $OL.prog = true := by
  decide +kernel

/-- A7's tail offsets of \`$OL\` at the executable's layout (kernel-checked). -/
theorem prog_placeOKAt_7tl : $STUBW.tailOffC elf.1.code.lo elf.1 $OL.prog = true := by
  decide +kernel

/-- A7 of \`$OL\` at the executable's layout (its three conjuncts above). -/
theorem prog_placeOKAt_7 : $NS.a7 $OL $L = true := by
  simp only [$NS.a7, prog_placeOKAt_7rt, prog_placeOKAt_7ab, prog_placeOKAt_7tl, Bool.and_self]

/-- A1, A2, A4 and A7 of \`$OL\` at the executable's layout (the parts above). -/
theorem prog_placeOKAt_1 : ($NS.a1 $OL $L && $NS.$A2 $OL $L &&
    $NS.a4 placeCfg $OL $L && $NS.a7 $OL $L) = true := by
  simp only [prog_placeOKAt_1a, prog_placeOKAt_1b, prog_placeOKAt_1c, prog_placeOKAt_7, Bool.and_self]

/-- A3 of \`$OL\` at the executable's layout (kernel-checked). -/
theorem prog_placeOKAt_3 : $NS.a3 $OL $L = true :=
  $NS.a3_of_partsAt (by decide +kernel) (by decide +kernel)

/-- A5 of \`$OL\` at the executable's layout (kernel-checked). -/
theorem prog_placeOKAt_5 : $NS.a5 $OL $L = true := by
  decide +kernel

/-- A6 of \`$OL\` at the executable's layout (kernel-checked). -/
theorem prog_placeOKAt_6 : $NS.a6 $OL $L = true :=
  $NS.a6_of_partsAt (by decide +kernel) (by decide +kernel)

/-- A8 of \`$OL\` at the executable's layout (kernel-checked). -/
theorem prog_placeOKAt_8 : $NS.a8 $OL $L = true := by
  decide +kernel

$A11THM
$A12THM
/-- A9 of \`$OL\` at the executable's layout (kernel-checked). -/
theorem prog_placeOKAt_9 : $NS.a9 $OL $L = true :=$A9PF

/-- **\`$PNAME\` of \`scc\`'s output at the executable's layout**, from its
components (\`${PNAME}_of\`). -/
theorem prog_placeOKAt : $PNS.$PNAME placeCfg elf.1 $O = true := by
  have h1 := prog_placeOKAt_1
  simp only [Bool.and_eq_true] at h1
  rw [$OEQ]
  exact $PNS.${PNAME}_of
    h1.1.1.1 $A2PF prog_placeOKAt_3 h1.1.2 prog_placeOKAt_5 prog_placeOKAt_6 h1.2 prog_placeOKAt_8
    prog_placeOKAt_9 prog_placeOKAt_11$A12ARG
EOF
  if [ $HELLO1 = 1 ]; then cat <<EOF

/-- **The end-to-end guard at the executable's layout**: \`placeOKAt\` and the code
filling the executable's code region. -/
theorem prog_e2eOk : $E2E.e2eOk placeCfg elf.1 outLit = true := by
  have h := prog_placeOKAt
  rw [out_eq] at h
  simp only [$E2E.e2eOk, h, prog_codeFills, Bool.and_self]
EOF
    if [ $INST = 1 ]; then cat <<EOF

/-- **The entry quantifier is not vacuous** at the executable's layout: the 64 KiB
stack at \`2 ^ 32\` is admissible (\`${H1WIT##*.}\`). -/
theorem prog_ok_witness :
    Scc.Sem.Entry.Ok ⟨⟨2 ^ 32, 65536⟩⟩ ($H1LAY elf.1 Spike.Test.Hello1MainSrc.hello1o) :=
  $H1WIT elf.1 ($H1EQ ▸ prog_placeOKAt)

-- \`hpa\`, by compiled evaluation: the theorem's parse premise (the trust boundary).
#guard $H1HPA

/-- **hello1's theorem at the executable's layout** (\`${H1GEN##*.}\`): \`asm\` is
correct at every admissible entry state, at the layout read from the executable,
for every memory model and every budget of \`allocCells\` cells, given the loader's
parse of \`asm\` (\`hpa\`, the \`#guard\` above). -/
theorem prog_correct_linked
    (hpa : $H1HPA = true)
    {B : Scc.Sem.Budget} (hB : B.cells = Scc.Cert.PlaceOK.allocCells) {arch : WeakMem.Arch} :
    $CORRECTE 1
      (Scc.Sem.SrcSem.source (Scc.Sem.SrcSem.srcP1o arch Spike.Test.Hello1MainSrc.hello1o)
        Spike.Test.Hello1MainSrc.hello1o)
      ($H1LAY elf.1 Spike.Test.Hello1MainSrc.hello1o) B $TEXT :=
  $H1GEN elf.1 ($H1EQ ▸ prog_placeOKAt) hpa hB

/--
info: 'SccCertificate.prog_correct_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prog_correct_linked

/--
info: 'SccCertificate.prog_ok_witness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prog_ok_witness
EOF
    fi
  elif [ $SPAWN = 0 ]; then
    if [ -n "$GEN" ]; then cat <<EOF

/-- \`prog_src\` is in the fragment of the \`Accepted3a\` compiler theorem
(\`$ACCP\`; kernel-checked). -/
theorem $ACC : $ACCP prog_src = true := by
  decide +kernel
EOF
    fi
    cat <<EOF

/-- **Acceptance and placement at the executable's layout.** -/
theorem prog_linked_ready : $ACCP prog_src = true ∧ $NS.placeOKAt placeCfg elf.1 $O = true :=
  ⟨$ACC, prog_placeOKAt⟩
EOF
  fi
  if [ $INST = 1 ] && [ "$GEN" = 3 ]; then cat <<EOF

/-- The placement configuration's side of \`main\`'s stack bound (\`$CNS.$CN\`;
kernel-checked). -/
theorem prog_cfgNeed : $CNS.$CN placeCfg = true := by
  decide +kernel

/-- The configuration's object header bound (\`Scc.Obj.nShift\` below bit 22: the
configuration premise of the \`Accepted3a\` theorem; kernel-checked). -/
theorem prog_hobj : Scc.Obj.nShift $CFG.layout.obj < 22 := by
  decide

/-- \`main\` ends, on every path, as \`Scc.Lower.mainRetOk\` requires (the theorem's
coverage condition; kernel-checked). -/
theorem prog_mainRetOk : Scc.Lower.mainRetOk prog_src = true := by
  decide +kernel

/-- **The \`Accepted3a\` compiler theorem at the executable's layout** (\`${THM##*.}\`):
\`asm\` is correct for \`prog_src\`'s source semantics (\`srcP1o\`) at every admissible
entry state, at the layout read from the executable (with the immediates \`imms2Me\`), for
every memory model and every budget of \`allocCells\` cells, given the loader's parse of
\`asm\` (\`hpa\`, the certificate's \`#guard\`: the trust boundary). -/
theorem prog_correct_linked
    (hpa : $HPA = true)
    {B : Scc.Sem.Budget} (hB : B.cells = Scc.Cert.PlaceOK.allocCells) {arch : WeakMem.Arch} :
    $CORRECTE 1 (Scc.Sem.SrcSem.source (Scc.Sem.SrcSem.srcP1o arch prog_src) prog_src)
      { elf.1 with static := fun _ => none, imms := Spike.Lib.LowerNode.imms2Me elf.1 prog_src } B $TEXT :=
  $THM $CFG prog_hobj placeCfg prog_src$SZ elf.1
    $ACC prog_mainRetOk$G3ARGS prog_placeOKAt prog_cfgNeed hpa hB

/--
info: 'SccCertificate.prog_correct_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prog_correct_linked
EOF
  fi
  if [ $INST = 1 ] && [ $HELLO1 = 0 ] && [ -z "$GEN" ]; then cat <<EOF

/-- \`prog_src\`'s one declaration. -/
abbrev main : CoreTerm.Decl := prog_src.head (by decide)
EOF
    if [ -n "$HFR" ]; then cat <<EOF

/-- \`main\`'s frame is at most 4096 bytes, the reach of the stack check's
probe (\`Spike.Lib.LowerX64.MainFrame1Ok\`; kernel-checked). -/
theorem prog_mainFrame1 : Spike.Lib.LowerX64.MainFrame1Ok $CFG main = true := by
  decide +kernel
EOF
    fi
    cat <<EOF

/-- **The compiler theorem at the executable's layout**: \`asm\` is correct
at every admissible entry state, from \`main\`'s start at the program's label base, at the layout read from the executable
(with the lowering's immediates), for every budget and memory model, given the
loader's parse of \`asm\` (\`hpa\`, the \`#guard\` above: the trust boundary). -/
theorem prog_correct_linked (B : Scc.Sem.Budget) (arch : WeakMem.Arch)
    (hpa : $HPA = true) :
    $CORRECTE 1 (Scc.Sem.SrcSem.source (Spike.Lib.srcP1 arch (Scc.Sem.SrcSem.labelBase prog_src)) prog_src)
      { elf.1 with static := fun _ => none, imms := $IMMS } B $TEXT :=
  $THM (cfg := $CFG) (pcfg := placeCfg) elf.1 $ACC$THMARGS

/--
info: 'SccCertificate.prog_correct_linked' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms prog_correct_linked
EOF
  fi
  echo
  echo "end SccCertificate"
} >"$T.post.lean"
# On the closed3 path the theorem's modules import hello1's checked-in certificate
# (`Spike.Test.Cert.X64Hello1Cert`, `Spike.Test.Cert.A64Hello1Cert`, through the library's
# hello1 files), whose declarations are in the namespace `SccCertificate`: this run's
# certificate goes in the namespace `SccCertificateG` instead. Only certify.sh's and scc's own
# lines are renamed: the `namespace`/`end` lines and the `#print axioms` expectations
# (`info: 'SccCertificate.`). Gen.quote indents every line of the program's text, so no line of
# it matches these anchored patterns, and the `source`/`asm` literals are left as checked.
if [ "$GEN" = 3 ] && [ $INST = 1 ]; then
  sed -i -e 's/^namespace SccCertificate$/namespace SccCertificateG/' \
    -e 's/^end SccCertificate$/end SccCertificateG/' \
    -e "s/^\(\/-- \)\{0,1\}info: 'SccCertificate\./\1info: 'SccCertificateG./" "$T.post.lean"
  [ "$(grep -c '^namespace SccCertificateG$' "$T.post.lean")" = 1 ] \
    || verdict 1 "failed: the namespace rename of $T.post.lean (closed3) did not give one SccCertificateG"
fi
if [ $INST = 1 ]; then
  wrote "$WORK/$T.post.lean" "the certificate at the executable's layout: placeOKAt and the compiler theorem"
else wrote "$WORK/$T.post.lean" "the certificate at the executable's layout: placeOKAt"; fi

# The post-pass path imports the byte check's module (`import $EB_MOD` above): build it.
if [ $FINAL = 1 ]; then
  build "the byte check" "about a minute" "$EB_MOD" || verdict 1 "failed: lake build $EB_MOD (log: $BLOG)"
fi
rm -f post.rss
show "$ROOT" "$LAKE" env lean "$WORK/$T.post.lean"
if (cd "$ROOT" && "$ROOT/Scc/Test/rssanon.sh" "$WORK/post.rss" "$LAKE" env lean "$WORK/$T.post.lean") \
    >"$T.post.out" 2>&1; then
  secs=""; ra=""; [ -f post.rss ] && IFS=: read -r secs ra <post.rss
  m=""; [ -n "$ra" ] && m=", $((ra / 1024)) MB RssAnon peak"; [ -n "$secs" ] && m=" (${secs} s$m)"
  if [ $INST = 1 ] && [ $HELLO1 = 1 ]; then
    if [ -n "$ELF" ]; then X="the executable $ELF (--elf)"; else X="the executable $REL/$T (run.sh's link)"; fi
    verdict 0 "certified$m: $T.post.lean: ${H1GEN##*.} at the layout of $X, hello1 only \
(registry: Scc/Test/hello1.w and $H1S byte for byte); hpa by evaluation; budget hB: 4194304 cells \
(allocCells); the .text bytes are not compared with the encoding of asm"
  fi
  if [ $INST = 1 ] && [ -n "$GEN" ]; then
    verdict 0 "certified$m: $T.post.lean: ${THM##*.} at the executable's layout (path: $PATHN); \
hpa by evaluation; budget hB: 4194304 cells (allocCells); the .text bytes are not compared with the encoding of asm"
  fi
  if [ $INST = 1 ]; then verdict 0 "certified$m: $T.post.lean"
  else verdict 10 "placement decided$m (not certified: the theorem is not instantiated; --instantiate): $T.post.lean"; fi
fi

# 5. It does not check: is it `placeOKAt` that fails, and at which component?
# (`placeOK2At`'s components for a program that takes its thread id or spawns:
# A12 then names A12' or A13.)
CHECKS="$NS.checks"; [ $SPAWN = 1 ] && CHECKS="$SNS.checks2"
{
  echo "import Scc.Cert.Elf"
  if [ $HELLO1 = 1 ]; then echo "import $H1CERT"; echo; echo "namespace SccCertificate"; echo
    echo "#eval do IO.println s!\"certify-text: {(← IO.FS.readFile \"$REL/$T.s\") == asm}\""; else
  sed -e "/^\\/-- $LITDOC/,\$d" "$T.cert.lean" | awk '
    function flush() { if (nd) printf "%s", doc; doc = ""; nd = 0 }
    skip && /^[ \t]/ { next }
    { skip = 0 }
    /^theorem / { doc = ""; nd = 0; skip = 1; next }
    indoc { doc = doc $0 "\n"; if ($0 ~ /-\/[ \t]*$/) indoc = 0; next }
    /^\/--/ { flush(); doc = $0 "\n"; nd = 1; if ($0 !~ /-\/[ \t]*$/) indoc = 1; next }
    { flush(); print }
    END { flush() }'
  fi
  cat <<EOF
def elf : Scc.Sem.Layout × String := scc_elf_layout% "$REL/$T"
#eval IO.println (match Scc.Cert.PlaceOK.Checks.firstFail ($CHECKS placeCfg) (fun _ => $L) $O with
  | some n => s!"certify-diag: a{n}"
  | none => "certify-diag: none")

end SccCertificate
EOF
} >"$T.diag.lean"
wrote "$WORK/$T.diag.lean" "the first component of placeOKAt that fails, by evaluation: prints certify-diag: aN"
show "$ROOT" "$LAKE" env lean "$WORK/$T.diag.lean"
dout=$(cd "$ROOT" && "$LAKE" env lean "$WORK/$T.diag.lean" 2>&1)
an=$(printf '%s\n' "$dout" | sed -n 's/^certify-diag: //p' | head -n 1)
if [ $HELLO1 = 1 ] && [ "$(printf '%s\n' "$dout" | sed -n 's/^certify-text: //p' | head -n 1)" != true ]; then
  verdict 3 "not certifiable: no proved theorem for this program/text ($T.s is not the checked-in asm)"
fi
case "$an" in
  a[0-9]*) verdict 3 "not certifiable: placeOKAt fails at the executable's layout (component ${an^^}; diagnostic by evaluation)" ;;
  *) verdict 1 "failed: $T.post.lean does not check (placeOKAt: ${an:-?}): $(grep -m1 -A3 'error' "$T.post.out" | head -c 2000)" ;;
esac
