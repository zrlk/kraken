#!/usr/bin/env bash
# The device start test (untrusted): scc's lowering of a device start (Scc/Lower/Raw.lean,
# `lowerBoard`, `startCheck`; Scc/Lower/Runtime.lean, `boardMainF`, `startLayouts`) for --host raw
# on both ISAs, with the start block layout `--start` names (runtime/efi/stub/start.h):
# board_virtio.w (the carved 9-word virtio-net package, --start virtio-net) and board_rtl8168.w
# (the carved 18-word RTL8168 package, --start rtl8168), and board_byref.w (--start rtl8168, a
# setup result of 8 words, passed by reference through the .bss block scc_start_res).
#
# Usage: Scc/Test/devpage/board.sh [--update]
#
# For each program and ISA:
#   * `scc --host raw --start L` writes the assembler text, compared with the golden
#     Scc/Test/devpage/<program>_<isa>.s (--update rewrites the golden instead);
#   * the text is linked with Scc/Test/elf/raw.ld (the commands of Scc/Test/elf.sh) and checked
#     by Scc/Test/rawcheck.py with no Linux twin (`-`: a device start has none);
#   * `scc --host linux` refuses the program (status 1, "needs --host raw").
# Refusals: board_start.w (a 3-word start argument, which matches no layout) with each layout
# (status 1); the command line (status 2): a device start without --start, --start without
# --host raw, --start on a program that is not a device start, an unknown layout, no value.
# The drift test: each layout's start type as start.h writes it, at the runtime revision under
# test (RT, no default; RT_REV, no default: unset, the drift test is N/A; RT_REV without RT is
# refused, status 2), as the
# argument of a tiny
# device start, which `scc --host raw --start L` must compile on both ISAs: the layouts of
# `Runtime.startLayouts` are start.h's. start.h writes no such type for the window starts
# (fnpkg, fnpkg2: SccFnPkg with lines), so for them the version and word count that `scc --help`
# lists are compared with start.h's per-layout constants; an absent constant fails, as does a
# version that is another layout's. Nothing here runs the unit (a64: the runtime has no raw
# unit loader, so a64 output is checked by link and rawcheck only).
# board_byref_qemu.w is board_byref.w's printing variant ("byref!" from the 9-word result's
# words, exit 0): run by hand under QEMU with tools/rtldev as the RTL8168, as
# Scc/Test/rtl/run_qemu.sh (RAW_UNIT_START=rtl8168); its negative control
# expects 34 in the cell (`if v = 34 then`) and exits 1 with no line.
# The IR shape (the start block checks, the stop by scc_rt_abort(6), the calls), the start type
# refusals word by word and the refusals of a `main` that uses its device thread id are
# Scc/Test/BoardLowerTest.lean.
# Environment: LAKE (default `lake`) is the lake command.
set -u

UPDATE=0
case "${1:-}" in
  --update) UPDATE=1 ;;
  "") ;;
  *) echo "usage: $0 [--update]" >&2; exit 2 ;;
esac

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
LAKE=${LAKE:-lake}
RT=${RT:-}
RT_REV=${RT_REV:-}
if [ -n "$RT_REV" ] && [ -z "$RT" ]; then echo "RT_REV needs RT" >&2; exit 2; fi
WORK="$ROOT/.lake/scc-test/board"
SCC="$ROOT/.lake/build/bin/scc"
RAWLD="$ROOT/Scc/Test/elf/raw.ld"
rm -rf "$WORK"; mkdir -p "$WORK" || exit 1
(cd "$ROOT" && $LAKE build scc scc_x64 scc_arm) > "$WORK/scc_build.log" 2>&1 || { echo "FAIL: lake build scc"; exit 1; }

pass=0; fail=0
ok() { pass=$((pass + 1)); echo "ok   $1"; }
bad() { fail=$((fail + 1)); echo "FAIL $1: $2"; }
# has FILE TEXT: whether FILE contains TEXT (a fixed string).
has() { [ -n "$(awk -v m="$2" 'index($0, m)' "$1")" ]; }

# link_raw ISA S OUT: link the raw unit S with raw.ld (Scc/Test/elf.sh's commands).
link_raw() {
  if [ "$1" = x64 ]; then
    as -o "$3.o" "$2" &&
      ld -static -T "$RAWLD" -z max-page-size=65536 -z noexecstack -o "$3" "$3.o"
  else
    clang --target=aarch64-linux-gnu -march=armv8.4-a -nostdlib -static -fuse-ld=lld \
      -Wl,-T,"$RAWLD",-z,max-page-size=65536,--build-id=none -o "$3" "$2"
  fi
}

LINUX_ERR="needs --host raw: it reads the kernel's start block, and --host linux has no start block and no device"
for ps in board_virtio:virtio-net board_rtl8168:rtl8168 board_byref:rtl8168; do
  prog=${ps%%:*}; start=${ps#*:}
  for a in x64 arm; do
    case "$a" in x64) isa=x64 ;; arm) isa=a64 ;; esac
    d="$WORK/$prog/$a"; mkdir -p "$d"
    s="$d/$prog.s"; golden="$HERE/${prog}_$isa.s"
    if ! "$SCC" --host raw --start "$start" --arch "$a" -o "$s" "$HERE/$prog.w" 2> "$d/scc.err"; then
      bad "$prog $a scc --host raw --start $start" "status $? ($(head -c 300 "$d/scc.err"))"; continue
    fi
    ok "$prog $a scc --host raw --start $start compiles"
    if [ "$UPDATE" = 1 ]; then
      cp "$s" "$golden"; echo "updated $golden"
    elif diff -u "$golden" "$s" > "$d/golden.diff"; then
      ok "$prog $a assembler text = golden"
    else
      bad "$prog $a assembler text" "differs from the golden (see $d/golden.diff)"
    fi
    if [ "$prog" = board_byref ]; then
      # by reference: the result block is in .bss, in no data word (no GC table, no stack map)
      if has "$s" "scc_start_res:" && [ -z "$(awk '/^[[:space:]]*\.(quad|long|word|xword|4byte|8byte)[[:space:]].*scc_start_res/' "$s")" ]; then
        ok "$prog $a scc_start_res is a .bss block in no table"
      else
        bad "$prog $a scc_start_res" "missing, or named by a data word"
      fi
    fi
    if link_raw "$a" "$s" "$d/$prog" > "$d/link.log" 2>&1; then
      if python3 "$ROOT/Scc/Test/rawcheck.py" "$a" "$d/$prog" - "$s" "$RAWLD" > "$d/rawcheck.txt" 2>&1; then
        ok "$prog $a rawcheck"
      else
        bad "$prog $a rawcheck" "see $d/rawcheck.txt"
      fi
    else
      bad "$prog $a link" "see $d/link.log"
    fi
    "$SCC" --host linux --arch "$a" -o "$d/linux.s" "$HERE/$prog.w" 2> "$d/linux.err"; rc=$?
    if [ "$rc" = 1 ] && has "$d/linux.err" "$LINUX_ERR"; then
      ok "$prog $a scc --host linux refuses"
    else
      bad "$prog $a scc --host linux" "status $rc ($(head -c 300 "$d/linux.err"))"
    fi
  done
done

# expect NAME STATUS TEXT ARGS...: scc ARGS exits with STATUS and says TEXT on standard error.
expect() {
  local name=$1 want=$2 text=$3; shift 3
  local e="$WORK/refuse/$(echo "$name" | tr ' /' '__').err"
  mkdir -p "$WORK/refuse"
  "$SCC" "$@" > /dev/null 2> "$e"; local rc=$?
  if [ "$rc" = "$want" ] && has "$e" "$text"; then
    ok "$name: status $want"
  else
    bad "$name" "status $rc, want $want with \"$text\" ($(head -c 300 "$e"))"
  fi
}
O="$WORK/refuse/out.s"
for a in x64 arm; do
  for L in virtio-net rtl8168 fnpkg fnpkg2; do
    expect "board_start $a --start $L" 1 "a device start with --start $L (start.h, version" \
      --host raw --start "$L" --arch "$a" -o "$O" "$HERE/board_start.w"
  done
done
expect "board_virtio without --start" 2 "a device start needs --start virtio-net|rtl8168|fnpkg|fnpkg2" \
  --host raw -o "$O" "$HERE/board_virtio.w"
expect "--start without --host raw" 2 "scc: --start: needs --host raw" \
  --start virtio-net -o "$O" "$HERE/board_virtio.w"
expect "--start on a program that is not a device start" 2 "scc: --start: the program is not a device start" \
  --host raw --start virtio-net -o "$O" "$ROOT/Scc/Test/arith.w"
expect "--start unknown layout" 2 "scc: --start e1000: unknown start layout (available: virtio-net, rtl8168, fnpkg, fnpkg2)" \
  --host raw --start e1000 -o "$O" "$HERE/board_virtio.w"
expect "--start without a value" 2 "scc: --start: missing value" \
  --host raw -o "$O" "$HERE/board_virtio.w" --start

# The drift test: start.h's start types at RT_REV are the layouts scc checks against.
DW="$WORK/drift"; mkdir -p "$DW"
if [ -z "$RT_REV" ]; then
  echo "drift: N/A (no runtime revision given; this release's runtime has no start.h; set RT and RT_REV to a runtime that has one)"
elif git -C "$RT" show "$RT_REV:runtime/efi/stub/start.h" > "$DW/start.h" 2> "$DW/git.err"; then
  if python3 - "$DW/start.h" "$DW" > "$DW/extract.txt" 2>&1 << 'EOF'
import re, sys
src, out = sys.argv[1], sys.argv[2]
lines = open(src).read().split("\n")
names = {"2": "virtio-net", "3": "rtl8168"}
found = []
for i, l in enumerate(lines):
    if "The start type, in the language's notation" not in l:
        continue
    # the layout: the "(start version N)" of the section's heading above
    ver = None
    for j in range(i, max(i - 40, 0), -1):
        m = re.search(r"\(start version (\d+)\)", lines[j])
        if m:
            ver = m.group(1)
            break
    leaves = []
    for l2 in lines[i + 1:]:
        body = l2[2:] if l2.startswith(" *") else None
        if body is None:
            break
        t = body.strip()
        if not t:
            if leaves:
                break
            continue
        leaf = r"(Dev\[[^\]]*\]|Reg\[[^\]]*\]|Blk\[[^\]]*\]|Int\b)"
        m = re.match(r"(exists \w+\. |\* )" + leaf, t)
        if m:
            leaves.append(m.group(1) + re.sub(r"\s+", " ", m.group(2)))
        # other lines continue a field's comment
    ty = " ".join(leaves)
    # TODO: start.h writes a block's stride bare ("Blk[d, 4, 32, rw, 4]"); the runtime
    # switches its comment to the parser's notation ("stride 4"). Until that lands, normalise.
    ty = re.sub(r"(Blk\[[^\]]*), (\d+)\]", r"\1, stride \2]", ty)
    name = names.get(ver)
    if name is None:
        print(f"no layout for start version {ver}")
        sys.exit(1)
    w = ("device def nic(x : Int) : Unit =\n  ret ()\n\n"
         f"def setup(a : {ty}) : (exists e. Dev[e]) * Int =\n"
         "  let <d, p> = unpack a\n  let (dv, rest) = p\n"
         "  let ca = pack dv at d : exists e. Dev[e]\n  let z = 0\n  let r = (ca, z)\n  ret r\n\n"
         "def main(m : (exists e. Dev[e]) * ThreadId) : Int =\n  let (ca, d) = m\n  let z = 0\n  ret z\n")
    open(f"{out}/drift_{name}.w", "w").write(w)
    print(name, ty)
    found.append(name)
if sorted(found) != sorted(names.values()):
    print("layouts found:", found)
    sys.exit(1)
EOF
  then
    ok "drift: start.h at $RT_REV has the carved layouts"
    for L in virtio-net rtl8168; do
      for a in x64 arm; do
        if "$SCC" --host raw --start "$L" --arch "$a" -o "$DW/drift_$L.$a.s" "$DW/drift_$L.w" 2> "$DW/drift_$L.$a.err"; then
          ok "drift: $L $a start.h's start type compiles"
        else
          bad "drift: $L $a" "start.h's start type is refused ($(head -c 400 "$DW/drift_$L.$a.err"))"
        fi
      done
    done
  else
    bad "drift: start.h at $RT_REV" "see $DW/extract.txt"
  fi
  # The window starts: start.h writes no start type for SccFnPkg in the language's notation, so
  # each one's version and word count, as `scc --help` lists them, are compared with start.h's
  # constants: k packages (fnpkg: 1, fnpkgK: K) are version kSccStartVersionFnPkgLines (k = 1)
  # or kSccStartVersionFnPkg<k>Lines, of k * kSccFnPkgWords words. The constant must be defined
  # and agree: an absent one fails (a runtime without the layout cannot load the unit), and the
  # message says whether another start version constant already has scc's version.
  "$SCC" --help > "$DW/help.txt" 2>&1
  cval() { sed -n "s/^constexpr uint64_t $1 = \([0-9]*\);.*/\1/p" "$DW/start.h"; }
  fw=$(cval kSccFnPkgWords)
  for L in fnpkg fnpkg2; do
    hv=$(sed -n "s/^ *$L (version \([0-9]*\), \([0-9]*\) words)$/\1 \2/p" "$DW/help.txt")
    if [ -z "$hv" ]; then
      bad "drift: $L" "scc --help lists no layout $L"
      continue
    fi
    read -r ver words <<< "$hv"
    k=${L#fnpkg}; k=${k:-1}
    if [ "$k" = 1 ]; then c=kSccStartVersionFnPkgLines; else c=kSccStartVersionFnPkg${k}Lines; fi
    sv=$(cval "$c")
    if [ -n "$sv" ]; then
      if [ "$sv" = "$ver" ] && [ -n "$fw" ] && [ "$words" = $(( k * fw )) ]; then
        ok "drift: $L is start.h's $c = $ver, $k SccFnPkg of $fw words"
      else
        bad "drift: $L" "scc: version $ver, $words words; start.h: $c = $sv, kSccFnPkgWords = '$fw' (x $k)"
      fi
    else
      other=$(sed -n "s/^constexpr uint64_t \(kSccStartVersion[A-Za-z0-9]*\) = $ver;.*/\1/p" "$DW/start.h")
      if [ -n "$other" ]; then
        bad "drift: $L" "start.h has no $c, and its version $ver is $other's"
      else
        bad "drift: $L" "start.h at $RT_REV has no $c (scc: version $ver, $words words)"
      fi
    fi
  done
else
  bad "drift: git show $RT_REV:runtime/efi/stub/start.h in $RT" "$(head -c 300 "$DW/git.err")"
fi

echo "board: $pass passed, $fail failed$([ -n "$RT_REV" ] || echo ', drift N/A (RT_REV unset)')"
[ "$fail" = 0 ]
