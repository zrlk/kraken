#!/usr/bin/env bash
# Builds the frame G1 kit v2 from the committed assembler texts (s/), with clang and lld; no Lean, no scc.
# Usage: frame_kit/build.sh [OUTDIR]   (default: ./frame_g1_kit_v2 in the current directory)
# Then: cd OUTDIR && ./frame_run.sh   (see OUTDIR/README.txt)
# The texts are scc's output for Scc/Test at 01f48f30 (scc md5 9da60517); MANIFEST.sha256 is kit v2's.
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=${1:-$PWD/frame_g1_kit_v2}
CC="clang --target=aarch64-linux-gnu -march=armv8.4-a -nostdlib -static -fuse-ld=lld -Wl,--build-id=none"
for c in clang ld.lld sha256sum; do
  command -v "$c" >/dev/null || { echo "STOP: $c not found. On Debian/Ubuntu: sudo apt install clang lld" >&2; exit 2; }
done
echo "toolchain: $(clang --version | head -1); $(ld.lld --version | head -1)"
t=$(mktemp -d); printf '.globl _start\n_start: mov x8, #93\n mov x0, #0\n svc #0\n' > "$t/t.s"
$CC -o "$t/t" "$t/t.s" 2>"$t/err" || { echo "STOP: clang cannot link an aarch64 program:" >&2; cat "$t/err" >&2; rm -rf "$t"; exit 2; }
rm -rf "$t"
rm -rf "$OUT"; mkdir -p "$OUT"
cp -r "$HERE/kit/." "$OUT/"; chmod +x "$OUT/frame_run.sh"
n=0; bad=0
while IFS= read -r s; do
  b=${s#"$HERE/s/"}; b=${b%.s}; mkdir -p "$OUT/$(dirname "$b")"
  if $CC -o "$OUT/$b" "$s" 2>/dev/null; then n=$((n+1)); else bad=$((bad+1)); echo "build failed: $b" >&2; fi
done < <(find "$HERE/s" -name '*.s' | sort)
# The dispatch bench's frame part (bench/bench_fence.c, trusted test code, not scc's; bench_run.sh).
mkdir -p "$OUT/bench"
if $CC -O2 -ffreestanding -fno-stack-protector -fno-builtin -o "$OUT/bench/bench_fence" "$HERE/bench/bench_fence.c" 2>/dev/null; then
  n=$((n+1)); else bad=$((bad+1)); echo "build failed: bench/bench_fence" >&2; fi
cp "$HERE/MANIFEST.sha256" "$OUT/MANIFEST.sha256"
echo "built $n binaries, $bad failed, into $OUT"
[ "$bad" = 0 ] || { echo "RESULT: BUILD FAILED (send this output)"; exit 1; }
cd "$OUT" || exit 2
if sha256sum -c --quiet MANIFEST.sha256 >/dev/null 2>&1; then
  echo "RESULT: IDENTICAL to kit v2 (every file matches MANIFEST.sha256)"; exit 0
fi
nd=$(sha256sum -c MANIFEST.sha256 2>/dev/null | awk '/: FAILED/' | wc -l)
mv MANIFEST.sha256 MANIFEST.v2.sha256
OC=$(command -v llvm-objcopy || ls /usr/lib/llvm-*/bin/llvm-objcopy 2>/dev/null | tail -1)
if [ -n "$OC" ]; then
  t=$(mktemp -d); ok=1
  while read -r h f; do
    "$OC" --remove-section=.comment "$f" "$t/x" 2>/dev/null || { ok=0; break; }
    [ "$(sha256sum < "$t/x" | cut -c1-64)" = "$h" ] || { ok=0; break; }
  done < "$HERE/MANIFEST.nocomment.sha256"
  rm -rf "$t"
  if [ $ok = 1 ]; then
    echo "RESULT: SAME CODE as kit v2. $nd files differ only in the linker's version note (.comment); this is expected with another lld version."
  else
    echo "RESULT: DIFFERENT from kit v2 in $nd files (more than the linker's version note). The run is still valid: send this output with the log."
  fi
else
  echo "RESULT: DIFFERENT from kit v2 in $nd files (install llvm to tell whether only the linker's version note differs). The run is still valid: send this output with the log."
fi
{ echo "# local build ($(clang --version | head -1)); kit v2's manifest is MANIFEST.v2.sha256"
  find . -type f ! -name 'MANIFEST*' | sort | xargs sha256sum; } > MANIFEST.sha256
exit 0
