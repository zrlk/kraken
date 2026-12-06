#!/usr/bin/env bash
# The device-memory compile test (`Scc.Lower.DevMem`, untrusted): `scc --host raw` on
# devmem_u32.w and devmem_rec.w (WeakCore's `devNew` and `Ptr dev` cells at their exact widths)
# against the goldens devmem_u32_x64.s and devmem_rec_x64.s, and scc's refusals of device memory.
#
# Usage: Scc/Test/devmem/devmem.sh [--update]
#
#   * the full assembler text of each unit equals its golden (--update rewrites the goldens);
#   * negative control: a copy of the record golden with one access width changed (`movw` to
#     `movl` at offset 2) must differ from scc's text;
#   * refusals, each with its status and message: --host linux (status 1), --cert on Linux
#     (status 1, the same lowering refusal), --host raw --cert (status 2: a raw unit is not
#     certified), --arch arm --host raw (status 1), and WeakCore's checker on an array cell and on
#     a non-device handle (Scc/Test/reject_devnew_array.w, reject_devnew_handle.w; status 1).
#
# Not part of Scc/Test/run.sh: the programs have device memory (raw only, uncertified).
# Environment: SCC (default .lake/build/bin/scc of this repository; not built here).
set -u

HERE=$(cd "$(dirname "$0")" && pwd)
ROOT=$(cd "$HERE/../../.." && pwd)
SCC=${SCC:-$ROOT/.lake/build/bin/scc}
UPDATE=0; [ "${1:-}" = --update ] && UPDATE=1
WORK="$ROOT/.lake/scc-test/devmem-s"
rm -rf "$WORK"; mkdir -p "$WORK" || exit 1
[ -x "$SCC" ] || { echo "devmem.sh: no compiler at $SCC" >&2; exit 2; }

pass=0; fail=0
ok() { pass=$((pass + 1)); echo "ok   $1"; }
bad() { fail=$((fail + 1)); echo "FAIL $1: $2"; }

for t in devmem_u32 devmem_rec; do
  cp "$HERE/$t.w" "$WORK/"
  if ! (cd "$WORK" && "$SCC" --host raw -o "$t.s" "$t.w" 2> "$t.err"); then
    bad "$t" "scc failed: $(head -c 300 "$WORK/$t.err")"; continue
  fi
  if [ $UPDATE = 1 ]; then cp "$WORK/$t.s" "$HERE/${t}_x64.s"; ok "$t golden updated"; continue; fi
  if cmp -s "$WORK/$t.s" "$HERE/${t}_x64.s"; then ok "$t assembler text = golden"
  else bad "$t" "assembler text differs from ${t}_x64.s (diff $WORK/$t.s $HERE/${t}_x64.s)"; fi
done

# negative control: one width changed in the golden
if [ $UPDATE = 0 ] && [ -f "$WORK/devmem_rec.s" ]; then
  sed 's/^\tmovw %ax, 2(%rcx)$/\tmovl %eax, 2(%rcx)/' "$HERE/devmem_rec_x64.s" > "$WORK/neg.s"
  if cmp -s "$WORK/neg.s" "$HERE/devmem_rec_x64.s"; then bad "negative control" "the golden has no movw at 2"
  elif cmp -s "$WORK/neg.s" "$WORK/devmem_rec.s"; then bad "negative control" "a changed width compares equal"
  else ok "negative control: a changed width differs"; fi
fi

# refuse NAME STATUS MESSAGE ARGS...: scc ARGS exits STATUS with MESSAGE on standard error
refuse() {
  local name=$1 want=$2 msg=$3; shift 3
  (cd "$WORK" && "$SCC" "$@" > /dev/null 2> "$WORK/r.err"); local st=$?
  if [ $st -ne "$want" ]; then bad "$name" "exit $st, expected $want: $(head -c 300 "$WORK/r.err")"
  elif ! grep -qF -- "$msg" "$WORK/r.err"; then bad "$name" "message: $(head -c 300 "$WORK/r.err")"
  else ok "$name"; fi
}
LINUX="device memory (\`Ptr dev\`, \`devNew\`) needs --host raw: a Linux process has no device memory"
cp "$ROOT/Scc/Test/reject_devnew_array.w" "$ROOT/Scc/Test/reject_devnew_handle.w" "$WORK/"
refuse "refuses --host linux" 1 "$LINUX" -o u.s devmem_u32.w
refuse "refuses --cert" 1 "$LINUX" --cert u.cert.lean -o u.s devmem_u32.w
refuse "refuses --host raw --cert" 2 "a raw unit is not certified" --host raw --cert u.cert.lean -o u.s devmem_u32.w
refuse "refuses --arch arm --host raw" 1 "is lowered for x86-64 only" --arch arm --host raw -o u.s devmem_u32.w
refuse "refuses an array cell" 1 "devNew: device memory holds only 8/16/32/64-bit integer cells" --host raw -o u.s reject_devnew_array.w
refuse "refuses a non-device handle" 1 "devNew needs a device handle" --host raw -o u.s reject_devnew_handle.w

echo "devmem: $pass passed, $fail failed"
[ $fail -eq 0 ]
