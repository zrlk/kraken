#!/usr/bin/env bash
# efi_libcall_check.py's own test. A clean object pair passes; __ImageBase
# (lld-link defines it) is accepted; an object needing __udivti3 is refused
# by name, and so is a plain undefined symbol. The NEG object names the helper
# in its source, so it does not depend on what a compiler lowers to a call.
# Usage: efi_libcall_check_test.sh [CLANG]
set -u
CC=${1:-clang}
HERE=$(cd "$(dirname "$0")" && pwd)
CHK="$HERE/../efi_libcall_check.py"
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT
F="--target=x86_64-w64-windows-gnu -ffreestanding -fno-builtin -nostdlib -mno-stack-arg-probe -fno-stack-protector -O2 -c"
echo 'int f(int x){return x+1;}' > "$T/a.c"
echo 'int f(int); int g(void){return f(1);}' > "$T/b.c"
echo 'extern char __ImageBase; char* h(void){return &__ImageBase;}' > "$T/i.c"
echo 'unsigned __int128 __udivti3(unsigned __int128, unsigned __int128); unsigned __int128 d(unsigned __int128 v){return __udivti3(v, 10);}' > "$T/n.c"
for x in a b i n; do $CC $F "$T/$x.c" -o "$T/$x.obj" || { echo "efi_libcall_check_test: compile failed"; exit 2; }; done
bad=0
python3 "$CHK" "$T/a.obj" "$T/b.obj" > "$T/o" || { echo "FAIL: clean pair refused"; cat "$T/o"; bad=1; }
python3 "$CHK" "$T/i.obj" > "$T/o" || { echo "FAIL: __ImageBase refused"; cat "$T/o"; bad=1; }
if python3 "$CHK" "$T/a.obj" "$T/n.obj" > "$T/o"; then echo "FAIL: __udivti3 not refused"; bad=1
elif ! awk '/libcall check: __udivti3 is a compiler runtime helper/ {f=1} END {exit !f}' "$T/o"; then echo "FAIL: refusal without the helper's name"; cat "$T/o"; bad=1; fi
if python3 "$CHK" "$T/b.obj" > "$T/o"; then echo "FAIL: undefined f not refused"; bad=1; fi
[ $bad = 0 ] && echo "efi_libcall_check_test: PASS" || { echo "efi_libcall_check_test: FAILED"; exit 1; }
