#!/usr/bin/env bash
# Host test of stub/dom_unit_x64.cc (DOMAINS, the loader's .scc_dom carrier). Builds the
# test and its mutants (the name scan unbounded; the agreement check's DomUnitKabi refusing nothing), runs them: the
# test must pass and each mutant must fail (the agreement one exactly its 4 refusal checks). Needs clang++ (or CXX).
set -u
HERE=$(cd "$(dirname "$0")" && pwd)
OUT=${OUT:-$HERE/../../../.lake/dom_unit_test}
CXX=${CXX:-clang++}
mkdir -p "$OUT"
# dom_unit_x64.cc includes "debug.h" (EFI): build a copy beside a host shim.
cp "$HERE/../stub/dom_unit_x64.cc" "$HERE/../stub/dom_unit_x64.h" "$OUT/"
cat > "$OUT/debug.h" <<'H'
#include <stdint.h>
#include <stdio.h>
inline void DisplayString(const char* s) { fputs(s, stdout); }
inline void DisplayUint64(uint64_t v) { printf("%llx", (unsigned long long)v); }
H
if ! grep -q 'while (e < ss && b\[so + e\] != 0) ++e;' "$OUT/dom_unit_x64.cc"; then echo "mutant anchor missing"; exit 2; fi
sed -e 's/while (e < ss \&\& b\[so + e\] != 0) ++e;/while (b[so + e] != 0) ++e;/' -e 's/if (e == ss) return kDomUnitName;//' \
  "$OUT/dom_unit_x64.cc" > "$OUT/dom_unit_x64_mutant.cc"
# UBSan alignment: a typed load at an odd address traps (the odd-address check).
F="-std=c++20 -O1 -Wall -Wextra -Werror -DKRAKEN_DOMAINS=1 -fsanitize=alignment -fno-sanitize-recover=alignment -I$OUT"
"$CXX" $F -o "$OUT/t" "$HERE/dom_unit_test.cc" "$OUT/dom_unit_x64.cc" || exit 2
"$CXX" $F -DDOM_UNIT_MUTANT -o "$OUT/m" "$HERE/dom_unit_test.cc" "$OUT/dom_unit_x64_mutant.cc" || exit 2
# agreement mutant: DomUnitKabi refuses nothing (the four non-dom > 24 checks must fail).
if ! grep -q 'return slot_count > 24 && dom_off == 0 ? kDomUnitKabiNoDom : kDomUnitOk;' "$OUT/dom_unit_x64.cc"; then echo "agreement mutant anchor missing"; exit 2; fi
sed -e 's/return slot_count > 24 \&\& dom_off == 0 ? kDomUnitKabiNoDom : kDomUnitOk;/(void)slot_count; (void)dom_off; return kDomUnitOk;/' \
  "$OUT/dom_unit_x64.cc" > "$OUT/dom_unit_x64_mutant7a.cc"
"$CXX" $F -o "$OUT/m7a" "$HERE/dom_unit_test.cc" "$OUT/dom_unit_x64_mutant7a.cc" || exit 2
U=$HERE/dom_unit; H1=$HERE/../../../Scc/Test/elf/hello1rawx64/hello1
timeout 20 "$OUT/t" "$U/store_only.x64" "$U/inline_cells.x64" "$H1"; rt=$?
timeout 20 "$OUT/m" "$U/store_only.x64" "$U/inline_cells.x64" "$H1" > "$OUT/m.out"; rm_=$?
nf=$(grep -c '^FAIL' "$OUT/m.out")
echo "mutant (name scan unbounded): exit $rm_, $nf failing checks"
timeout 20 "$OUT/m7a" "$U/store_only.x64" "$U/inline_cells.x64" "$H1" > "$OUT/m7a.out"; r7=$?
n7=$(grep -c '^FAIL' "$OUT/m7a.out")
echo "agreement mutant (DomUnitKabi refuses nothing): exit $r7, $n7 failing checks"
if [ $rt -eq 0 ] && [ $rm_ -ne 0 ] && [ $r7 -ne 0 ] && [ "$n7" -eq 4 ]; then echo "dom_unit_test: PASS"; exit 0; fi
echo "dom_unit_test: FAIL"; exit 1
