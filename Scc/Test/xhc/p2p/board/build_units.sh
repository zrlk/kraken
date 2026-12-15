#!/usr/bin/env bash
# Assembles and links the four board units of the peer-to-peer probe from the committed texts
# in this directory, into ${OUT:-$HOME/p2p}/<name>.unit, and prints each unit's md5.
# The texts are scc's output for ../xhc_p2p.u with its two marked lines set:
#   sed -e 's/^  ret 770001$/  ret <mode>/' -e 's/^  ret 770002$/  ret <target>/' ../xhc_p2p.u > u.u
#   scc --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -o <name>_x64.s u.u
# name      mode       target
# p2p_0d_R  1 (read)   412334686208 (0x6001100000)
# p2p_0d_W  2 (write)  412334686208 (0x6001100000)
# p2p_14_R  1 (read)   412334751744 (0x6001110000)
# p2p_14_W  2 (write)  412334751744 (0x6001110000)
# With SCC=<scc> set, each text is first recompiled that way and compared (stops on a difference).
# Run from the repository root. Then build each image in a runtime checkout with
#   RAW_UNIT=$OUT/<name>.unit RAW_UNIT_START=fnpkg RAW_UNIT_LINES=1 TIMER_LINE_US=1000 \
#   THREADS_SMP=0 FNPKG_FUNCTION=<00:0d.0 for p2p_0d_*, 00:14.0 for p2p_14_*> runtime/efi/build.sh x64
set -euo pipefail
D=Scc/Test/xhc/p2p/board
OUT=${OUT:-$HOME/p2p}
mkdir -p "$OUT"
mode() { case $1 in *_R) echo 1 ;; *) echo 2 ;; esac; }
target() { case $1 in p2p_0d_*) echo 412334686208 ;; *) echo 412334751744 ;; esac; }
for n in p2p_0d_R p2p_0d_W p2p_14_R p2p_14_W; do
  if [ -n "${SCC:-}" ]; then
    sed -e "s/^  ret 770001\$/  ret $(mode $n)/" -e "s/^  ret 770002\$/  ret $(target $n)/" \
      Scc/Test/xhc/p2p/xhc_p2p.u > "$OUT/$n.u"
    "$SCC" --host raw --start fnpkg --arch x64 -I Scc/Test/ping -I Scc/Test/rtl -o "$OUT/$n.s" "$OUT/$n.u" 2>/dev/null
    cmp -s "$OUT/$n.s" "$D/${n}_x64.s" || { echo "$n: $SCC's text differs from $D/${n}_x64.s" >&2; exit 1; }
  fi
  # The object is named u.o in a directory per unit: ld records the object's name in the
  # unit's symbol table, so the name is part of the unit's bytes.
  mkdir -p "$OUT/$n"
  as -o "$OUT/$n/u.o" "$D/${n}_x64.s"
  ld -static -T Scc/Test/elf/raw.ld -z max-page-size=65536 -z noexecstack -o "$OUT/$n.unit" "$OUT/$n/u.o"
  echo "$n $(md5sum < "$OUT/$n.unit" | cut -c1-32)"
done
