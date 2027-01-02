#!/usr/bin/env bash
# The domain test units (README.md). From the repository root:
#   runtime/efi/units/dom/mk.sh --check
#       relinks each committed <unit>/raw.s, remakes each patched unit's raw.s from dl6/raw.s with mkpair.py and
#       each killing unit's from dl7/raw.s with mkkill.py, compares them with the committed files byte for byte,
#       checks that a killing unit's linked scc_text_end is dl7's, then checks SHA256SUMS (no compiler);
#   SCC=<the scc-dom named in README.md> runtime/efi/units/dom/mk.sh --check
#       also recompiles every compiled unit and compares the .s texts;
#   SCC=... runtime/efi/units/dom/mk.sh
#       rewrites every <unit>/raw.s and raw and prints their sha256s (for SHA256SUMS).
# The linked file names its source file, so each text stays <unit>/raw.s.
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); LD_SCRIPT=$D/../../../../Scc/Test/rtl/board/raw.ld
echo "40b9cd3c8dae028936045b94bd8f8a19  $LD_SCRIPT" | md5sum -c --quiet - ||
  { echo "$0: $LD_SCRIPT is not the pinned link script" >&2; exit 1; }
COMPILED="dl6 dl5 dl7 dl7l dl8 dl8d dl10 dl11h dl11c dl11k hmix dlos dlos_t dl7b"
TEXT=raw.s  # each unit's text, <unit>/raw.s
# Patched units: mkpair.py arguments applied to dl6/raw.s. Entry 53 is .Lwc_step.x6 (the call of wc_churn, kind 1),
# whose one pair record is the frame copy of the B pointer, (-222, -254); every other entry loses its pair records.
PATCHED="dl6_c dl6_n5 dl6_n6"
PAIR_dl6_c="--entry 53 --kind 1 --record 0 --name -222 --target -254"
PAIR_dl6_n5="--entry 53 --kind 1 --record 0 --name 65 --target -254"
PAIR_dl6_n6="--entry 53 --kind 1 --record 0 --name 13 --target 0"
# Killing units: mkkill.py arguments applied to dl7/raw.s. At .Lwc_hold.else4, before the churn, hold kills its
# domain h (-8(%rbp), B) and returns at .Lwc_hold.xk, whose maps are .Lwc_hold.x4's (the one pair record of d,
# (-126, -158)); 9 bytes inserted (movq 4, call 5), taken from the padding. dl7_ks: the record's name word SCOPED.
KILLED="dl7_k dl7_ks dl7_kl dl7_kls dl7b_kp"
KILL="--block .Lwc_hold.else4 --like .Lwc_hold.x4 --label .Lwc_hold.xk --dom-slot -8 --pad 9"
KILL_dl7_k=""
KILL_dl7_ks="--scope-name -126 -125"
# dl7_kl/dl7_kls: the same kill applied to dl7l/raw.s (dl7 with a live neighbour L built after the node), whose
# churn call is .Lwc_hold.x5 in block .Lwc_hold.else5; d's pair record is the same (-126, -158).
BASE_dl7_k=dl7; BASE_dl7_ks=dl7; BASE_dl7_kl=dl7l; BASE_dl7_kls=dl7l
KILL_dl7_kl="--block .Lwc_hold.else5 --like .Lwc_hold.x5"
KILL_dl7_kls="--block .Lwc_hold.else5 --like .Lwc_hold.x5 --scope-name -126 -125"
# dl7b_kp: the kill applied to dl7b/raw.s (dl7 with a 2 MiB buffer of references at -64(%rbp), class 0 of L), whose
# churn call is .Lwc_hold.x6 in block .Lwc_hold.else6; after it, d's pair (-32, -40) is stored into the buffer's
# elements 1 and 2, so the target word is the 16-byte cell at -32 from the buffer's pointer; 29 bytes inserted.
BASE_dl7b_kp=dl7b
KILL_dl7b_kp="--block .Lwc_hold.else6 --like .Lwc_hold.x6 --pad 29 --store-pair -32 -40 -64 1"
compile() { (cd "$1" && "$SCC" --arch x64 --host raw --gc lvb --lvb-raw-test -o raw.s "$2"); }
patch() { local p=PAIR_$2; python3 "$D/mkpair.py" ${!p} "$1/$TEXT" "$3/$TEXT" > /dev/null; }
kill() { local k=KILL_$2; python3 "$D/mkkill.py" $KILL ${!k} "$1/$TEXT" "$3/$TEXT" > /dev/null; }  # later flags win
textend() { nm "$1/raw" | awk '$3 == "scc_text_end" { print $1 }'; }
link() { (cd "$1" && as --64 -o raw.o raw.s && ld -static -T "$LD_SCRIPT" -z max-page-size=65536 -z noexecstack -o raw raw.o &&
  rm -f raw.o); }
if [ "${1:-}" = --check ]; then
  T=$(mktemp -d); [ -d "${T:?}" ] || exit 2; trap 'rm -rf "${T:?}"' EXIT
  bad=0
  for u in $COMPILED $PATCHED $KILLED; do
    W=$T/$u; C=$D/$u; mkdir -p "$W"
    case " $PATCHED $KILLED " in
      *" $u "*) case " $KILLED " in *" $u "*) b=BASE_$u; kill "$D/${!b}" "$u" "$W"; m=mkkill ;; *) patch "$D/dl6" "$u" "$W"; m=mkpair ;; esac
        cmp -s "$W/$TEXT" "$C/$TEXT" && echo "same     $u raw.s ($m)" || { echo "differs  $u raw.s ($m)"; bad=1; } ;;
      *) cp "$C"/raw.s "$W"/
        if [ -n "${SCC:-}" ]; then
          compile "$W" "$C/$u.w" && cmp -s "$W/$TEXT" "$C/$TEXT" && echo "same     $u raw.s (recompiled)" ||
            { echo "differs  $u raw.s (recompiled)"; bad=1; }
        fi ;;
    esac
    cp "$C"/raw.s "$W"/; link "$W"
    cmp -s "$W"/raw "$C"/raw && echo "same     $u raw (relinked)" || { echo "differs  $u raw (relinked; toolchain drift?)"; bad=1; }
    case " $KILLED " in
      *" $u "*) [ "$(textend "$C")" = "$(textend "$D/dl7")" ] && echo "same     $u scc_text_end as dl7" ||
          { echo "differs  $u scc_text_end from dl7"; bad=1; } ;;
    esac
  done
  (cd "$D" && sha256sum -c --quiet SHA256SUMS) || bad=1
  [ $bad = 0 ] && echo "mk.sh: check ok" || { echo "mk.sh: check FAILED"; exit 1; }
  exit 0
fi
: "${SCC:?set SCC to the scc-dom named in README.md}"
for u in $COMPILED; do compile "$D/$u" "$u.w"; link "$D/$u"; done
for u in $PATCHED; do mkdir -p "$D/$u"; patch "$D/dl6" "$u" "$D/$u"; link "$D/$u"; done
for u in $KILLED; do b=BASE_$u; mkdir -p "$D/$u"; kill "$D/${!b}" "$u" "$D/$u"; link "$D/$u"; done
(cd "$D" && for u in $COMPILED $PATCHED $KILLED; do sha256sum "$u/raw.s" "$u/raw"; done)
