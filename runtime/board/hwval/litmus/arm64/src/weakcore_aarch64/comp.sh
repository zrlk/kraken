#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o BitOpsValue.exe affinity.o outs.o utils.o litmus_rand.o BitOpsValue.c
$GCC $GCCOPTS -S BitOpsValue.c && awk -f show.awk BitOpsValue.s > BitOpsValue.t && /bin/rm BitOpsValue.s
$GCC $GCCOPTS $LINKOPTS -o CASAtomic.exe affinity.o outs.o utils.o litmus_rand.o CASAtomic.c
$GCC $GCCOPTS -S CASAtomic.c && awk -f show.awk CASAtomic.s > CASAtomic.t && /bin/rm CASAtomic.s
$GCC $GCCOPTS $LINKOPTS -o CoRR.exe affinity.o outs.o utils.o litmus_rand.o CoRR.c
$GCC $GCCOPTS -S CoRR.c && awk -f show.awk CoRR.s > CoRR.t && /bin/rm CoRR.s
$GCC $GCCOPTS $LINKOPTS -o CoRW1.exe affinity.o outs.o utils.o litmus_rand.o CoRW1.c
$GCC $GCCOPTS -S CoRW1.c && awk -f show.awk CoRW1.s > CoRW1.t && /bin/rm CoRW1.s
$GCC $GCCOPTS $LINKOPTS -o CoRW1b.exe affinity.o outs.o utils.o litmus_rand.o CoRW1b.c
$GCC $GCCOPTS -S CoRW1b.c && awk -f show.awk CoRW1b.s > CoRW1b.t && /bin/rm CoRW1b.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o IRIW+dmb.sy.c
$GCC $GCCOPTS -S IRIW+dmb.sy.c && awk -f show.awk IRIW+dmb.sy.s > IRIW+dmb.sy.t && /bin/rm IRIW+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o IRIW.exe affinity.o outs.o utils.o litmus_rand.o IRIW.c
$GCC $GCCOPTS -S IRIW.c && awk -f show.awk IRIW.s > IRIW.t && /bin/rm IRIW.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas.exe affinity.o outs.o utils.o litmus_rand.o LB+cas.c
$GCC $GCCOPTS -S LB+cas.c && awk -f show.awk LB+cas.s > LB+cas.t && /bin/rm LB+cas.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl.c
$GCC $GCCOPTS -S LB+ctrl.c && awk -f show.awk LB+ctrl.s > LB+ctrl.t && /bin/rm LB+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o LB+data.exe affinity.o outs.o utils.o litmus_rand.o LB+data.c
$GCC $GCCOPTS -S LB+data.c && awk -f show.awk LB+data.s > LB+data.t && /bin/rm LB+data.s
$GCC $GCCOPTS $LINKOPTS -o LB+xadd.exe affinity.o outs.o utils.o litmus_rand.o LB+xadd.c
$GCC $GCCOPTS -S LB+xadd.c && awk -f show.awk LB+xadd.s > LB+xadd.t && /bin/rm LB+xadd.s
$GCC $GCCOPTS $LINKOPTS -o LB.exe affinity.o outs.o utils.o litmus_rand.o LB.c
$GCC $GCCOPTS -S LB.c && awk -f show.awk LB.s > LB.t && /bin/rm LB.s
$GCC $GCCOPTS $LINKOPTS -o MP+cas+po.exe affinity.o outs.o utils.o litmus_rand.o MP+cas+po.c
$GCC $GCCOPTS -S MP+cas+po.c && awk -f show.awk MP+cas+po.s > MP+cas+po.t && /bin/rm MP+cas+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+casl+ldar.exe affinity.o outs.o utils.o litmus_rand.o MP+casl+ldar.c
$GCC $GCCOPTS -S MP+casl+ldar.c && awk -f show.awk MP+casl+ldar.s > MP+casl+ldar.t && /bin/rm MP+casl+ldar.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+addr.c
$GCC $GCCOPTS -S MP+dmb.st+addr.c && awk -f show.awk MP+dmb.st+addr.s > MP+dmb.st+addr.t && /bin/rm MP+dmb.st+addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+ctrl.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+ctrl.c
$GCC $GCCOPTS -S MP+dmb.st+ctrl.c && awk -f show.awk MP+dmb.st+ctrl.s > MP+dmb.st+ctrl.t && /bin/rm MP+dmb.st+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+ctrlisb.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+ctrlisb.c
$GCC $GCCOPTS -S MP+dmb.st+ctrlisb.c && awk -f show.awk MP+dmb.st+ctrlisb.s > MP+dmb.st+ctrlisb.t && /bin/rm MP+dmb.st+ctrlisb.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.st+dmb.ld.c && awk -f show.awk MP+dmb.st+dmb.ld.s > MP+dmb.st+dmb.ld.t && /bin/rm MP+dmb.st+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+po.c
$GCC $GCCOPTS -S MP+dmb.st+po.c && awk -f show.awk MP+dmb.st+po.s > MP+dmb.st+po.t && /bin/rm MP+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+cas-addrRs.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+cas-addrRs.c
$GCC $GCCOPTS -S MP+dmb.sy+cas-addrRs.c && awk -f show.awk MP+dmb.sy+cas-addrRs.s > MP+dmb.sy+cas-addrRs.t && /bin/rm MP+dmb.sy+cas-addrRs.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casa-addrRs.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casa-addrRs.c
$GCC $GCCOPTS -S MP+dmb.sy+casa-addrRs.c && awk -f show.awk MP+dmb.sy+casa-addrRs.s > MP+dmb.sy+casa-addrRs.t && /bin/rm MP+dmb.sy+casa-addrRs.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casal-addrRs.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casal-addrRs.c
$GCC $GCCOPTS -S MP+dmb.sy+casal-addrRs.c && awk -f show.awk MP+dmb.sy+casal-addrRs.s > MP+dmb.sy+casal-addrRs.t && /bin/rm MP+dmb.sy+casal-addrRs.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casl-addrRs.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casl-addrRs.c
$GCC $GCCOPTS -S MP+dmb.sy+casl-addrRs.c && awk -f show.awk MP+dmb.sy+casl-addrRs.s > MP+dmb.sy+casl-addrRs.t && /bin/rm MP+dmb.sy+casl-addrRs.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+data-rfi-ldar.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+data-rfi-ldar.c
$GCC $GCCOPTS -S MP+dmb.sy+data-rfi-ldar.c && awk -f show.awk MP+dmb.sy+data-rfi-ldar.s > MP+dmb.sy+data-rfi-ldar.t && /bin/rm MP+dmb.sy+data-rfi-ldar.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+data-rfi-ldr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+data-rfi-ldr.c
$GCC $GCCOPTS -S MP+dmb.sy+data-rfi-ldr.c && awk -f show.awk MP+dmb.sy+data-rfi-ldr.s > MP+dmb.sy+data-rfi-ldr.t && /bin/rm MP+dmb.sy+data-rfi-ldr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldr-addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldr-addr.c
$GCC $GCCOPTS -S MP+dmb.sy+ldr-addr.c && awk -f show.awk MP+dmb.sy+ldr-addr.s > MP+dmb.sy+ldr-addr.t && /bin/rm MP+dmb.sy+ldr-addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+addr.exe affinity.o outs.o utils.o litmus_rand.o MP+po+addr.c
$GCC $GCCOPTS -S MP+po+addr.c && awk -f show.awk MP+po+addr.s > MP+po+addr.t && /bin/rm MP+po+addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+po+dmb.ld.c
$GCC $GCCOPTS -S MP+po+dmb.ld.c && awk -f show.awk MP+po+dmb.ld.s > MP+po+dmb.ld.t && /bin/rm MP+po+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+stlr+ldar.exe affinity.o outs.o utils.o litmus_rand.o MP+stlr+ldar.c
$GCC $GCCOPTS -S MP+stlr+ldar.c && awk -f show.awk MP+stlr+ldar.s > MP+stlr+ldar.t && /bin/rm MP+stlr+ldar.s
$GCC $GCCOPTS $LINKOPTS -o MP+stlr+ldr-str-rfi-ldar.exe affinity.o outs.o utils.o litmus_rand.o MP+stlr+ldr-str-rfi-ldar.c
$GCC $GCCOPTS -S MP+stlr+ldr-str-rfi-ldar.c && awk -f show.awk MP+stlr+ldr-str-rfi-ldar.s > MP+stlr+ldr-str-rfi-ldar.t && /bin/rm MP+stlr+ldr-str-rfi-ldar.s
$GCC $GCCOPTS $LINKOPTS -o MP+stlr+swp-rfi-ldar.exe affinity.o outs.o utils.o litmus_rand.o MP+stlr+swp-rfi-ldar.c
$GCC $GCCOPTS -S MP+stlr+swp-rfi-ldar.c && awk -f show.awk MP+stlr+swp-rfi-ldar.s > MP+stlr+swp-rfi-ldar.t && /bin/rm MP+stlr+swp-rfi-ldar.s
$GCC $GCCOPTS $LINKOPTS -o MP+xadd+po.exe affinity.o outs.o utils.o litmus_rand.o MP+xadd+po.c
$GCC $GCCOPTS -S MP+xadd+po.c && awk -f show.awk MP+xadd+po.s > MP+xadd+po.t && /bin/rm MP+xadd+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+xaddl+ldar.exe affinity.o outs.o utils.o litmus_rand.o MP+xaddl+ldar.c
$GCC $GCCOPTS -S MP+xaddl+ldar.c && awk -f show.awk MP+xaddl+ldar.s > MP+xaddl+ldar.t && /bin/rm MP+xaddl+ldar.s
$GCC $GCCOPTS $LINKOPTS -o SB+cas.exe affinity.o outs.o utils.o litmus_rand.o SB+cas.c
$GCC $GCCOPTS -S SB+cas.c && awk -f show.awk SB+cas.s > SB+cas.t && /bin/rm SB+cas.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.st-rfi-ldar+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.st-rfi-ldar+dmb.sy.c
$GCC $GCCOPTS -S SB+dmb.st-rfi-ldar+dmb.sy.c && awk -f show.awk SB+dmb.st-rfi-ldar+dmb.sy.s > SB+dmb.st-rfi-ldar+dmb.sy.t && /bin/rm SB+dmb.st-rfi-ldar+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sy.c
$GCC $GCCOPTS -S SB+dmb.sy.c && awk -f show.awk SB+dmb.sy.s > SB+dmb.sy.t && /bin/rm SB+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+rfi-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o SB+rfi-dmb.ld.c
$GCC $GCCOPTS -S SB+rfi-dmb.ld.c && awk -f show.awk SB+rfi-dmb.ld.s > SB+rfi-dmb.ld.t && /bin/rm SB+rfi-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o SB+swp-rfi-ldar+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+swp-rfi-ldar+dmb.sy.c
$GCC $GCCOPTS -S SB+swp-rfi-ldar+dmb.sy.c && awk -f show.awk SB+swp-rfi-ldar+dmb.sy.s > SB+swp-rfi-ldar+dmb.sy.t && /bin/rm SB+swp-rfi-ldar+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+xadd.exe affinity.o outs.o utils.o litmus_rand.o SB+xadd.c
$GCC $GCCOPTS -S SB+xadd.c && awk -f show.awk SB+xadd.s > SB+xadd.t && /bin/rm SB+xadd.s
$GCC $GCCOPTS $LINKOPTS -o SB.exe affinity.o outs.o utils.o litmus_rand.o SB.c
$GCC $GCCOPTS -S SB.c && awk -f show.awk SB.s > SB.t && /bin/rm SB.s
$GCC $GCCOPTS $LINKOPTS -o SWPAtomic.exe affinity.o outs.o utils.o litmus_rand.o SWPAtomic.c
$GCC $GCCOPTS -S SWPAtomic.c && awk -f show.awk SWPAtomic.s > SWPAtomic.t && /bin/rm SWPAtomic.s
$GCC $GCCOPTS $LINKOPTS -o WRC+casdata+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+casdata+addr.c
$GCC $GCCOPTS -S WRC+casdata+addr.c && awk -f show.awk WRC+casdata+addr.s > WRC+casdata+addr.t && /bin/rm WRC+casdata+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ctrl+ctrlisb.exe affinity.o outs.o utils.o litmus_rand.o WRC+ctrl+ctrlisb.c
$GCC $GCCOPTS -S WRC+ctrl+ctrlisb.c && awk -f show.awk WRC+ctrl+ctrlisb.s > WRC+ctrl+ctrlisb.t && /bin/rm WRC+ctrl+ctrlisb.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ctrl+po.exe affinity.o outs.o utils.o litmus_rand.o WRC+ctrl+po.c
$GCC $GCCOPTS -S WRC+ctrl+po.c && awk -f show.awk WRC+ctrl+po.s > WRC+ctrl+po.t && /bin/rm WRC+ctrl+po.s
$GCC $GCCOPTS $LINKOPTS -o WRC+data+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+data+addr.c
$GCC $GCCOPTS -S WRC+data+addr.c && awk -f show.awk WRC+data+addr.s > WRC+data+addr.t && /bin/rm WRC+data+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+stlr+swp+ldar.exe affinity.o outs.o utils.o litmus_rand.o WRC+stlr+swp+ldar.c
$GCC $GCCOPTS -S WRC+stlr+swp+ldar.c && awk -f show.awk WRC+stlr+swp+ldar.s > WRC+stlr+swp+ldar.t && /bin/rm WRC+stlr+swp+ldar.s
$GCC $GCCOPTS $LINKOPTS -o WRC+swpdata+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+swpdata+addr.c
$GCC $GCCOPTS -S WRC+swpdata+addr.c && awk -f show.awk WRC+swpdata+addr.s > WRC+swpdata+addr.t && /bin/rm WRC+swpdata+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+swpdata+po.exe affinity.o outs.o utils.o litmus_rand.o WRC+swpdata+po.c
$GCC $GCCOPTS -S WRC+swpdata+po.c && awk -f show.awk WRC+swpdata+po.s > WRC+swpdata+po.t && /bin/rm WRC+swpdata+po.s
$GCC $GCCOPTS $LINKOPTS -o WRC+xadddata+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+xadddata+addr.c
$GCC $GCCOPTS -S WRC+xadddata+addr.c && awk -f show.awk WRC+xadddata+addr.s > WRC+xadddata+addr.t && /bin/rm WRC+xadddata+addr.s
$GCC $GCCOPTS $LINKOPTS -o XADDAtomic.exe affinity.o outs.o utils.o litmus_rand.o XADDAtomic.c
$GCC $GCCOPTS -S XADDAtomic.c && awk -f show.awk XADDAtomic.s > XADDAtomic.t && /bin/rm XADDAtomic.s
$GCC $GCCOPTS $LINKOPTS -o XADDValue.exe affinity.o outs.o utils.o litmus_rand.o XADDValue.c
$GCC $GCCOPTS -S XADDValue.c && awk -f show.awk XADDValue.s > XADDValue.t && /bin/rm XADDValue.s
