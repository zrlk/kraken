#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -fomit-frame-pointer -O2 -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o CASAtomic.exe affinity.o outs.o utils.o litmus_rand.o CASAtomic.c
$GCC $GCCOPTS -S CASAtomic.c && awk -f show.awk CASAtomic.s > CASAtomic.t && /bin/rm CASAtomic.s
$GCC $GCCOPTS $LINKOPTS -o CoRR.exe affinity.o outs.o utils.o litmus_rand.o CoRR.c
$GCC $GCCOPTS -S CoRR.c && awk -f show.awk CoRR.s > CoRR.t && /bin/rm CoRR.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+mfence.exe affinity.o outs.o utils.o litmus_rand.o IRIW+mfence.c
$GCC $GCCOPTS -S IRIW+mfence.c && awk -f show.awk IRIW+mfence.s > IRIW+mfence.t && /bin/rm IRIW+mfence.s
$GCC $GCCOPTS $LINKOPTS -o IRIW.exe affinity.o outs.o utils.o litmus_rand.o IRIW.c
$GCC $GCCOPTS -S IRIW.c && awk -f show.awk IRIW.s > IRIW.t && /bin/rm IRIW.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas.exe affinity.o outs.o utils.o litmus_rand.o LB+cas.c
$GCC $GCCOPTS -S LB+cas.c && awk -f show.awk LB+cas.s > LB+cas.t && /bin/rm LB+cas.s
$GCC $GCCOPTS $LINKOPTS -o LB+xadd.exe affinity.o outs.o utils.o litmus_rand.o LB+xadd.c
$GCC $GCCOPTS -S LB+xadd.c && awk -f show.awk LB+xadd.s > LB+xadd.t && /bin/rm LB+xadd.s
$GCC $GCCOPTS $LINKOPTS -o LB.exe affinity.o outs.o utils.o litmus_rand.o LB.c
$GCC $GCCOPTS -S LB.c && awk -f show.awk LB.s > LB.t && /bin/rm LB.s
$GCC $GCCOPTS $LINKOPTS -o MP+cas+po.exe affinity.o outs.o utils.o litmus_rand.o MP+cas+po.c
$GCC $GCCOPTS -S MP+cas+po.c && awk -f show.awk MP+cas+po.s > MP+cas+po.t && /bin/rm MP+cas+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+xadd+po.exe affinity.o outs.o utils.o litmus_rand.o MP+xadd+po.c
$GCC $GCCOPTS -S MP+xadd+po.c && awk -f show.awk MP+xadd+po.s > MP+xadd+po.t && /bin/rm MP+xadd+po.s
$GCC $GCCOPTS $LINKOPTS -o MP.exe affinity.o outs.o utils.o litmus_rand.o MP.c
$GCC $GCCOPTS -S MP.c && awk -f show.awk MP.s > MP.t && /bin/rm MP.s
$GCC $GCCOPTS $LINKOPTS -o SB+cas.exe affinity.o outs.o utils.o litmus_rand.o SB+cas.c
$GCC $GCCOPTS -S SB+cas.c && awk -f show.awk SB+cas.s > SB+cas.t && /bin/rm SB+cas.s
$GCC $GCCOPTS $LINKOPTS -o SB+cmpxchg-fails.exe affinity.o outs.o utils.o litmus_rand.o SB+cmpxchg-fails.c
$GCC $GCCOPTS -S SB+cmpxchg-fails.c && awk -f show.awk SB+cmpxchg-fails.s > SB+cmpxchg-fails.t && /bin/rm SB+cmpxchg-fails.s
$GCC $GCCOPTS $LINKOPTS -o SB+mfence.exe affinity.o outs.o utils.o litmus_rand.o SB+mfence.c
$GCC $GCCOPTS -S SB+mfence.c && awk -f show.awk SB+mfence.s > SB+mfence.t && /bin/rm SB+mfence.s
$GCC $GCCOPTS $LINKOPTS -o SB+rfi-pos.exe affinity.o outs.o utils.o litmus_rand.o SB+rfi-pos.c
$GCC $GCCOPTS -S SB+rfi-pos.c && awk -f show.awk SB+rfi-pos.s > SB+rfi-pos.t && /bin/rm SB+rfi-pos.s
$GCC $GCCOPTS $LINKOPTS -o SB+xadd.exe affinity.o outs.o utils.o litmus_rand.o SB+xadd.c
$GCC $GCCOPTS -S SB+xadd.c && awk -f show.awk SB+xadd.s > SB+xadd.t && /bin/rm SB+xadd.s
$GCC $GCCOPTS $LINKOPTS -o SB.exe affinity.o outs.o utils.o litmus_rand.o SB.c
$GCC $GCCOPTS -S SB.c && awk -f show.awk SB.s > SB.t && /bin/rm SB.s
$GCC $GCCOPTS $LINKOPTS -o SWPAtomic.exe affinity.o outs.o utils.o litmus_rand.o SWPAtomic.c
$GCC $GCCOPTS -S SWPAtomic.c && awk -f show.awk SWPAtomic.s > SWPAtomic.t && /bin/rm SWPAtomic.s
$GCC $GCCOPTS $LINKOPTS -o WRC+cmpxchgdata.exe affinity.o outs.o utils.o litmus_rand.o WRC+cmpxchgdata.c
$GCC $GCCOPTS -S WRC+cmpxchgdata.c && awk -f show.awk WRC+cmpxchgdata.s > WRC+cmpxchgdata.t && /bin/rm WRC+cmpxchgdata.s
$GCC $GCCOPTS $LINKOPTS -o WRC+xchgdata.exe affinity.o outs.o utils.o litmus_rand.o WRC+xchgdata.c
$GCC $GCCOPTS -S WRC+xchgdata.c && awk -f show.awk WRC+xchgdata.s > WRC+xchgdata.t && /bin/rm WRC+xchgdata.s
$GCC $GCCOPTS $LINKOPTS -o XADDValue.exe affinity.o outs.o utils.o litmus_rand.o XADDValue.c
$GCC $GCCOPTS -S XADDValue.c && awk -f show.awk XADDValue.s > XADDValue.t && /bin/rm XADDValue.s
