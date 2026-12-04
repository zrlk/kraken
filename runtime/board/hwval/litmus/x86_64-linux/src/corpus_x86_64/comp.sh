#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -fomit-frame-pointer -O2 -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o 2+2W.exe affinity.o outs.o utils.o litmus_rand.o 2+2W.c
$GCC $GCCOPTS -S 2+2W.c && awk -f show.awk 2+2W.s > 2+2W.t && /bin/rm 2+2W.s
$GCC $GCCOPTS $LINKOPTS -o LB.exe affinity.o outs.o utils.o litmus_rand.o LB.c
$GCC $GCCOPTS -S LB.c && awk -f show.awk LB.s > LB.t && /bin/rm LB.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+po-rfi-po.exe affinity.o outs.o utils.o litmus_rand.o MP+po+po-rfi-po.c
$GCC $GCCOPTS -S MP+po+po-rfi-po.c && awk -f show.awk MP+po+po-rfi-po.s > MP+po+po-rfi-po.t && /bin/rm MP+po+po-rfi-po.s
$GCC $GCCOPTS $LINKOPTS -o MP.exe affinity.o outs.o utils.o litmus_rand.o MP.c
$GCC $GCCOPTS -S MP.c && awk -f show.awk MP.s > MP.t && /bin/rm MP.s
$GCC $GCCOPTS $LINKOPTS -o R+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o R+po+mfence.c
$GCC $GCCOPTS -S R+po+mfence.c && awk -f show.awk R+po+mfence.s > R+po+mfence.t && /bin/rm R+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o R+po+po-rfi-po.exe affinity.o outs.o utils.o litmus_rand.o R+po+po-rfi-po.c
$GCC $GCCOPTS -S R+po+po-rfi-po.c && awk -f show.awk R+po+po-rfi-po.s > R+po+po-rfi-po.t && /bin/rm R+po+po-rfi-po.s
$GCC $GCCOPTS $LINKOPTS -o R+po+rfi-po.exe affinity.o outs.o utils.o litmus_rand.o R+po+rfi-po.c
$GCC $GCCOPTS -S R+po+rfi-po.c && awk -f show.awk R+po+rfi-po.s > R+po+rfi-po.t && /bin/rm R+po+rfi-po.s
$GCC $GCCOPTS $LINKOPTS -o R.exe affinity.o outs.o utils.o litmus_rand.o R.c
$GCC $GCCOPTS -S R.c && awk -f show.awk R.s > R.t && /bin/rm R.s
$GCC $GCCOPTS $LINKOPTS -o RWC+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o RWC+po+mfence.c
$GCC $GCCOPTS -S RWC+po+mfence.c && awk -f show.awk RWC+po+mfence.s > RWC+po+mfence.t && /bin/rm RWC+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o RWC+po+rfi-po.exe affinity.o outs.o utils.o litmus_rand.o RWC+po+rfi-po.c
$GCC $GCCOPTS -S RWC+po+rfi-po.c && awk -f show.awk RWC+po+rfi-po.s > RWC+po+rfi-po.t && /bin/rm RWC+po+rfi-po.s
$GCC $GCCOPTS $LINKOPTS -o RWC.exe affinity.o outs.o utils.o litmus_rand.o RWC.c
$GCC $GCCOPTS -S RWC.c && awk -f show.awk RWC.s > RWC.t && /bin/rm RWC.s
$GCC $GCCOPTS $LINKOPTS -o S.exe affinity.o outs.o utils.o litmus_rand.o S.c
$GCC $GCCOPTS -S S.c && awk -f show.awk S.s > S.t && /bin/rm S.s
$GCC $GCCOPTS $LINKOPTS -o SB+mfence+po-rfi-po.exe affinity.o outs.o utils.o litmus_rand.o SB+mfence+po-rfi-po.c
$GCC $GCCOPTS -S SB+mfence+po-rfi-po.c && awk -f show.awk SB+mfence+po-rfi-po.s > SB+mfence+po-rfi-po.t && /bin/rm SB+mfence+po-rfi-po.s
$GCC $GCCOPTS $LINKOPTS -o SB+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o SB+mfence+po.c
$GCC $GCCOPTS -S SB+mfence+po.c && awk -f show.awk SB+mfence+po.s > SB+mfence+po.t && /bin/rm SB+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o SB+mfence+rfi-po.exe affinity.o outs.o utils.o litmus_rand.o SB+mfence+rfi-po.c
$GCC $GCCOPTS -S SB+mfence+rfi-po.c && awk -f show.awk SB+mfence+rfi-po.s > SB+mfence+rfi-po.t && /bin/rm SB+mfence+rfi-po.s
$GCC $GCCOPTS $LINKOPTS -o SB+mfences.exe affinity.o outs.o utils.o litmus_rand.o SB+mfences.c
$GCC $GCCOPTS -S SB+mfences.c && awk -f show.awk SB+mfences.s > SB+mfences.t && /bin/rm SB+mfences.s
$GCC $GCCOPTS $LINKOPTS -o SB+po+po-rfi-po.exe affinity.o outs.o utils.o litmus_rand.o SB+po+po-rfi-po.c
$GCC $GCCOPTS -S SB+po+po-rfi-po.c && awk -f show.awk SB+po+po-rfi-po.s > SB+po+po-rfi-po.t && /bin/rm SB+po+po-rfi-po.s
$GCC $GCCOPTS $LINKOPTS -o SB+po+rfi-po.exe affinity.o outs.o utils.o litmus_rand.o SB+po+rfi-po.c
$GCC $GCCOPTS -S SB+po+rfi-po.c && awk -f show.awk SB+po+rfi-po.s > SB+po+rfi-po.t && /bin/rm SB+po+rfi-po.s
$GCC $GCCOPTS $LINKOPTS -o SB+rfi-po+po-rfi-po.exe affinity.o outs.o utils.o litmus_rand.o SB+rfi-po+po-rfi-po.c
$GCC $GCCOPTS -S SB+rfi-po+po-rfi-po.c && awk -f show.awk SB+rfi-po+po-rfi-po.s > SB+rfi-po+po-rfi-po.t && /bin/rm SB+rfi-po+po-rfi-po.s
$GCC $GCCOPTS $LINKOPTS -o SB+rfi-pos.exe affinity.o outs.o utils.o litmus_rand.o SB+rfi-pos.c
$GCC $GCCOPTS -S SB+rfi-pos.c && awk -f show.awk SB+rfi-pos.s > SB+rfi-pos.t && /bin/rm SB+rfi-pos.s
$GCC $GCCOPTS $LINKOPTS -o SB.exe affinity.o outs.o utils.o litmus_rand.o SB.c
$GCC $GCCOPTS -S SB.c && awk -f show.awk SB.s > SB.t && /bin/rm SB.s
$GCC $GCCOPTS $LINKOPTS -o WRC.exe affinity.o outs.o utils.o litmus_rand.o WRC.c
$GCC $GCCOPTS -S WRC.c && awk -f show.awk WRC.s > WRC.t && /bin/rm WRC.s
$GCC $GCCOPTS $LINKOPTS -o WRR+2W.exe affinity.o outs.o utils.o litmus_rand.o WRR+2W.c
$GCC $GCCOPTS -S WRR+2W.c && awk -f show.awk WRR+2W.s > WRR+2W.t && /bin/rm WRR+2W.s
$GCC $GCCOPTS $LINKOPTS -o WRW+2W.exe affinity.o outs.o utils.o litmus_rand.o WRW+2W.c
$GCC $GCCOPTS -S WRW+2W.c && awk -f show.awk WRW+2W.s > WRW+2W.t && /bin/rm WRW+2W.s
$GCC $GCCOPTS $LINKOPTS -o WRW+WR+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o WRW+WR+po+mfence.c
$GCC $GCCOPTS -S WRW+WR+po+mfence.c && awk -f show.awk WRW+WR+po+mfence.s > WRW+WR+po+mfence.t && /bin/rm WRW+WR+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o WRW+WR+po+rfi-po.exe affinity.o outs.o utils.o litmus_rand.o WRW+WR+po+rfi-po.c
$GCC $GCCOPTS -S WRW+WR+po+rfi-po.c && awk -f show.awk WRW+WR+po+rfi-po.s > WRW+WR+po+rfi-po.t && /bin/rm WRW+WR+po+rfi-po.s
$GCC $GCCOPTS $LINKOPTS -o WRW+WR.exe affinity.o outs.o utils.o litmus_rand.o WRW+WR.c
$GCC $GCCOPTS -S WRW+WR.c && awk -f show.awk WRW+WR.s > WRW+WR.t && /bin/rm WRW+WR.s
$GCC $GCCOPTS $LINKOPTS -o WWC.exe affinity.o outs.o utils.o litmus_rand.o WWC.c
$GCC $GCCOPTS -S WWC.c && awk -f show.awk WWC.s > WWC.t && /bin/rm WWC.s
