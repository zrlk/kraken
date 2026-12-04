#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -fomit-frame-pointer -O2 -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o 2+2W+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+mfence+po.c
$GCC $GCCOPTS -S 2+2W+mfence+po.c && awk -f show.awk 2+2W+mfence+po.s > 2+2W+mfence+po.t && /bin/rm 2+2W+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+mfences.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+mfences.c
$GCC $GCCOPTS -S 2+2W+mfences.c && awk -f show.awk 2+2W+mfences.s > 2+2W+mfences.t && /bin/rm 2+2W+mfences.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W.exe affinity.o outs.o utils.o litmus_rand.o 2+2W.c
$GCC $GCCOPTS -S 2+2W.c && awk -f show.awk 2+2W.s > 2+2W.t && /bin/rm 2+2W.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o IRIW+mfence+po.c
$GCC $GCCOPTS -S IRIW+mfence+po.c && awk -f show.awk IRIW+mfence+po.s > IRIW+mfence+po.t && /bin/rm IRIW+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+mfences.exe affinity.o outs.o utils.o litmus_rand.o IRIW+mfences.c
$GCC $GCCOPTS -S IRIW+mfences.c && awk -f show.awk IRIW+mfences.s > IRIW+mfences.t && /bin/rm IRIW+mfences.s
$GCC $GCCOPTS $LINKOPTS -o IRIW.exe affinity.o outs.o utils.o litmus_rand.o IRIW.c
$GCC $GCCOPTS -S IRIW.c && awk -f show.awk IRIW.s > IRIW.t && /bin/rm IRIW.s
$GCC $GCCOPTS $LINKOPTS -o LB+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o LB+mfence+po.c
$GCC $GCCOPTS -S LB+mfence+po.c && awk -f show.awk LB+mfence+po.s > LB+mfence+po.t && /bin/rm LB+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o LB+mfences.exe affinity.o outs.o utils.o litmus_rand.o LB+mfences.c
$GCC $GCCOPTS -S LB+mfences.c && awk -f show.awk LB+mfences.s > LB+mfences.t && /bin/rm LB+mfences.s
$GCC $GCCOPTS $LINKOPTS -o LB.exe affinity.o outs.o utils.o litmus_rand.o LB.c
$GCC $GCCOPTS -S LB.c && awk -f show.awk LB.s > LB.t && /bin/rm LB.s
$GCC $GCCOPTS $LINKOPTS -o MP+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o MP+mfence+po.c
$GCC $GCCOPTS -S MP+mfence+po.c && awk -f show.awk MP+mfence+po.s > MP+mfence+po.t && /bin/rm MP+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+mfences.exe affinity.o outs.o utils.o litmus_rand.o MP+mfences.c
$GCC $GCCOPTS -S MP+mfences.c && awk -f show.awk MP+mfences.s > MP+mfences.t && /bin/rm MP+mfences.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o MP+po+mfence.c
$GCC $GCCOPTS -S MP+po+mfence.c && awk -f show.awk MP+po+mfence.s > MP+po+mfence.t && /bin/rm MP+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o MP.exe affinity.o outs.o utils.o litmus_rand.o MP.c
$GCC $GCCOPTS -S MP.c && awk -f show.awk MP.s > MP.t && /bin/rm MP.s
$GCC $GCCOPTS $LINKOPTS -o R+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o R+mfence+po.c
$GCC $GCCOPTS -S R+mfence+po.c && awk -f show.awk R+mfence+po.s > R+mfence+po.t && /bin/rm R+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o R+mfences.exe affinity.o outs.o utils.o litmus_rand.o R+mfences.c
$GCC $GCCOPTS -S R+mfences.c && awk -f show.awk R+mfences.s > R+mfences.t && /bin/rm R+mfences.s
$GCC $GCCOPTS $LINKOPTS -o R+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o R+po+mfence.c
$GCC $GCCOPTS -S R+po+mfence.c && awk -f show.awk R+po+mfence.s > R+po+mfence.t && /bin/rm R+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o R.exe affinity.o outs.o utils.o litmus_rand.o R.c
$GCC $GCCOPTS -S R.c && awk -f show.awk R.s > R.t && /bin/rm R.s
$GCC $GCCOPTS $LINKOPTS -o RWC+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o RWC+mfence+po.c
$GCC $GCCOPTS -S RWC+mfence+po.c && awk -f show.awk RWC+mfence+po.s > RWC+mfence+po.t && /bin/rm RWC+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o RWC+mfences.exe affinity.o outs.o utils.o litmus_rand.o RWC+mfences.c
$GCC $GCCOPTS -S RWC+mfences.c && awk -f show.awk RWC+mfences.s > RWC+mfences.t && /bin/rm RWC+mfences.s
$GCC $GCCOPTS $LINKOPTS -o RWC+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o RWC+po+mfence.c
$GCC $GCCOPTS -S RWC+po+mfence.c && awk -f show.awk RWC+po+mfence.s > RWC+po+mfence.t && /bin/rm RWC+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o RWC.exe affinity.o outs.o utils.o litmus_rand.o RWC.c
$GCC $GCCOPTS -S RWC.c && awk -f show.awk RWC.s > RWC.t && /bin/rm RWC.s
$GCC $GCCOPTS $LINKOPTS -o S+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o S+mfence+po.c
$GCC $GCCOPTS -S S+mfence+po.c && awk -f show.awk S+mfence+po.s > S+mfence+po.t && /bin/rm S+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o S+mfences.exe affinity.o outs.o utils.o litmus_rand.o S+mfences.c
$GCC $GCCOPTS -S S+mfences.c && awk -f show.awk S+mfences.s > S+mfences.t && /bin/rm S+mfences.s
$GCC $GCCOPTS $LINKOPTS -o S+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o S+po+mfence.c
$GCC $GCCOPTS -S S+po+mfence.c && awk -f show.awk S+po+mfence.s > S+po+mfence.t && /bin/rm S+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o S.exe affinity.o outs.o utils.o litmus_rand.o S.c
$GCC $GCCOPTS -S S.c && awk -f show.awk S.s > S.t && /bin/rm S.s
$GCC $GCCOPTS $LINKOPTS -o SB+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o SB+mfence+po.c
$GCC $GCCOPTS -S SB+mfence+po.c && awk -f show.awk SB+mfence+po.s > SB+mfence+po.t && /bin/rm SB+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o SB+mfences.exe affinity.o outs.o utils.o litmus_rand.o SB+mfences.c
$GCC $GCCOPTS -S SB+mfences.c && awk -f show.awk SB+mfences.s > SB+mfences.t && /bin/rm SB+mfences.s
$GCC $GCCOPTS $LINKOPTS -o SB+rfi+rfi-mfence+rfi-po.exe affinity.o outs.o utils.o litmus_rand.o SB+rfi+rfi-mfence+rfi-po.c
$GCC $GCCOPTS -S SB+rfi+rfi-mfence+rfi-po.c && awk -f show.awk SB+rfi+rfi-mfence+rfi-po.s > SB+rfi+rfi-mfence+rfi-po.t && /bin/rm SB+rfi+rfi-mfence+rfi-po.s
$GCC $GCCOPTS $LINKOPTS -o SB+rfi+rfi-mfences.exe affinity.o outs.o utils.o litmus_rand.o SB+rfi+rfi-mfences.c
$GCC $GCCOPTS -S SB+rfi+rfi-mfences.c && awk -f show.awk SB+rfi+rfi-mfences.s > SB+rfi+rfi-mfences.t && /bin/rm SB+rfi+rfi-mfences.s
$GCC $GCCOPTS $LINKOPTS -o SB+rfi+rfi-pos.exe affinity.o outs.o utils.o litmus_rand.o SB+rfi+rfi-pos.c
$GCC $GCCOPTS -S SB+rfi+rfi-pos.c && awk -f show.awk SB+rfi+rfi-pos.s > SB+rfi+rfi-pos.t && /bin/rm SB+rfi+rfi-pos.s
$GCC $GCCOPTS $LINKOPTS -o SB.exe affinity.o outs.o utils.o litmus_rand.o SB.c
$GCC $GCCOPTS -S SB.c && awk -f show.awk SB.s > SB.t && /bin/rm SB.s
$GCC $GCCOPTS $LINKOPTS -o WRC+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o WRC+mfence+po.c
$GCC $GCCOPTS -S WRC+mfence+po.c && awk -f show.awk WRC+mfence+po.s > WRC+mfence+po.t && /bin/rm WRC+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o WRC+mfences.exe affinity.o outs.o utils.o litmus_rand.o WRC+mfences.c
$GCC $GCCOPTS -S WRC+mfences.c && awk -f show.awk WRC+mfences.s > WRC+mfences.t && /bin/rm WRC+mfences.s
$GCC $GCCOPTS $LINKOPTS -o WRC+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o WRC+po+mfence.c
$GCC $GCCOPTS -S WRC+po+mfence.c && awk -f show.awk WRC+po+mfence.s > WRC+po+mfence.t && /bin/rm WRC+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o WRC.exe affinity.o outs.o utils.o litmus_rand.o WRC.c
$GCC $GCCOPTS -S WRC.c && awk -f show.awk WRC.s > WRC.t && /bin/rm WRC.s
$GCC $GCCOPTS $LINKOPTS -o WWC+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o WWC+mfence+po.c
$GCC $GCCOPTS -S WWC+mfence+po.c && awk -f show.awk WWC+mfence+po.s > WWC+mfence+po.t && /bin/rm WWC+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o WWC+mfences.exe affinity.o outs.o utils.o litmus_rand.o WWC+mfences.c
$GCC $GCCOPTS -S WWC+mfences.c && awk -f show.awk WWC+mfences.s > WWC+mfences.t && /bin/rm WWC+mfences.s
$GCC $GCCOPTS $LINKOPTS -o WWC+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o WWC+po+mfence.c
$GCC $GCCOPTS -S WWC+po+mfence.c && awk -f show.awk WWC+po+mfence.s > WWC+po+mfence.t && /bin/rm WWC+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o WWC.exe affinity.o outs.o utils.o litmus_rand.o WWC.c
$GCC $GCCOPTS -S WWC.c && awk -f show.awk WWC.s > WWC.t && /bin/rm WWC.s
