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
$GCC $GCCOPTS $LINKOPTS -o IRIW.exe affinity.o outs.o utils.o litmus_rand.o IRIW.c
$GCC $GCCOPTS -S IRIW.c && awk -f show.awk IRIW.s > IRIW.t && /bin/rm IRIW.s
$GCC $GCCOPTS $LINKOPTS -o ISA2.exe affinity.o outs.o utils.o litmus_rand.o ISA2.c
$GCC $GCCOPTS -S ISA2.c && awk -f show.awk ISA2.s > ISA2.t && /bin/rm ISA2.s
$GCC $GCCOPTS $LINKOPTS -o LB.exe affinity.o outs.o utils.o litmus_rand.o LB.c
$GCC $GCCOPTS -S LB.c && awk -f show.awk LB.s > LB.t && /bin/rm LB.s
$GCC $GCCOPTS $LINKOPTS -o MP.exe affinity.o outs.o utils.o litmus_rand.o MP.c
$GCC $GCCOPTS -S MP.c && awk -f show.awk MP.s > MP.t && /bin/rm MP.s
$GCC $GCCOPTS $LINKOPTS -o R+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o R+po+mfence.c
$GCC $GCCOPTS -S R+po+mfence.c && awk -f show.awk R+po+mfence.s > R+po+mfence.t && /bin/rm R+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o R+po+poana.exe affinity.o outs.o utils.o litmus_rand.o R+po+poana.c
$GCC $GCCOPTS -S R+po+poana.c && awk -f show.awk R+po+poana.s > R+po+poana.t && /bin/rm R+po+poana.s
$GCC $GCCOPTS $LINKOPTS -o R.exe affinity.o outs.o utils.o litmus_rand.o R.c
$GCC $GCCOPTS -S R.c && awk -f show.awk R.s > R.t && /bin/rm R.s
$GCC $GCCOPTS $LINKOPTS -o RWC+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o RWC+po+mfence.c
$GCC $GCCOPTS -S RWC+po+mfence.c && awk -f show.awk RWC+po+mfence.s > RWC+po+mfence.t && /bin/rm RWC+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o RWC.exe affinity.o outs.o utils.o litmus_rand.o RWC.c
$GCC $GCCOPTS -S RWC.c && awk -f show.awk RWC.s > RWC.t && /bin/rm RWC.s
$GCC $GCCOPTS $LINKOPTS -o S.exe affinity.o outs.o utils.o litmus_rand.o S.c
$GCC $GCCOPTS -S S.c && awk -f show.awk S.s > S.t && /bin/rm S.s
$GCC $GCCOPTS $LINKOPTS -o SB+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o SB+mfence+po.c
$GCC $GCCOPTS -S SB+mfence+po.c && awk -f show.awk SB+mfence+po.s > SB+mfence+po.t && /bin/rm SB+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o SB+mfence+poana.exe affinity.o outs.o utils.o litmus_rand.o SB+mfence+poana.c
$GCC $GCCOPTS -S SB+mfence+poana.c && awk -f show.awk SB+mfence+poana.s > SB+mfence+poana.t && /bin/rm SB+mfence+poana.s
$GCC $GCCOPTS $LINKOPTS -o SB+mfences.exe affinity.o outs.o utils.o litmus_rand.o SB+mfences.c
$GCC $GCCOPTS -S SB+mfences.c && awk -f show.awk SB+mfences.s > SB+mfences.t && /bin/rm SB+mfences.s
$GCC $GCCOPTS $LINKOPTS -o SB+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o SB+po+mfence.c
$GCC $GCCOPTS -S SB+po+mfence.c && awk -f show.awk SB+po+mfence.s > SB+po+mfence.t && /bin/rm SB+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o SB+po+poana.exe affinity.o outs.o utils.o litmus_rand.o SB+po+poana.c
$GCC $GCCOPTS -S SB+po+poana.c && awk -f show.awk SB+po+poana.s > SB+po+poana.t && /bin/rm SB+po+poana.s
$GCC $GCCOPTS $LINKOPTS -o SB+poanas.exe affinity.o outs.o utils.o litmus_rand.o SB+poanas.c
$GCC $GCCOPTS -S SB+poanas.c && awk -f show.awk SB+poanas.s > SB+poanas.t && /bin/rm SB+poanas.s
$GCC $GCCOPTS $LINKOPTS -o SB.exe affinity.o outs.o utils.o litmus_rand.o SB.c
$GCC $GCCOPTS -S SB.c && awk -f show.awk SB.s > SB.t && /bin/rm SB.s
$GCC $GCCOPTS $LINKOPTS -o WRC.exe affinity.o outs.o utils.o litmus_rand.o WRC.c
$GCC $GCCOPTS -S WRC.c && awk -f show.awk WRC.s > WRC.t && /bin/rm WRC.s
