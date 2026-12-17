#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o SB+ldset-fences.exe affinity.o outs.o utils.o litmus_rand.o SB+ldset-fences.c
$GCC $GCCOPTS -S SB+ldset-fences.c && awk -f show.awk SB+ldset-fences.s > SB+ldset-fences.t && /bin/rm SB+ldset-fences.s
$GCC $GCCOPTS $LINKOPTS -o SB+ldsetal-fences.exe affinity.o outs.o utils.o litmus_rand.o SB+ldsetal-fences.c
$GCC $GCCOPTS -S SB+ldsetal-fences.c && awk -f show.awk SB+ldsetal-fences.s > SB+ldsetal-fences.t && /bin/rm SB+ldsetal-fences.s
$GCC $GCCOPTS $LINKOPTS -o SB+ldsetals.exe affinity.o outs.o utils.o litmus_rand.o SB+ldsetals.c
$GCC $GCCOPTS -S SB+ldsetals.c && awk -f show.awk SB+ldsetals.s > SB+ldsetals.t && /bin/rm SB+ldsetals.s
$GCC $GCCOPTS $LINKOPTS -o SB+ldsets.exe affinity.o outs.o utils.o litmus_rand.o SB+ldsets.c
$GCC $GCCOPTS -S SB+ldsets.c && awk -f show.awk SB+ldsets.s > SB+ldsets.t && /bin/rm SB+ldsets.s
$GCC $GCCOPTS $LINKOPTS -o SB+swp-fences.exe affinity.o outs.o utils.o litmus_rand.o SB+swp-fences.c
$GCC $GCCOPTS -S SB+swp-fences.c && awk -f show.awk SB+swp-fences.s > SB+swp-fences.t && /bin/rm SB+swp-fences.s
$GCC $GCCOPTS $LINKOPTS -o SB+swpal-fences.exe affinity.o outs.o utils.o litmus_rand.o SB+swpal-fences.c
$GCC $GCCOPTS -S SB+swpal-fences.c && awk -f show.awk SB+swpal-fences.s > SB+swpal-fences.t && /bin/rm SB+swpal-fences.s
$GCC $GCCOPTS $LINKOPTS -o SB+swpals.exe affinity.o outs.o utils.o litmus_rand.o SB+swpals.c
$GCC $GCCOPTS -S SB+swpals.c && awk -f show.awk SB+swpals.s > SB+swpals.t && /bin/rm SB+swpals.s
$GCC $GCCOPTS $LINKOPTS -o SB+swps.exe affinity.o outs.o utils.o litmus_rand.o SB+swps.c
$GCC $GCCOPTS -S SB+swps.c && awk -f show.awk SB+swps.s > SB+swps.t && /bin/rm SB+swps.s
