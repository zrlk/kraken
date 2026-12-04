#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o MP+dmb+rfi-acq.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb+rfi-acq.c
$GCC $GCCOPTS -S MP+dmb+rfi-acq.c && awk -f show.awk MP+dmb+rfi-acq.s > MP+dmb+rfi-acq.t && /bin/rm MP+dmb+rfi-acq.s
$GCC $GCCOPTS $LINKOPTS -o SB+rfi-acq+dmb.exe affinity.o outs.o utils.o litmus_rand.o SB+rfi-acq+dmb.c
$GCC $GCCOPTS -S SB+rfi-acq+dmb.c && awk -f show.awk SB+rfi-acq+dmb.s > SB+rfi-acq+dmb.t && /bin/rm SB+rfi-acq+dmb.s
$GCC $GCCOPTS $LINKOPTS -o WRC+rel+cas+acq.exe affinity.o outs.o utils.o litmus_rand.o WRC+rel+cas+acq.c
$GCC $GCCOPTS -S WRC+rel+cas+acq.c && awk -f show.awk WRC+rel+cas+acq.s > WRC+rel+cas+acq.t && /bin/rm WRC+rel+cas+acq.s
$GCC $GCCOPTS $LINKOPTS -o WRC+rel+casa+acq.exe affinity.o outs.o utils.o litmus_rand.o WRC+rel+casa+acq.c
$GCC $GCCOPTS -S WRC+rel+casa+acq.c && awk -f show.awk WRC+rel+casa+acq.s > WRC+rel+casa+acq.t && /bin/rm WRC+rel+casa+acq.s
$GCC $GCCOPTS $LINKOPTS -o WRC+rel+casal+acq.exe affinity.o outs.o utils.o litmus_rand.o WRC+rel+casal+acq.c
$GCC $GCCOPTS -S WRC+rel+casal+acq.c && awk -f show.awk WRC+rel+casal+acq.s > WRC+rel+casal+acq.t && /bin/rm WRC+rel+casal+acq.s
$GCC $GCCOPTS $LINKOPTS -o WRC+rel+ldst+acq.exe affinity.o outs.o utils.o litmus_rand.o WRC+rel+ldst+acq.c
$GCC $GCCOPTS -S WRC+rel+ldst+acq.c && awk -f show.awk WRC+rel+ldst+acq.s > WRC+rel+ldst+acq.t && /bin/rm WRC+rel+ldst+acq.s
$GCC $GCCOPTS $LINKOPTS -o WRC+rel+st+acq.exe affinity.o outs.o utils.o litmus_rand.o WRC+rel+st+acq.c
$GCC $GCCOPTS -S WRC+rel+st+acq.c && awk -f show.awk WRC+rel+st+acq.s > WRC+rel+st+acq.t && /bin/rm WRC+rel+st+acq.s
