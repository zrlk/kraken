#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o CoRR+stp-i128.exe affinity.o outs.o utils.o litmus_rand.o CoRR+stp-i128.c
$GCC $GCCOPTS -S CoRR+stp-i128.c && awk -f show.awk CoRR+stp-i128.s > CoRR+stp-i128.t && /bin/rm CoRR+stp-i128.s
$GCC $GCCOPTS $LINKOPTS -o MP+stp+ldp-arr.exe affinity.o outs.o utils.o litmus_rand.o MP+stp+ldp-arr.c
$GCC $GCCOPTS -S MP+stp+ldp-arr.c && awk -f show.awk MP+stp+ldp-arr.s > MP+stp+ldp-arr.t && /bin/rm MP+stp+ldp-arr.s
$GCC $GCCOPTS $LINKOPTS -o MP+stp+ldp-i128.exe affinity.o outs.o utils.o litmus_rand.o MP+stp+ldp-i128.c
$GCC $GCCOPTS -S MP+stp+ldp-i128.c && awk -f show.awk MP+stp+ldp-i128.s > MP+stp+ldp-i128.t && /bin/rm MP+stp+ldp-i128.s
