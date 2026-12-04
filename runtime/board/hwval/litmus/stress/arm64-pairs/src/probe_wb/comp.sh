#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+addr.c
$GCC $GCCOPTS -S MP+dmb.st+addr.c && awk -f show.awk MP+dmb.st+addr.s > MP+dmb.st+addr.t && /bin/rm MP+dmb.st+addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+ldr-wb.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+ldr-wb.c
$GCC $GCCOPTS -S MP+dmb.st+ldr-wb.c && awk -f show.awk MP+dmb.st+ldr-wb.s > MP+dmb.st+ldr-wb.t && /bin/rm MP+dmb.st+ldr-wb.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+str-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+str-po.c
$GCC $GCCOPTS -S MP+dmb.st+str-po.c && awk -f show.awk MP+dmb.st+str-po.s > MP+dmb.st+str-po.t && /bin/rm MP+dmb.st+str-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+wb.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+wb.c
$GCC $GCCOPTS -S MP+dmb.st+wb.c && awk -f show.awk MP+dmb.st+wb.s > MP+dmb.st+wb.t && /bin/rm MP+dmb.st+wb.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+wb8.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+wb8.c
$GCC $GCCOPTS -S MP+dmb.st+wb8.c && awk -f show.awk MP+dmb.st+wb8.s > MP+dmb.st+wb8.t && /bin/rm MP+dmb.st+wb8.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+wbpre.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+wbpre.c
$GCC $GCCOPTS -S MP+dmb.st+wbpre.c && awk -f show.awk MP+dmb.st+wbpre.s > MP+dmb.st+wbpre.t && /bin/rm MP+dmb.st+wbpre.s
