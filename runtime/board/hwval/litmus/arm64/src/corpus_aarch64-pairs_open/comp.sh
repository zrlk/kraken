#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o LB+data-stxp-arr.exe affinity.o outs.o utils.o litmus_rand.o LB+data-stxp-arr.c
$GCC $GCCOPTS -S LB+data-stxp-arr.c && awk -f show.awk LB+data-stxp-arr.s > LB+data-stxp-arr.t && /bin/rm LB+data-stxp-arr.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-stxp-i128.exe affinity.o outs.o utils.o litmus_rand.o LB+data-stxp-i128.c
$GCC $GCCOPTS -S LB+data-stxp-i128.c && awk -f show.awk LB+data-stxp-i128.s > LB+data-stxp-i128.t && /bin/rm LB+data-stxp-i128.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-stxpw-i64.exe affinity.o outs.o utils.o litmus_rand.o LB+data-stxpw-i64.c
$GCC $GCCOPTS -S LB+data-stxpw-i64.c && awk -f show.awk LB+data-stxpw-i64.s > LB+data-stxpw-i64.t && /bin/rm LB+data-stxpw-i64.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-stxr-ok.exe affinity.o outs.o utils.o litmus_rand.o LB+data-stxr-ok.c
$GCC $GCCOPTS -S LB+data-stxr-ok.c && awk -f show.awk LB+data-stxr-ok.s > LB+data-stxr-ok.t && /bin/rm LB+data-stxr-ok.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-stxr.exe affinity.o outs.o utils.o litmus_rand.o LB+data-stxr.c
$GCC $GCCOPTS -S LB+data-stxr.c && awk -f show.awk LB+data-stxr.s > LB+data-stxr.t && /bin/rm LB+data-stxr.s
