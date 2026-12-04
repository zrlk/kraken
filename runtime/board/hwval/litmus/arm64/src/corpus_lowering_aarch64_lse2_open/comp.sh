#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o MP+caspal-arr+caspal-rd.exe affinity.o outs.o utils.o litmus_rand.o MP+caspal-arr+caspal-rd.c
$GCC $GCCOPTS -S MP+caspal-arr+caspal-rd.c && awk -f show.awk MP+caspal-arr+caspal-rd.s > MP+caspal-arr+caspal-rd.t && /bin/rm MP+caspal-arr+caspal-rd.s
$GCC $GCCOPTS $LINKOPTS -o MP+caspal-arr+ldp.exe affinity.o outs.o utils.o litmus_rand.o MP+caspal-arr+ldp.c
$GCC $GCCOPTS -S MP+caspal-arr+ldp.c && awk -f show.awk MP+caspal-arr+ldp.s > MP+caspal-arr+ldp.t && /bin/rm MP+caspal-arr+ldp.s
