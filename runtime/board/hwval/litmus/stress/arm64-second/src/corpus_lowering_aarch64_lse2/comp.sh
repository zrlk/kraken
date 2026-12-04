#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o CAS+caspal-arr+casal.exe affinity.o outs.o utils.o litmus_rand.o CAS+caspal-arr+casal.c
$GCC $GCCOPTS -S CAS+caspal-arr+casal.c && awk -f show.awk CAS+caspal-arr+casal.s > CAS+caspal-arr+casal.t && /bin/rm CAS+caspal-arr+casal.s
$GCC $GCCOPTS $LINKOPTS -o CoWW+stp+caspal-i128.exe affinity.o outs.o utils.o litmus_rand.o CoWW+stp+caspal-i128.c
$GCC $GCCOPTS -S CoWW+stp+caspal-i128.c && awk -f show.awk CoWW+stp+caspal-i128.s > CoWW+stp+caspal-i128.t && /bin/rm CoWW+stp+caspal-i128.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldp-stp-i128.exe affinity.o outs.o utils.o litmus_rand.o LB+ldp-stp-i128.c
$GCC $GCCOPTS -S LB+ldp-stp-i128.c && awk -f show.awk LB+ldp-stp-i128.s > LB+ldp-stp-i128.t && /bin/rm LB+ldp-stp-i128.s
$GCC $GCCOPTS $LINKOPTS -o MP+caspal-i128+ldp.exe affinity.o outs.o utils.o litmus_rand.o MP+caspal-i128+ldp.c
$GCC $GCCOPTS -S MP+caspal-i128+ldp.c && awk -f show.awk MP+caspal-i128+ldp.s > MP+caspal-i128+ldp.t && /bin/rm MP+caspal-i128+ldp.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy-stp-i128+ldp-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy-stp-i128+ldp-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy-stp-i128+ldp-dmb.ld.c && awk -f show.awk MP+dmb.sy-stp-i128+ldp-dmb.ld.s > MP+dmb.sy-stp-i128+ldp-dmb.ld.t && /bin/rm MP+dmb.sy-stp-i128+ldp-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+po-stp-i128+ldp-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+po-stp-i128+ldp-dmb.ld.c
$GCC $GCCOPTS -S MP+po-stp-i128+ldp-dmb.ld.c && awk -f show.awk MP+po-stp-i128+ldp-dmb.ld.s > MP+po-stp-i128+ldp-dmb.ld.t && /bin/rm MP+po-stp-i128+ldp-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+stp-i128+casl+poqp-ldp.exe affinity.o outs.o utils.o litmus_rand.o MP+stp-i128+casl+poqp-ldp.c
$GCC $GCCOPTS -S MP+stp-i128+casl+poqp-ldp.c && awk -f show.awk MP+stp-i128+casl+poqp-ldp.s > MP+stp-i128+casl+poqp-ldp.t && /bin/rm MP+stp-i128+casl+poqp-ldp.s
$GCC $GCCOPTS $LINKOPTS -o MP+stp-i128+dmb.st+addr-ldp.exe affinity.o outs.o utils.o litmus_rand.o MP+stp-i128+dmb.st+addr-ldp.c
$GCC $GCCOPTS -S MP+stp-i128+dmb.st+addr-ldp.c && awk -f show.awk MP+stp-i128+dmb.st+addr-ldp.s > MP+stp-i128+dmb.st+addr-ldp.t && /bin/rm MP+stp-i128+dmb.st+addr-ldp.s
$GCC $GCCOPTS $LINKOPTS -o MP+stp-i128+dmb.st+poap-ldp.exe affinity.o outs.o utils.o litmus_rand.o MP+stp-i128+dmb.st+poap-ldp.c
$GCC $GCCOPTS -S MP+stp-i128+dmb.st+poap-ldp.c && awk -f show.awk MP+stp-i128+dmb.st+poap-ldp.s > MP+stp-i128+dmb.st+poap-ldp.t && /bin/rm MP+stp-i128+dmb.st+poap-ldp.s
$GCC $GCCOPTS $LINKOPTS -o MP+stp-i128+po+po-ldp.exe affinity.o outs.o utils.o litmus_rand.o MP+stp-i128+po+po-ldp.c
$GCC $GCCOPTS -S MP+stp-i128+po+po-ldp.c && awk -f show.awk MP+stp-i128+po+po-ldp.s > MP+stp-i128+po+po-ldp.t && /bin/rm MP+stp-i128+po+po-ldp.s
$GCC $GCCOPTS $LINKOPTS -o MP+stp-i128+popl+addr-ldp.exe affinity.o outs.o utils.o litmus_rand.o MP+stp-i128+popl+addr-ldp.c
$GCC $GCCOPTS -S MP+stp-i128+popl+addr-ldp.c && awk -f show.awk MP+stp-i128+popl+addr-ldp.s > MP+stp-i128+popl+addr-ldp.t && /bin/rm MP+stp-i128+popl+addr-ldp.s
$GCC $GCCOPTS $LINKOPTS -o MP+stp-i128+popl+casa-ldp.exe affinity.o outs.o utils.o litmus_rand.o MP+stp-i128+popl+casa-ldp.c
$GCC $GCCOPTS -S MP+stp-i128+popl+casa-ldp.c && awk -f show.awk MP+stp-i128+popl+casa-ldp.s > MP+stp-i128+popl+casa-ldp.t && /bin/rm MP+stp-i128+popl+casa-ldp.s
$GCC $GCCOPTS $LINKOPTS -o MP+stp-i128+popl+po-ldp.exe affinity.o outs.o utils.o litmus_rand.o MP+stp-i128+popl+po-ldp.c
$GCC $GCCOPTS -S MP+stp-i128+popl+po-ldp.c && awk -f show.awk MP+stp-i128+popl+po-ldp.s > MP+stp-i128+popl+po-ldp.t && /bin/rm MP+stp-i128+popl+po-ldp.s
$GCC $GCCOPTS $LINKOPTS -o MP+stp-i128+popl+poap-ldp.exe affinity.o outs.o utils.o litmus_rand.o MP+stp-i128+popl+poap-ldp.c
$GCC $GCCOPTS -S MP+stp-i128+popl+poap-ldp.c && awk -f show.awk MP+stp-i128+popl+poap-ldp.s > MP+stp-i128+popl+poap-ldp.t && /bin/rm MP+stp-i128+popl+poap-ldp.s
$GCC $GCCOPTS $LINKOPTS -o MP+stp-i128+popl+poqp-ldp.exe affinity.o outs.o utils.o litmus_rand.o MP+stp-i128+popl+poqp-ldp.c
$GCC $GCCOPTS -S MP+stp-i128+popl+poqp-ldp.c && awk -f show.awk MP+stp-i128+popl+poqp-ldp.s > MP+stp-i128+popl+poqp-ldp.t && /bin/rm MP+stp-i128+popl+poqp-ldp.s
$GCC $GCCOPTS $LINKOPTS -o MP+stp-i128-dmb.sy+ldr-dmb.ld-ldp.exe affinity.o outs.o utils.o litmus_rand.o MP+stp-i128-dmb.sy+ldr-dmb.ld-ldp.c
$GCC $GCCOPTS -S MP+stp-i128-dmb.sy+ldr-dmb.ld-ldp.c && awk -f show.awk MP+stp-i128-dmb.sy+ldr-dmb.ld-ldp.s > MP+stp-i128-dmb.sy+ldr-dmb.ld-ldp.t && /bin/rm MP+stp-i128-dmb.sy+ldr-dmb.ld-ldp.s
$GCC $GCCOPTS $LINKOPTS -o MP+stp-i128-dmb.sy+po-ldp.exe affinity.o outs.o utils.o litmus_rand.o MP+stp-i128-dmb.sy+po-ldp.c
$GCC $GCCOPTS -S MP+stp-i128-dmb.sy+po-ldp.c && awk -f show.awk MP+stp-i128-dmb.sy+po-ldp.s > MP+stp-i128-dmb.sy+po-ldp.t && /bin/rm MP+stp-i128-dmb.sy+po-ldp.s
$GCC $GCCOPTS $LINKOPTS -o SB+stp-ldp-i128+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o SB+stp-ldp-i128+dmb.sys.c
$GCC $GCCOPTS -S SB+stp-ldp-i128+dmb.sys.c && awk -f show.awk SB+stp-ldp-i128+dmb.sys.s > SB+stp-ldp-i128+dmb.sys.t && /bin/rm SB+stp-ldp-i128+dmb.sys.s
