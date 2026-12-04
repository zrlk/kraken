#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.st+dsb.ld.c && awk -f show.awk MP+dmb.st+dsb.ld.s > MP+dmb.st+dsb.ld.t && /bin/rm MP+dmb.st+dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+wb.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+wb.c
$GCC $GCCOPTS -S MP+dmb.st+wb.c && awk -f show.awk MP+dmb.st+wb.s > MP+dmb.st+wb.t && /bin/rm MP+dmb.st+wb.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+dsb.st.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+dsb.st.c
$GCC $GCCOPTS -S R+dmb.st+dsb.st.c && awk -f show.awk R+dmb.st+dsb.st.s > R+dmb.st+dsb.st.t && /bin/rm R+dmb.st+dsb.st.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.sts.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.sts.c
$GCC $GCCOPTS -S R+dsb.sts.c && awk -f show.awk R+dsb.sts.s > R+dsb.sts.t && /bin/rm R+dsb.sts.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.lds.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.lds.c
$GCC $GCCOPTS -S SB+dsb.lds.c && awk -f show.awk SB+dsb.lds.s > SB+dsb.lds.t && /bin/rm SB+dsb.lds.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.st+dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.st+dsb.sy.c
$GCC $GCCOPTS -S SB+dsb.st+dsb.sy.c && awk -f show.awk SB+dsb.st+dsb.sy.s > SB+dsb.st+dsb.sy.t && /bin/rm SB+dsb.st+dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.sts.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.sts.c
$GCC $GCCOPTS -S SB+dsb.sts.c && awk -f show.awk SB+dsb.sts.s > SB+dsb.sts.t && /bin/rm SB+dsb.sts.s
