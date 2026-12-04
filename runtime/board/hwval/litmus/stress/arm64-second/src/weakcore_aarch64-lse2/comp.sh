#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o I-ldp-stp-swapped.exe affinity.o outs.o utils.o litmus_rand.o I-ldp-stp-swapped.c
$GCC $GCCOPTS -S I-ldp-stp-swapped.c && awk -f show.awk I-ldp-stp-swapped.s > I-ldp-stp-swapped.t && /bin/rm I-ldp-stp-swapped.s
$GCC $GCCOPTS $LINKOPTS -o I-ldp-stp.exe affinity.o outs.o utils.o litmus_rand.o I-ldp-stp.c
$GCC $GCCOPTS -S I-ldp-stp.c && awk -f show.awk I-ldp-stp.s > I-ldp-stp.t && /bin/rm I-ldp-stp.s
$GCC $GCCOPTS $LINKOPTS -o J-plain-str-tear.exe affinity.o outs.o utils.o litmus_rand.o J-plain-str-tear.c
$GCC $GCCOPTS -S J-plain-str-tear.c && awk -f show.awk J-plain-str-tear.s > J-plain-str-tear.t && /bin/rm J-plain-str-tear.s
$GCC $GCCOPTS $LINKOPTS -o K-ldp-stp-sep.exe affinity.o outs.o utils.o litmus_rand.o K-ldp-stp-sep.c
$GCC $GCCOPTS -S K-ldp-stp-sep.c && awk -f show.awk K-ldp-stp-sep.s > K-ldp-stp-sep.t && /bin/rm K-ldp-stp-sep.s
