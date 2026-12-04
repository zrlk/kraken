#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -fomit-frame-pointer -O2 -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o 2+2W+lfence+mfence.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+lfence+mfence.c
$GCC $GCCOPTS -S 2+2W+lfence+mfence.c && awk -f show.awk 2+2W+lfence+mfence.s > 2+2W+lfence+mfence.t && /bin/rm 2+2W+lfence+mfence.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+lfences.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+lfences.c
$GCC $GCCOPTS -S 2+2W+lfences.c && awk -f show.awk 2+2W+lfences.s > 2+2W+lfences.t && /bin/rm 2+2W+lfences.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+mfences.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+mfences.c
$GCC $GCCOPTS -S 2+2W+mfences.c && awk -f show.awk 2+2W+mfences.s > 2+2W+mfences.t && /bin/rm 2+2W+mfences.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+pos.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+pos.c
$GCC $GCCOPTS -S 2+2W+pos.c && awk -f show.awk 2+2W+pos.s > 2+2W+pos.t && /bin/rm 2+2W+pos.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+sfence+mfence.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+sfence+mfence.c
$GCC $GCCOPTS -S 2+2W+sfence+mfence.c && awk -f show.awk 2+2W+sfence+mfence.s > 2+2W+sfence+mfence.t && /bin/rm 2+2W+sfence+mfence.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+sfences.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+sfences.c
$GCC $GCCOPTS -S 2+2W+sfences.c && awk -f show.awk 2+2W+sfences.s > 2+2W+sfences.t && /bin/rm 2+2W+sfences.s
$GCC $GCCOPTS $LINKOPTS -o MP+lfence+mfence.exe affinity.o outs.o utils.o litmus_rand.o MP+lfence+mfence.c
$GCC $GCCOPTS -S MP+lfence+mfence.c && awk -f show.awk MP+lfence+mfence.s > MP+lfence+mfence.t && /bin/rm MP+lfence+mfence.s
$GCC $GCCOPTS $LINKOPTS -o MP+lfences.exe affinity.o outs.o utils.o litmus_rand.o MP+lfences.c
$GCC $GCCOPTS -S MP+lfences.c && awk -f show.awk MP+lfences.s > MP+lfences.t && /bin/rm MP+lfences.s
$GCC $GCCOPTS $LINKOPTS -o MP+mfence+lfence.exe affinity.o outs.o utils.o litmus_rand.o MP+mfence+lfence.c
$GCC $GCCOPTS -S MP+mfence+lfence.c && awk -f show.awk MP+mfence+lfence.s > MP+mfence+lfence.t && /bin/rm MP+mfence+lfence.s
$GCC $GCCOPTS $LINKOPTS -o MP+mfence+sfence.exe affinity.o outs.o utils.o litmus_rand.o MP+mfence+sfence.c
$GCC $GCCOPTS -S MP+mfence+sfence.c && awk -f show.awk MP+mfence+sfence.s > MP+mfence+sfence.t && /bin/rm MP+mfence+sfence.s
$GCC $GCCOPTS $LINKOPTS -o MP+mfences.exe affinity.o outs.o utils.o litmus_rand.o MP+mfences.c
$GCC $GCCOPTS -S MP+mfences.c && awk -f show.awk MP+mfences.s > MP+mfences.t && /bin/rm MP+mfences.s
$GCC $GCCOPTS $LINKOPTS -o MP+pos.exe affinity.o outs.o utils.o litmus_rand.o MP+pos.c
$GCC $GCCOPTS -S MP+pos.c && awk -f show.awk MP+pos.s > MP+pos.t && /bin/rm MP+pos.s
$GCC $GCCOPTS $LINKOPTS -o MP+sfence+mfence.exe affinity.o outs.o utils.o litmus_rand.o MP+sfence+mfence.c
$GCC $GCCOPTS -S MP+sfence+mfence.c && awk -f show.awk MP+sfence+mfence.s > MP+sfence+mfence.t && /bin/rm MP+sfence+mfence.s
$GCC $GCCOPTS $LINKOPTS -o MP+sfences.exe affinity.o outs.o utils.o litmus_rand.o MP+sfences.c
$GCC $GCCOPTS -S MP+sfences.c && awk -f show.awk MP+sfences.s > MP+sfences.t && /bin/rm MP+sfences.s
$GCC $GCCOPTS $LINKOPTS -o R+lfence+mfence.exe affinity.o outs.o utils.o litmus_rand.o R+lfence+mfence.c
$GCC $GCCOPTS -S R+lfence+mfence.c && awk -f show.awk R+lfence+mfence.s > R+lfence+mfence.t && /bin/rm R+lfence+mfence.s
$GCC $GCCOPTS $LINKOPTS -o R+lfences.exe affinity.o outs.o utils.o litmus_rand.o R+lfences.c
$GCC $GCCOPTS -S R+lfences.c && awk -f show.awk R+lfences.s > R+lfences.t && /bin/rm R+lfences.s
$GCC $GCCOPTS $LINKOPTS -o R+mfence+lfence.exe affinity.o outs.o utils.o litmus_rand.o R+mfence+lfence.c
$GCC $GCCOPTS -S R+mfence+lfence.c && awk -f show.awk R+mfence+lfence.s > R+mfence+lfence.t && /bin/rm R+mfence+lfence.s
$GCC $GCCOPTS $LINKOPTS -o R+mfence+sfence.exe affinity.o outs.o utils.o litmus_rand.o R+mfence+sfence.c
$GCC $GCCOPTS -S R+mfence+sfence.c && awk -f show.awk R+mfence+sfence.s > R+mfence+sfence.t && /bin/rm R+mfence+sfence.s
$GCC $GCCOPTS $LINKOPTS -o R+mfences.exe affinity.o outs.o utils.o litmus_rand.o R+mfences.c
$GCC $GCCOPTS -S R+mfences.c && awk -f show.awk R+mfences.s > R+mfences.t && /bin/rm R+mfences.s
$GCC $GCCOPTS $LINKOPTS -o R+pos.exe affinity.o outs.o utils.o litmus_rand.o R+pos.c
$GCC $GCCOPTS -S R+pos.c && awk -f show.awk R+pos.s > R+pos.t && /bin/rm R+pos.s
$GCC $GCCOPTS $LINKOPTS -o R+sfence+mfence.exe affinity.o outs.o utils.o litmus_rand.o R+sfence+mfence.c
$GCC $GCCOPTS -S R+sfence+mfence.c && awk -f show.awk R+sfence+mfence.s > R+sfence+mfence.t && /bin/rm R+sfence+mfence.s
$GCC $GCCOPTS $LINKOPTS -o R+sfences.exe affinity.o outs.o utils.o litmus_rand.o R+sfences.c
$GCC $GCCOPTS -S R+sfences.c && awk -f show.awk R+sfences.s > R+sfences.t && /bin/rm R+sfences.s
$GCC $GCCOPTS $LINKOPTS -o S+lfence+mfence.exe affinity.o outs.o utils.o litmus_rand.o S+lfence+mfence.c
$GCC $GCCOPTS -S S+lfence+mfence.c && awk -f show.awk S+lfence+mfence.s > S+lfence+mfence.t && /bin/rm S+lfence+mfence.s
$GCC $GCCOPTS $LINKOPTS -o S+lfences.exe affinity.o outs.o utils.o litmus_rand.o S+lfences.c
$GCC $GCCOPTS -S S+lfences.c && awk -f show.awk S+lfences.s > S+lfences.t && /bin/rm S+lfences.s
$GCC $GCCOPTS $LINKOPTS -o S+mfence+lfence.exe affinity.o outs.o utils.o litmus_rand.o S+mfence+lfence.c
$GCC $GCCOPTS -S S+mfence+lfence.c && awk -f show.awk S+mfence+lfence.s > S+mfence+lfence.t && /bin/rm S+mfence+lfence.s
$GCC $GCCOPTS $LINKOPTS -o S+mfence+sfence.exe affinity.o outs.o utils.o litmus_rand.o S+mfence+sfence.c
$GCC $GCCOPTS -S S+mfence+sfence.c && awk -f show.awk S+mfence+sfence.s > S+mfence+sfence.t && /bin/rm S+mfence+sfence.s
$GCC $GCCOPTS $LINKOPTS -o S+mfences.exe affinity.o outs.o utils.o litmus_rand.o S+mfences.c
$GCC $GCCOPTS -S S+mfences.c && awk -f show.awk S+mfences.s > S+mfences.t && /bin/rm S+mfences.s
$GCC $GCCOPTS $LINKOPTS -o S+pos.exe affinity.o outs.o utils.o litmus_rand.o S+pos.c
$GCC $GCCOPTS -S S+pos.c && awk -f show.awk S+pos.s > S+pos.t && /bin/rm S+pos.s
$GCC $GCCOPTS $LINKOPTS -o S+sfence+mfence.exe affinity.o outs.o utils.o litmus_rand.o S+sfence+mfence.c
$GCC $GCCOPTS -S S+sfence+mfence.c && awk -f show.awk S+sfence+mfence.s > S+sfence+mfence.t && /bin/rm S+sfence+mfence.s
$GCC $GCCOPTS $LINKOPTS -o S+sfences.exe affinity.o outs.o utils.o litmus_rand.o S+sfences.c
$GCC $GCCOPTS -S S+sfences.c && awk -f show.awk S+sfences.s > S+sfences.t && /bin/rm S+sfences.s
$GCC $GCCOPTS $LINKOPTS -o SB+lfence+mfence.exe affinity.o outs.o utils.o litmus_rand.o SB+lfence+mfence.c
$GCC $GCCOPTS -S SB+lfence+mfence.c && awk -f show.awk SB+lfence+mfence.s > SB+lfence+mfence.t && /bin/rm SB+lfence+mfence.s
$GCC $GCCOPTS $LINKOPTS -o SB+lfences.exe affinity.o outs.o utils.o litmus_rand.o SB+lfences.c
$GCC $GCCOPTS -S SB+lfences.c && awk -f show.awk SB+lfences.s > SB+lfences.t && /bin/rm SB+lfences.s
$GCC $GCCOPTS $LINKOPTS -o SB+mfences.exe affinity.o outs.o utils.o litmus_rand.o SB+mfences.c
$GCC $GCCOPTS -S SB+mfences.c && awk -f show.awk SB+mfences.s > SB+mfences.t && /bin/rm SB+mfences.s
$GCC $GCCOPTS $LINKOPTS -o SB+pos.exe affinity.o outs.o utils.o litmus_rand.o SB+pos.c
$GCC $GCCOPTS -S SB+pos.c && awk -f show.awk SB+pos.s > SB+pos.t && /bin/rm SB+pos.s
$GCC $GCCOPTS $LINKOPTS -o SB+sfence+mfence.exe affinity.o outs.o utils.o litmus_rand.o SB+sfence+mfence.c
$GCC $GCCOPTS -S SB+sfence+mfence.c && awk -f show.awk SB+sfence+mfence.s > SB+sfence+mfence.t && /bin/rm SB+sfence+mfence.s
$GCC $GCCOPTS $LINKOPTS -o SB+sfences.exe affinity.o outs.o utils.o litmus_rand.o SB+sfences.c
$GCC $GCCOPTS -S SB+sfences.c && awk -f show.awk SB+sfences.s > SB+sfences.t && /bin/rm SB+sfences.s
