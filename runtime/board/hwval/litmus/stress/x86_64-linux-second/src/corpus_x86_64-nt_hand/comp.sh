#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -fomit-frame-pointer -O2 -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o 2+2W+nt-sfences.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+nt-sfences.c
$GCC $GCCOPTS -S 2+2W+nt-sfences.c && awk -f show.awk 2+2W+nt-sfences.s > 2+2W+nt-sfences.t && /bin/rm 2+2W+nt-sfences.s
$GCC $GCCOPTS $LINKOPTS -o CoRR+nt.exe affinity.o outs.o utils.o litmus_rand.o CoRR+nt.c
$GCC $GCCOPTS -S CoRR+nt.c && awk -f show.awk CoRR+nt.s > CoRR+nt.t && /bin/rm CoRR+nt.s
$GCC $GCCOPTS $LINKOPTS -o CoWR+nt.exe affinity.o outs.o utils.o litmus_rand.o CoWR+nt.c
$GCC $GCCOPTS -S CoWR+nt.c && awk -f show.awk CoWR+nt.s > CoWR+nt.t && /bin/rm CoWR+nt.s
$GCC $GCCOPTS $LINKOPTS -o CoWW+nt.exe affinity.o outs.o utils.o litmus_rand.o CoWW+nt.c
$GCC $GCCOPTS -S CoWW+nt.c && awk -f show.awk CoWW+nt.s > CoWW+nt.t && /bin/rm CoWW+nt.s
$GCC $GCCOPTS $LINKOPTS -o MP+nt-lfence+po.exe affinity.o outs.o utils.o litmus_rand.o MP+nt-lfence+po.c
$GCC $GCCOPTS -S MP+nt-lfence+po.c && awk -f show.awk MP+nt-lfence+po.s > MP+nt-lfence+po.t && /bin/rm MP+nt-lfence+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+nt-mfence+po.exe affinity.o outs.o utils.o litmus_rand.o MP+nt-mfence+po.c
$GCC $GCCOPTS -S MP+nt-mfence+po.c && awk -f show.awk MP+nt-mfence+po.s > MP+nt-mfence+po.t && /bin/rm MP+nt-mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+nt-sfence+po.exe affinity.o outs.o utils.o litmus_rand.o MP+nt-sfence+po.c
$GCC $GCCOPTS -S MP+nt-sfence+po.c && awk -f show.awk MP+nt-sfence+po.s > MP+nt-sfence+po.t && /bin/rm MP+nt-sfence+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+nt-sfence-nt+po.exe affinity.o outs.o utils.o litmus_rand.o MP+nt-sfence-nt+po.c
$GCC $GCCOPTS -S MP+nt-sfence-nt+po.c && awk -f show.awk MP+nt-sfence-nt+po.s > MP+nt-sfence-nt+po.t && /bin/rm MP+nt-sfence-nt+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+nt-xchg+po.exe affinity.o outs.o utils.o litmus_rand.o MP+nt-xchg+po.c
$GCC $GCCOPTS -S MP+nt-xchg+po.c && awk -f show.awk MP+nt-xchg+po.s > MP+nt-xchg+po.t && /bin/rm MP+nt-xchg+po.s
$GCC $GCCOPTS $LINKOPTS -o SB+nt-mfences.exe affinity.o outs.o utils.o litmus_rand.o SB+nt-mfences.c
$GCC $GCCOPTS -S SB+nt-mfences.c && awk -f show.awk SB+nt-mfences.s > SB+nt-mfences.t && /bin/rm SB+nt-mfences.s
$GCC $GCCOPTS $LINKOPTS -o SB+nt-sfences.exe affinity.o outs.o utils.o litmus_rand.o SB+nt-sfences.c
$GCC $GCCOPTS -S SB+nt-sfences.c && awk -f show.awk SB+nt-sfences.s > SB+nt-sfences.t && /bin/rm SB+nt-sfences.s
$GCC $GCCOPTS $LINKOPTS -o movntiq.exe affinity.o outs.o utils.o litmus_rand.o movntiq.c
$GCC $GCCOPTS -S movntiq.c && awk -f show.awk movntiq.s > movntiq.t && /bin/rm movntiq.s
