#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.ish+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.ish+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dmb.ish+dmb.sy.c && awk -f show.awk 2+2W+dmb.ish+dmb.sy.s > 2+2W+dmb.ish+dmb.sy.t && /bin/rm 2+2W+dmb.ish+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.ishld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.ishld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dmb.ishld+dmb.sy.c && awk -f show.awk 2+2W+dmb.ishld+dmb.sy.s > 2+2W+dmb.ishld+dmb.sy.t && /bin/rm 2+2W+dmb.ishld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.ishlds.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.ishlds.c
$GCC $GCCOPTS -S 2+2W+dmb.ishlds.c && awk -f show.awk 2+2W+dmb.ishlds.s > 2+2W+dmb.ishlds.t && /bin/rm 2+2W+dmb.ishlds.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.ishs.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.ishs.c
$GCC $GCCOPTS -S 2+2W+dmb.ishs.c && awk -f show.awk 2+2W+dmb.ishs.s > 2+2W+dmb.ishs.t && /bin/rm 2+2W+dmb.ishs.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.ishst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.ishst+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dmb.ishst+dmb.sy.c && awk -f show.awk 2+2W+dmb.ishst+dmb.sy.s > 2+2W+dmb.ishst+dmb.sy.t && /bin/rm 2+2W+dmb.ishst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.ishsts.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.ishsts.c
$GCC $GCCOPTS -S 2+2W+dmb.ishsts.c && awk -f show.awk 2+2W+dmb.ishsts.s > 2+2W+dmb.ishsts.t && /bin/rm 2+2W+dmb.ishsts.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dmb.ld+dmb.sy.c && awk -f show.awk 2+2W+dmb.ld+dmb.sy.s > 2+2W+dmb.ld+dmb.sy.t && /bin/rm 2+2W+dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.lds.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.lds.c
$GCC $GCCOPTS -S 2+2W+dmb.lds.c && awk -f show.awk 2+2W+dmb.lds.s > 2+2W+dmb.lds.t && /bin/rm 2+2W+dmb.lds.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.nsh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.nsh+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dmb.nsh+dmb.sy.c && awk -f show.awk 2+2W+dmb.nsh+dmb.sy.s > 2+2W+dmb.nsh+dmb.sy.t && /bin/rm 2+2W+dmb.nsh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.nshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.nshld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dmb.nshld+dmb.sy.c && awk -f show.awk 2+2W+dmb.nshld+dmb.sy.s > 2+2W+dmb.nshld+dmb.sy.t && /bin/rm 2+2W+dmb.nshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.nshlds.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.nshlds.c
$GCC $GCCOPTS -S 2+2W+dmb.nshlds.c && awk -f show.awk 2+2W+dmb.nshlds.s > 2+2W+dmb.nshlds.t && /bin/rm 2+2W+dmb.nshlds.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.nshs.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.nshs.c
$GCC $GCCOPTS -S 2+2W+dmb.nshs.c && awk -f show.awk 2+2W+dmb.nshs.s > 2+2W+dmb.nshs.t && /bin/rm 2+2W+dmb.nshs.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.nshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.nshst+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dmb.nshst+dmb.sy.c && awk -f show.awk 2+2W+dmb.nshst+dmb.sy.s > 2+2W+dmb.nshst+dmb.sy.t && /bin/rm 2+2W+dmb.nshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.nshsts.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.nshsts.c
$GCC $GCCOPTS -S 2+2W+dmb.nshsts.c && awk -f show.awk 2+2W+dmb.nshsts.s > 2+2W+dmb.nshsts.t && /bin/rm 2+2W+dmb.nshsts.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.osh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.osh+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dmb.osh+dmb.sy.c && awk -f show.awk 2+2W+dmb.osh+dmb.sy.s > 2+2W+dmb.osh+dmb.sy.t && /bin/rm 2+2W+dmb.osh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.oshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.oshld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dmb.oshld+dmb.sy.c && awk -f show.awk 2+2W+dmb.oshld+dmb.sy.s > 2+2W+dmb.oshld+dmb.sy.t && /bin/rm 2+2W+dmb.oshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.oshlds.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.oshlds.c
$GCC $GCCOPTS -S 2+2W+dmb.oshlds.c && awk -f show.awk 2+2W+dmb.oshlds.s > 2+2W+dmb.oshlds.t && /bin/rm 2+2W+dmb.oshlds.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.oshs.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.oshs.c
$GCC $GCCOPTS -S 2+2W+dmb.oshs.c && awk -f show.awk 2+2W+dmb.oshs.s > 2+2W+dmb.oshs.t && /bin/rm 2+2W+dmb.oshs.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.oshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.oshst+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dmb.oshst+dmb.sy.c && awk -f show.awk 2+2W+dmb.oshst+dmb.sy.s > 2+2W+dmb.oshst+dmb.sy.t && /bin/rm 2+2W+dmb.oshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.oshsts.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.oshsts.c
$GCC $GCCOPTS -S 2+2W+dmb.oshsts.c && awk -f show.awk 2+2W+dmb.oshsts.s > 2+2W+dmb.oshsts.t && /bin/rm 2+2W+dmb.oshsts.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.st+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dmb.st+dmb.sy.c && awk -f show.awk 2+2W+dmb.st+dmb.sy.s > 2+2W+dmb.st+dmb.sy.t && /bin/rm 2+2W+dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sts.c
$GCC $GCCOPTS -S 2+2W+dmb.sts.c && awk -f show.awk 2+2W+dmb.sts.s > 2+2W+dmb.sts.t && /bin/rm 2+2W+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sys.c
$GCC $GCCOPTS -S 2+2W+dmb.sys.c && awk -f show.awk 2+2W+dmb.sys.s > 2+2W+dmb.sys.t && /bin/rm 2+2W+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.ish+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.ish+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dsb.ish+dmb.sy.c && awk -f show.awk 2+2W+dsb.ish+dmb.sy.s > 2+2W+dsb.ish+dmb.sy.t && /bin/rm 2+2W+dsb.ish+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.ishld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.ishld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dsb.ishld+dmb.sy.c && awk -f show.awk 2+2W+dsb.ishld+dmb.sy.s > 2+2W+dsb.ishld+dmb.sy.t && /bin/rm 2+2W+dsb.ishld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.ishlds.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.ishlds.c
$GCC $GCCOPTS -S 2+2W+dsb.ishlds.c && awk -f show.awk 2+2W+dsb.ishlds.s > 2+2W+dsb.ishlds.t && /bin/rm 2+2W+dsb.ishlds.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.ishs.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.ishs.c
$GCC $GCCOPTS -S 2+2W+dsb.ishs.c && awk -f show.awk 2+2W+dsb.ishs.s > 2+2W+dsb.ishs.t && /bin/rm 2+2W+dsb.ishs.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.ishst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.ishst+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dsb.ishst+dmb.sy.c && awk -f show.awk 2+2W+dsb.ishst+dmb.sy.s > 2+2W+dsb.ishst+dmb.sy.t && /bin/rm 2+2W+dsb.ishst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.ishsts.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.ishsts.c
$GCC $GCCOPTS -S 2+2W+dsb.ishsts.c && awk -f show.awk 2+2W+dsb.ishsts.s > 2+2W+dsb.ishsts.t && /bin/rm 2+2W+dsb.ishsts.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dsb.ld+dmb.sy.c && awk -f show.awk 2+2W+dsb.ld+dmb.sy.s > 2+2W+dsb.ld+dmb.sy.t && /bin/rm 2+2W+dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.lds.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.lds.c
$GCC $GCCOPTS -S 2+2W+dsb.lds.c && awk -f show.awk 2+2W+dsb.lds.s > 2+2W+dsb.lds.t && /bin/rm 2+2W+dsb.lds.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.nsh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.nsh+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dsb.nsh+dmb.sy.c && awk -f show.awk 2+2W+dsb.nsh+dmb.sy.s > 2+2W+dsb.nsh+dmb.sy.t && /bin/rm 2+2W+dsb.nsh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.nshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.nshld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dsb.nshld+dmb.sy.c && awk -f show.awk 2+2W+dsb.nshld+dmb.sy.s > 2+2W+dsb.nshld+dmb.sy.t && /bin/rm 2+2W+dsb.nshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.nshlds.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.nshlds.c
$GCC $GCCOPTS -S 2+2W+dsb.nshlds.c && awk -f show.awk 2+2W+dsb.nshlds.s > 2+2W+dsb.nshlds.t && /bin/rm 2+2W+dsb.nshlds.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.nshs.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.nshs.c
$GCC $GCCOPTS -S 2+2W+dsb.nshs.c && awk -f show.awk 2+2W+dsb.nshs.s > 2+2W+dsb.nshs.t && /bin/rm 2+2W+dsb.nshs.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.nshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.nshst+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dsb.nshst+dmb.sy.c && awk -f show.awk 2+2W+dsb.nshst+dmb.sy.s > 2+2W+dsb.nshst+dmb.sy.t && /bin/rm 2+2W+dsb.nshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.nshsts.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.nshsts.c
$GCC $GCCOPTS -S 2+2W+dsb.nshsts.c && awk -f show.awk 2+2W+dsb.nshsts.s > 2+2W+dsb.nshsts.t && /bin/rm 2+2W+dsb.nshsts.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.osh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.osh+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dsb.osh+dmb.sy.c && awk -f show.awk 2+2W+dsb.osh+dmb.sy.s > 2+2W+dsb.osh+dmb.sy.t && /bin/rm 2+2W+dsb.osh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.oshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.oshld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dsb.oshld+dmb.sy.c && awk -f show.awk 2+2W+dsb.oshld+dmb.sy.s > 2+2W+dsb.oshld+dmb.sy.t && /bin/rm 2+2W+dsb.oshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.oshlds.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.oshlds.c
$GCC $GCCOPTS -S 2+2W+dsb.oshlds.c && awk -f show.awk 2+2W+dsb.oshlds.s > 2+2W+dsb.oshlds.t && /bin/rm 2+2W+dsb.oshlds.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.oshs.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.oshs.c
$GCC $GCCOPTS -S 2+2W+dsb.oshs.c && awk -f show.awk 2+2W+dsb.oshs.s > 2+2W+dsb.oshs.t && /bin/rm 2+2W+dsb.oshs.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.oshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.oshst+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dsb.oshst+dmb.sy.c && awk -f show.awk 2+2W+dsb.oshst+dmb.sy.s > 2+2W+dsb.oshst+dmb.sy.t && /bin/rm 2+2W+dsb.oshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.oshsts.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.oshsts.c
$GCC $GCCOPTS -S 2+2W+dsb.oshsts.c && awk -f show.awk 2+2W+dsb.oshsts.s > 2+2W+dsb.oshsts.t && /bin/rm 2+2W+dsb.oshsts.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.st+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dsb.st+dmb.sy.c && awk -f show.awk 2+2W+dsb.st+dmb.sy.s > 2+2W+dsb.st+dmb.sy.t && /bin/rm 2+2W+dsb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.sts.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.sts.c
$GCC $GCCOPTS -S 2+2W+dsb.sts.c && awk -f show.awk 2+2W+dsb.sts.s > 2+2W+dsb.sts.t && /bin/rm 2+2W+dsb.sts.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dsb.sy+dmb.sy.c && awk -f show.awk 2+2W+dsb.sy+dmb.sy.s > 2+2W+dsb.sy+dmb.sy.t && /bin/rm 2+2W+dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.sys.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.sys.c
$GCC $GCCOPTS -S 2+2W+dsb.sys.c && awk -f show.awk 2+2W+dsb.sys.s > 2+2W+dsb.sys.t && /bin/rm 2+2W+dsb.sys.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+isb+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+isb+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+isb+dmb.sy.c && awk -f show.awk 2+2W+isb+dmb.sy.s > 2+2W+isb+dmb.sy.t && /bin/rm 2+2W+isb+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+isbs.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+isbs.c
$GCC $GCCOPTS -S 2+2W+isbs.c && awk -f show.awk 2+2W+isbs.s > 2+2W+isbs.t && /bin/rm 2+2W+isbs.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+pos.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+pos.c
$GCC $GCCOPTS -S 2+2W+pos.c && awk -f show.awk 2+2W+pos.s > 2+2W+pos.t && /bin/rm 2+2W+pos.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.ish+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.ish+dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.ish+dmb.sy.c && awk -f show.awk MP+dmb.ish+dmb.sy.s > MP+dmb.ish+dmb.sy.t && /bin/rm MP+dmb.ish+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.ishld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.ishld+dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.ishld+dmb.sy.c && awk -f show.awk MP+dmb.ishld+dmb.sy.s > MP+dmb.ishld+dmb.sy.t && /bin/rm MP+dmb.ishld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.ishlds.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.ishlds.c
$GCC $GCCOPTS -S MP+dmb.ishlds.c && awk -f show.awk MP+dmb.ishlds.s > MP+dmb.ishlds.t && /bin/rm MP+dmb.ishlds.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.ishs.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.ishs.c
$GCC $GCCOPTS -S MP+dmb.ishs.c && awk -f show.awk MP+dmb.ishs.s > MP+dmb.ishs.t && /bin/rm MP+dmb.ishs.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.ishst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.ishst+dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.ishst+dmb.sy.c && awk -f show.awk MP+dmb.ishst+dmb.sy.s > MP+dmb.ishst+dmb.sy.t && /bin/rm MP+dmb.ishst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.ishsts.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.ishsts.c
$GCC $GCCOPTS -S MP+dmb.ishsts.c && awk -f show.awk MP+dmb.ishsts.s > MP+dmb.ishsts.t && /bin/rm MP+dmb.ishsts.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.ld+dmb.sy.c && awk -f show.awk MP+dmb.ld+dmb.sy.s > MP+dmb.ld+dmb.sy.t && /bin/rm MP+dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.lds.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.lds.c
$GCC $GCCOPTS -S MP+dmb.lds.c && awk -f show.awk MP+dmb.lds.s > MP+dmb.lds.t && /bin/rm MP+dmb.lds.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.nsh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.nsh+dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.nsh+dmb.sy.c && awk -f show.awk MP+dmb.nsh+dmb.sy.s > MP+dmb.nsh+dmb.sy.t && /bin/rm MP+dmb.nsh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.nshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.nshld+dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.nshld+dmb.sy.c && awk -f show.awk MP+dmb.nshld+dmb.sy.s > MP+dmb.nshld+dmb.sy.t && /bin/rm MP+dmb.nshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.nshlds.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.nshlds.c
$GCC $GCCOPTS -S MP+dmb.nshlds.c && awk -f show.awk MP+dmb.nshlds.s > MP+dmb.nshlds.t && /bin/rm MP+dmb.nshlds.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.nshs.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.nshs.c
$GCC $GCCOPTS -S MP+dmb.nshs.c && awk -f show.awk MP+dmb.nshs.s > MP+dmb.nshs.t && /bin/rm MP+dmb.nshs.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.nshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.nshst+dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.nshst+dmb.sy.c && awk -f show.awk MP+dmb.nshst+dmb.sy.s > MP+dmb.nshst+dmb.sy.t && /bin/rm MP+dmb.nshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.nshsts.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.nshsts.c
$GCC $GCCOPTS -S MP+dmb.nshsts.c && awk -f show.awk MP+dmb.nshsts.s > MP+dmb.nshsts.t && /bin/rm MP+dmb.nshsts.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.osh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.osh+dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.osh+dmb.sy.c && awk -f show.awk MP+dmb.osh+dmb.sy.s > MP+dmb.osh+dmb.sy.t && /bin/rm MP+dmb.osh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.oshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.oshld+dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.oshld+dmb.sy.c && awk -f show.awk MP+dmb.oshld+dmb.sy.s > MP+dmb.oshld+dmb.sy.t && /bin/rm MP+dmb.oshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.oshlds.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.oshlds.c
$GCC $GCCOPTS -S MP+dmb.oshlds.c && awk -f show.awk MP+dmb.oshlds.s > MP+dmb.oshlds.t && /bin/rm MP+dmb.oshlds.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.oshs.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.oshs.c
$GCC $GCCOPTS -S MP+dmb.oshs.c && awk -f show.awk MP+dmb.oshs.s > MP+dmb.oshs.t && /bin/rm MP+dmb.oshs.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.oshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.oshst+dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.oshst+dmb.sy.c && awk -f show.awk MP+dmb.oshst+dmb.sy.s > MP+dmb.oshst+dmb.sy.t && /bin/rm MP+dmb.oshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.oshsts.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.oshsts.c
$GCC $GCCOPTS -S MP+dmb.oshsts.c && awk -f show.awk MP+dmb.oshsts.s > MP+dmb.oshsts.t && /bin/rm MP+dmb.oshsts.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.st+dmb.sy.c && awk -f show.awk MP+dmb.st+dmb.sy.s > MP+dmb.st+dmb.sy.t && /bin/rm MP+dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sts.c
$GCC $GCCOPTS -S MP+dmb.sts.c && awk -f show.awk MP+dmb.sts.s > MP+dmb.sts.t && /bin/rm MP+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dmb.ish.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dmb.ish.c
$GCC $GCCOPTS -S MP+dmb.sy+dmb.ish.c && awk -f show.awk MP+dmb.sy+dmb.ish.s > MP+dmb.sy+dmb.ish.t && /bin/rm MP+dmb.sy+dmb.ish.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dmb.ishld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dmb.ishld.c
$GCC $GCCOPTS -S MP+dmb.sy+dmb.ishld.c && awk -f show.awk MP+dmb.sy+dmb.ishld.s > MP+dmb.sy+dmb.ishld.t && /bin/rm MP+dmb.sy+dmb.ishld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dmb.ishst.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dmb.ishst.c
$GCC $GCCOPTS -S MP+dmb.sy+dmb.ishst.c && awk -f show.awk MP+dmb.sy+dmb.ishst.s > MP+dmb.sy+dmb.ishst.t && /bin/rm MP+dmb.sy+dmb.ishst.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+dmb.ld.c && awk -f show.awk MP+dmb.sy+dmb.ld.s > MP+dmb.sy+dmb.ld.t && /bin/rm MP+dmb.sy+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dmb.nsh.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dmb.nsh.c
$GCC $GCCOPTS -S MP+dmb.sy+dmb.nsh.c && awk -f show.awk MP+dmb.sy+dmb.nsh.s > MP+dmb.sy+dmb.nsh.t && /bin/rm MP+dmb.sy+dmb.nsh.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dmb.nshld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dmb.nshld.c
$GCC $GCCOPTS -S MP+dmb.sy+dmb.nshld.c && awk -f show.awk MP+dmb.sy+dmb.nshld.s > MP+dmb.sy+dmb.nshld.t && /bin/rm MP+dmb.sy+dmb.nshld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dmb.nshst.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dmb.nshst.c
$GCC $GCCOPTS -S MP+dmb.sy+dmb.nshst.c && awk -f show.awk MP+dmb.sy+dmb.nshst.s > MP+dmb.sy+dmb.nshst.t && /bin/rm MP+dmb.sy+dmb.nshst.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dmb.osh.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dmb.osh.c
$GCC $GCCOPTS -S MP+dmb.sy+dmb.osh.c && awk -f show.awk MP+dmb.sy+dmb.osh.s > MP+dmb.sy+dmb.osh.t && /bin/rm MP+dmb.sy+dmb.osh.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dmb.oshld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dmb.oshld.c
$GCC $GCCOPTS -S MP+dmb.sy+dmb.oshld.c && awk -f show.awk MP+dmb.sy+dmb.oshld.s > MP+dmb.sy+dmb.oshld.t && /bin/rm MP+dmb.sy+dmb.oshld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dmb.oshst.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dmb.oshst.c
$GCC $GCCOPTS -S MP+dmb.sy+dmb.oshst.c && awk -f show.awk MP+dmb.sy+dmb.oshst.s > MP+dmb.sy+dmb.oshst.t && /bin/rm MP+dmb.sy+dmb.oshst.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dmb.st.c
$GCC $GCCOPTS -S MP+dmb.sy+dmb.st.c && awk -f show.awk MP+dmb.sy+dmb.st.s > MP+dmb.sy+dmb.st.t && /bin/rm MP+dmb.sy+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dsb.ish.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dsb.ish.c
$GCC $GCCOPTS -S MP+dmb.sy+dsb.ish.c && awk -f show.awk MP+dmb.sy+dsb.ish.s > MP+dmb.sy+dsb.ish.t && /bin/rm MP+dmb.sy+dsb.ish.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dsb.ishld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dsb.ishld.c
$GCC $GCCOPTS -S MP+dmb.sy+dsb.ishld.c && awk -f show.awk MP+dmb.sy+dsb.ishld.s > MP+dmb.sy+dsb.ishld.t && /bin/rm MP+dmb.sy+dsb.ishld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dsb.ishst.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dsb.ishst.c
$GCC $GCCOPTS -S MP+dmb.sy+dsb.ishst.c && awk -f show.awk MP+dmb.sy+dsb.ishst.s > MP+dmb.sy+dsb.ishst.t && /bin/rm MP+dmb.sy+dsb.ishst.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+dsb.ld.c && awk -f show.awk MP+dmb.sy+dsb.ld.s > MP+dmb.sy+dsb.ld.t && /bin/rm MP+dmb.sy+dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dsb.nsh.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dsb.nsh.c
$GCC $GCCOPTS -S MP+dmb.sy+dsb.nsh.c && awk -f show.awk MP+dmb.sy+dsb.nsh.s > MP+dmb.sy+dsb.nsh.t && /bin/rm MP+dmb.sy+dsb.nsh.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dsb.nshld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dsb.nshld.c
$GCC $GCCOPTS -S MP+dmb.sy+dsb.nshld.c && awk -f show.awk MP+dmb.sy+dsb.nshld.s > MP+dmb.sy+dsb.nshld.t && /bin/rm MP+dmb.sy+dsb.nshld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dsb.nshst.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dsb.nshst.c
$GCC $GCCOPTS -S MP+dmb.sy+dsb.nshst.c && awk -f show.awk MP+dmb.sy+dsb.nshst.s > MP+dmb.sy+dsb.nshst.t && /bin/rm MP+dmb.sy+dsb.nshst.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dsb.osh.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dsb.osh.c
$GCC $GCCOPTS -S MP+dmb.sy+dsb.osh.c && awk -f show.awk MP+dmb.sy+dsb.osh.s > MP+dmb.sy+dsb.osh.t && /bin/rm MP+dmb.sy+dsb.osh.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dsb.oshld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dsb.oshld.c
$GCC $GCCOPTS -S MP+dmb.sy+dsb.oshld.c && awk -f show.awk MP+dmb.sy+dsb.oshld.s > MP+dmb.sy+dsb.oshld.t && /bin/rm MP+dmb.sy+dsb.oshld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dsb.oshst.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dsb.oshst.c
$GCC $GCCOPTS -S MP+dmb.sy+dsb.oshst.c && awk -f show.awk MP+dmb.sy+dsb.oshst.s > MP+dmb.sy+dsb.oshst.t && /bin/rm MP+dmb.sy+dsb.oshst.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dsb.st.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dsb.st.c
$GCC $GCCOPTS -S MP+dmb.sy+dsb.st.c && awk -f show.awk MP+dmb.sy+dsb.st.s > MP+dmb.sy+dsb.st.t && /bin/rm MP+dmb.sy+dsb.st.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+dsb.sy.c && awk -f show.awk MP+dmb.sy+dsb.sy.s > MP+dmb.sy+dsb.sy.t && /bin/rm MP+dmb.sy+dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+isb.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+isb.c
$GCC $GCCOPTS -S MP+dmb.sy+isb.c && awk -f show.awk MP+dmb.sy+isb.s > MP+dmb.sy+isb.t && /bin/rm MP+dmb.sy+isb.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sys.c
$GCC $GCCOPTS -S MP+dmb.sys.c && awk -f show.awk MP+dmb.sys.s > MP+dmb.sys.t && /bin/rm MP+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.ish+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.ish+dmb.sy.c
$GCC $GCCOPTS -S MP+dsb.ish+dmb.sy.c && awk -f show.awk MP+dsb.ish+dmb.sy.s > MP+dsb.ish+dmb.sy.t && /bin/rm MP+dsb.ish+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.ishld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.ishld+dmb.sy.c
$GCC $GCCOPTS -S MP+dsb.ishld+dmb.sy.c && awk -f show.awk MP+dsb.ishld+dmb.sy.s > MP+dsb.ishld+dmb.sy.t && /bin/rm MP+dsb.ishld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.ishlds.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.ishlds.c
$GCC $GCCOPTS -S MP+dsb.ishlds.c && awk -f show.awk MP+dsb.ishlds.s > MP+dsb.ishlds.t && /bin/rm MP+dsb.ishlds.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.ishs.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.ishs.c
$GCC $GCCOPTS -S MP+dsb.ishs.c && awk -f show.awk MP+dsb.ishs.s > MP+dsb.ishs.t && /bin/rm MP+dsb.ishs.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.ishst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.ishst+dmb.sy.c
$GCC $GCCOPTS -S MP+dsb.ishst+dmb.sy.c && awk -f show.awk MP+dsb.ishst+dmb.sy.s > MP+dsb.ishst+dmb.sy.t && /bin/rm MP+dsb.ishst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.ishsts.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.ishsts.c
$GCC $GCCOPTS -S MP+dsb.ishsts.c && awk -f show.awk MP+dsb.ishsts.s > MP+dsb.ishsts.t && /bin/rm MP+dsb.ishsts.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S MP+dsb.ld+dmb.sy.c && awk -f show.awk MP+dsb.ld+dmb.sy.s > MP+dsb.ld+dmb.sy.t && /bin/rm MP+dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.lds.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.lds.c
$GCC $GCCOPTS -S MP+dsb.lds.c && awk -f show.awk MP+dsb.lds.s > MP+dsb.lds.t && /bin/rm MP+dsb.lds.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.nsh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.nsh+dmb.sy.c
$GCC $GCCOPTS -S MP+dsb.nsh+dmb.sy.c && awk -f show.awk MP+dsb.nsh+dmb.sy.s > MP+dsb.nsh+dmb.sy.t && /bin/rm MP+dsb.nsh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.nshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.nshld+dmb.sy.c
$GCC $GCCOPTS -S MP+dsb.nshld+dmb.sy.c && awk -f show.awk MP+dsb.nshld+dmb.sy.s > MP+dsb.nshld+dmb.sy.t && /bin/rm MP+dsb.nshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.nshlds.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.nshlds.c
$GCC $GCCOPTS -S MP+dsb.nshlds.c && awk -f show.awk MP+dsb.nshlds.s > MP+dsb.nshlds.t && /bin/rm MP+dsb.nshlds.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.nshs.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.nshs.c
$GCC $GCCOPTS -S MP+dsb.nshs.c && awk -f show.awk MP+dsb.nshs.s > MP+dsb.nshs.t && /bin/rm MP+dsb.nshs.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.nshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.nshst+dmb.sy.c
$GCC $GCCOPTS -S MP+dsb.nshst+dmb.sy.c && awk -f show.awk MP+dsb.nshst+dmb.sy.s > MP+dsb.nshst+dmb.sy.t && /bin/rm MP+dsb.nshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.nshsts.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.nshsts.c
$GCC $GCCOPTS -S MP+dsb.nshsts.c && awk -f show.awk MP+dsb.nshsts.s > MP+dsb.nshsts.t && /bin/rm MP+dsb.nshsts.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.osh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.osh+dmb.sy.c
$GCC $GCCOPTS -S MP+dsb.osh+dmb.sy.c && awk -f show.awk MP+dsb.osh+dmb.sy.s > MP+dsb.osh+dmb.sy.t && /bin/rm MP+dsb.osh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.oshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.oshld+dmb.sy.c
$GCC $GCCOPTS -S MP+dsb.oshld+dmb.sy.c && awk -f show.awk MP+dsb.oshld+dmb.sy.s > MP+dsb.oshld+dmb.sy.t && /bin/rm MP+dsb.oshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.oshlds.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.oshlds.c
$GCC $GCCOPTS -S MP+dsb.oshlds.c && awk -f show.awk MP+dsb.oshlds.s > MP+dsb.oshlds.t && /bin/rm MP+dsb.oshlds.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.oshs.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.oshs.c
$GCC $GCCOPTS -S MP+dsb.oshs.c && awk -f show.awk MP+dsb.oshs.s > MP+dsb.oshs.t && /bin/rm MP+dsb.oshs.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.oshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.oshst+dmb.sy.c
$GCC $GCCOPTS -S MP+dsb.oshst+dmb.sy.c && awk -f show.awk MP+dsb.oshst+dmb.sy.s > MP+dsb.oshst+dmb.sy.t && /bin/rm MP+dsb.oshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.oshsts.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.oshsts.c
$GCC $GCCOPTS -S MP+dsb.oshsts.c && awk -f show.awk MP+dsb.oshsts.s > MP+dsb.oshsts.t && /bin/rm MP+dsb.oshsts.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.st+dmb.sy.c
$GCC $GCCOPTS -S MP+dsb.st+dmb.sy.c && awk -f show.awk MP+dsb.st+dmb.sy.s > MP+dsb.st+dmb.sy.t && /bin/rm MP+dsb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.sts.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.sts.c
$GCC $GCCOPTS -S MP+dsb.sts.c && awk -f show.awk MP+dsb.sts.s > MP+dsb.sts.t && /bin/rm MP+dsb.sts.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S MP+dsb.sy+dmb.sy.c && awk -f show.awk MP+dsb.sy+dmb.sy.s > MP+dsb.sy+dmb.sy.t && /bin/rm MP+dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.sys.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.sys.c
$GCC $GCCOPTS -S MP+dsb.sys.c && awk -f show.awk MP+dsb.sys.s > MP+dsb.sys.t && /bin/rm MP+dsb.sys.s
$GCC $GCCOPTS $LINKOPTS -o MP+isb+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+isb+dmb.sy.c
$GCC $GCCOPTS -S MP+isb+dmb.sy.c && awk -f show.awk MP+isb+dmb.sy.s > MP+isb+dmb.sy.t && /bin/rm MP+isb+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+isbs.exe affinity.o outs.o utils.o litmus_rand.o MP+isbs.c
$GCC $GCCOPTS -S MP+isbs.c && awk -f show.awk MP+isbs.s > MP+isbs.t && /bin/rm MP+isbs.s
$GCC $GCCOPTS $LINKOPTS -o MP+pos.exe affinity.o outs.o utils.o litmus_rand.o MP+pos.c
$GCC $GCCOPTS -S MP+pos.c && awk -f show.awk MP+pos.s > MP+pos.t && /bin/rm MP+pos.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.ish+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.ish+dmb.sy.c
$GCC $GCCOPTS -S R+dmb.ish+dmb.sy.c && awk -f show.awk R+dmb.ish+dmb.sy.s > R+dmb.ish+dmb.sy.t && /bin/rm R+dmb.ish+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.ishld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.ishld+dmb.sy.c
$GCC $GCCOPTS -S R+dmb.ishld+dmb.sy.c && awk -f show.awk R+dmb.ishld+dmb.sy.s > R+dmb.ishld+dmb.sy.t && /bin/rm R+dmb.ishld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.ishlds.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.ishlds.c
$GCC $GCCOPTS -S R+dmb.ishlds.c && awk -f show.awk R+dmb.ishlds.s > R+dmb.ishlds.t && /bin/rm R+dmb.ishlds.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.ishs.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.ishs.c
$GCC $GCCOPTS -S R+dmb.ishs.c && awk -f show.awk R+dmb.ishs.s > R+dmb.ishs.t && /bin/rm R+dmb.ishs.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.ishst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.ishst+dmb.sy.c
$GCC $GCCOPTS -S R+dmb.ishst+dmb.sy.c && awk -f show.awk R+dmb.ishst+dmb.sy.s > R+dmb.ishst+dmb.sy.t && /bin/rm R+dmb.ishst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.ishsts.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.ishsts.c
$GCC $GCCOPTS -S R+dmb.ishsts.c && awk -f show.awk R+dmb.ishsts.s > R+dmb.ishsts.t && /bin/rm R+dmb.ishsts.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S R+dmb.ld+dmb.sy.c && awk -f show.awk R+dmb.ld+dmb.sy.s > R+dmb.ld+dmb.sy.t && /bin/rm R+dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.lds.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.lds.c
$GCC $GCCOPTS -S R+dmb.lds.c && awk -f show.awk R+dmb.lds.s > R+dmb.lds.t && /bin/rm R+dmb.lds.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.nsh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.nsh+dmb.sy.c
$GCC $GCCOPTS -S R+dmb.nsh+dmb.sy.c && awk -f show.awk R+dmb.nsh+dmb.sy.s > R+dmb.nsh+dmb.sy.t && /bin/rm R+dmb.nsh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.nshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.nshld+dmb.sy.c
$GCC $GCCOPTS -S R+dmb.nshld+dmb.sy.c && awk -f show.awk R+dmb.nshld+dmb.sy.s > R+dmb.nshld+dmb.sy.t && /bin/rm R+dmb.nshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.nshlds.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.nshlds.c
$GCC $GCCOPTS -S R+dmb.nshlds.c && awk -f show.awk R+dmb.nshlds.s > R+dmb.nshlds.t && /bin/rm R+dmb.nshlds.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.nshs.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.nshs.c
$GCC $GCCOPTS -S R+dmb.nshs.c && awk -f show.awk R+dmb.nshs.s > R+dmb.nshs.t && /bin/rm R+dmb.nshs.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.nshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.nshst+dmb.sy.c
$GCC $GCCOPTS -S R+dmb.nshst+dmb.sy.c && awk -f show.awk R+dmb.nshst+dmb.sy.s > R+dmb.nshst+dmb.sy.t && /bin/rm R+dmb.nshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.nshsts.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.nshsts.c
$GCC $GCCOPTS -S R+dmb.nshsts.c && awk -f show.awk R+dmb.nshsts.s > R+dmb.nshsts.t && /bin/rm R+dmb.nshsts.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.osh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.osh+dmb.sy.c
$GCC $GCCOPTS -S R+dmb.osh+dmb.sy.c && awk -f show.awk R+dmb.osh+dmb.sy.s > R+dmb.osh+dmb.sy.t && /bin/rm R+dmb.osh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.oshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.oshld+dmb.sy.c
$GCC $GCCOPTS -S R+dmb.oshld+dmb.sy.c && awk -f show.awk R+dmb.oshld+dmb.sy.s > R+dmb.oshld+dmb.sy.t && /bin/rm R+dmb.oshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.oshlds.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.oshlds.c
$GCC $GCCOPTS -S R+dmb.oshlds.c && awk -f show.awk R+dmb.oshlds.s > R+dmb.oshlds.t && /bin/rm R+dmb.oshlds.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.oshs.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.oshs.c
$GCC $GCCOPTS -S R+dmb.oshs.c && awk -f show.awk R+dmb.oshs.s > R+dmb.oshs.t && /bin/rm R+dmb.oshs.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.oshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.oshst+dmb.sy.c
$GCC $GCCOPTS -S R+dmb.oshst+dmb.sy.c && awk -f show.awk R+dmb.oshst+dmb.sy.s > R+dmb.oshst+dmb.sy.t && /bin/rm R+dmb.oshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.oshsts.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.oshsts.c
$GCC $GCCOPTS -S R+dmb.oshsts.c && awk -f show.awk R+dmb.oshsts.s > R+dmb.oshsts.t && /bin/rm R+dmb.oshsts.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+dmb.sy.c
$GCC $GCCOPTS -S R+dmb.st+dmb.sy.c && awk -f show.awk R+dmb.st+dmb.sy.s > R+dmb.st+dmb.sy.t && /bin/rm R+dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sts.c
$GCC $GCCOPTS -S R+dmb.sts.c && awk -f show.awk R+dmb.sts.s > R+dmb.sts.t && /bin/rm R+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.ish.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.ish.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.ish.c && awk -f show.awk R+dmb.sy+dmb.ish.s > R+dmb.sy+dmb.ish.t && /bin/rm R+dmb.sy+dmb.ish.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.ishld.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.ishld.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.ishld.c && awk -f show.awk R+dmb.sy+dmb.ishld.s > R+dmb.sy+dmb.ishld.t && /bin/rm R+dmb.sy+dmb.ishld.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.ishst.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.ishst.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.ishst.c && awk -f show.awk R+dmb.sy+dmb.ishst.s > R+dmb.sy+dmb.ishst.t && /bin/rm R+dmb.sy+dmb.ishst.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.ld.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.ld.c && awk -f show.awk R+dmb.sy+dmb.ld.s > R+dmb.sy+dmb.ld.t && /bin/rm R+dmb.sy+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.nsh.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.nsh.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.nsh.c && awk -f show.awk R+dmb.sy+dmb.nsh.s > R+dmb.sy+dmb.nsh.t && /bin/rm R+dmb.sy+dmb.nsh.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.nshld.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.nshld.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.nshld.c && awk -f show.awk R+dmb.sy+dmb.nshld.s > R+dmb.sy+dmb.nshld.t && /bin/rm R+dmb.sy+dmb.nshld.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.nshst.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.nshst.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.nshst.c && awk -f show.awk R+dmb.sy+dmb.nshst.s > R+dmb.sy+dmb.nshst.t && /bin/rm R+dmb.sy+dmb.nshst.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.osh.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.osh.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.osh.c && awk -f show.awk R+dmb.sy+dmb.osh.s > R+dmb.sy+dmb.osh.t && /bin/rm R+dmb.sy+dmb.osh.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.oshld.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.oshld.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.oshld.c && awk -f show.awk R+dmb.sy+dmb.oshld.s > R+dmb.sy+dmb.oshld.t && /bin/rm R+dmb.sy+dmb.oshld.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.oshst.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.oshst.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.oshst.c && awk -f show.awk R+dmb.sy+dmb.oshst.s > R+dmb.sy+dmb.oshst.t && /bin/rm R+dmb.sy+dmb.oshst.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.st.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.st.c && awk -f show.awk R+dmb.sy+dmb.st.s > R+dmb.sy+dmb.st.t && /bin/rm R+dmb.sy+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dsb.ish.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dsb.ish.c
$GCC $GCCOPTS -S R+dmb.sy+dsb.ish.c && awk -f show.awk R+dmb.sy+dsb.ish.s > R+dmb.sy+dsb.ish.t && /bin/rm R+dmb.sy+dsb.ish.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dsb.ishld.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dsb.ishld.c
$GCC $GCCOPTS -S R+dmb.sy+dsb.ishld.c && awk -f show.awk R+dmb.sy+dsb.ishld.s > R+dmb.sy+dsb.ishld.t && /bin/rm R+dmb.sy+dsb.ishld.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dsb.ishst.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dsb.ishst.c
$GCC $GCCOPTS -S R+dmb.sy+dsb.ishst.c && awk -f show.awk R+dmb.sy+dsb.ishst.s > R+dmb.sy+dsb.ishst.t && /bin/rm R+dmb.sy+dsb.ishst.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dsb.ld.c
$GCC $GCCOPTS -S R+dmb.sy+dsb.ld.c && awk -f show.awk R+dmb.sy+dsb.ld.s > R+dmb.sy+dsb.ld.t && /bin/rm R+dmb.sy+dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dsb.nsh.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dsb.nsh.c
$GCC $GCCOPTS -S R+dmb.sy+dsb.nsh.c && awk -f show.awk R+dmb.sy+dsb.nsh.s > R+dmb.sy+dsb.nsh.t && /bin/rm R+dmb.sy+dsb.nsh.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dsb.nshld.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dsb.nshld.c
$GCC $GCCOPTS -S R+dmb.sy+dsb.nshld.c && awk -f show.awk R+dmb.sy+dsb.nshld.s > R+dmb.sy+dsb.nshld.t && /bin/rm R+dmb.sy+dsb.nshld.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dsb.nshst.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dsb.nshst.c
$GCC $GCCOPTS -S R+dmb.sy+dsb.nshst.c && awk -f show.awk R+dmb.sy+dsb.nshst.s > R+dmb.sy+dsb.nshst.t && /bin/rm R+dmb.sy+dsb.nshst.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dsb.osh.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dsb.osh.c
$GCC $GCCOPTS -S R+dmb.sy+dsb.osh.c && awk -f show.awk R+dmb.sy+dsb.osh.s > R+dmb.sy+dsb.osh.t && /bin/rm R+dmb.sy+dsb.osh.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dsb.oshld.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dsb.oshld.c
$GCC $GCCOPTS -S R+dmb.sy+dsb.oshld.c && awk -f show.awk R+dmb.sy+dsb.oshld.s > R+dmb.sy+dsb.oshld.t && /bin/rm R+dmb.sy+dsb.oshld.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dsb.oshst.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dsb.oshst.c
$GCC $GCCOPTS -S R+dmb.sy+dsb.oshst.c && awk -f show.awk R+dmb.sy+dsb.oshst.s > R+dmb.sy+dsb.oshst.t && /bin/rm R+dmb.sy+dsb.oshst.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dsb.st.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dsb.st.c
$GCC $GCCOPTS -S R+dmb.sy+dsb.st.c && awk -f show.awk R+dmb.sy+dsb.st.s > R+dmb.sy+dsb.st.t && /bin/rm R+dmb.sy+dsb.st.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dsb.sy.c
$GCC $GCCOPTS -S R+dmb.sy+dsb.sy.c && awk -f show.awk R+dmb.sy+dsb.sy.s > R+dmb.sy+dsb.sy.t && /bin/rm R+dmb.sy+dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+isb.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+isb.c
$GCC $GCCOPTS -S R+dmb.sy+isb.c && awk -f show.awk R+dmb.sy+isb.s > R+dmb.sy+isb.t && /bin/rm R+dmb.sy+isb.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sys.c
$GCC $GCCOPTS -S R+dmb.sys.c && awk -f show.awk R+dmb.sys.s > R+dmb.sys.t && /bin/rm R+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.ish+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.ish+dmb.sy.c
$GCC $GCCOPTS -S R+dsb.ish+dmb.sy.c && awk -f show.awk R+dsb.ish+dmb.sy.s > R+dsb.ish+dmb.sy.t && /bin/rm R+dsb.ish+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.ishld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.ishld+dmb.sy.c
$GCC $GCCOPTS -S R+dsb.ishld+dmb.sy.c && awk -f show.awk R+dsb.ishld+dmb.sy.s > R+dsb.ishld+dmb.sy.t && /bin/rm R+dsb.ishld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.ishlds.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.ishlds.c
$GCC $GCCOPTS -S R+dsb.ishlds.c && awk -f show.awk R+dsb.ishlds.s > R+dsb.ishlds.t && /bin/rm R+dsb.ishlds.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.ishs.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.ishs.c
$GCC $GCCOPTS -S R+dsb.ishs.c && awk -f show.awk R+dsb.ishs.s > R+dsb.ishs.t && /bin/rm R+dsb.ishs.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.ishst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.ishst+dmb.sy.c
$GCC $GCCOPTS -S R+dsb.ishst+dmb.sy.c && awk -f show.awk R+dsb.ishst+dmb.sy.s > R+dsb.ishst+dmb.sy.t && /bin/rm R+dsb.ishst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.ishsts.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.ishsts.c
$GCC $GCCOPTS -S R+dsb.ishsts.c && awk -f show.awk R+dsb.ishsts.s > R+dsb.ishsts.t && /bin/rm R+dsb.ishsts.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S R+dsb.ld+dmb.sy.c && awk -f show.awk R+dsb.ld+dmb.sy.s > R+dsb.ld+dmb.sy.t && /bin/rm R+dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.lds.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.lds.c
$GCC $GCCOPTS -S R+dsb.lds.c && awk -f show.awk R+dsb.lds.s > R+dsb.lds.t && /bin/rm R+dsb.lds.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.nsh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.nsh+dmb.sy.c
$GCC $GCCOPTS -S R+dsb.nsh+dmb.sy.c && awk -f show.awk R+dsb.nsh+dmb.sy.s > R+dsb.nsh+dmb.sy.t && /bin/rm R+dsb.nsh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.nshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.nshld+dmb.sy.c
$GCC $GCCOPTS -S R+dsb.nshld+dmb.sy.c && awk -f show.awk R+dsb.nshld+dmb.sy.s > R+dsb.nshld+dmb.sy.t && /bin/rm R+dsb.nshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.nshlds.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.nshlds.c
$GCC $GCCOPTS -S R+dsb.nshlds.c && awk -f show.awk R+dsb.nshlds.s > R+dsb.nshlds.t && /bin/rm R+dsb.nshlds.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.nshs.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.nshs.c
$GCC $GCCOPTS -S R+dsb.nshs.c && awk -f show.awk R+dsb.nshs.s > R+dsb.nshs.t && /bin/rm R+dsb.nshs.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.nshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.nshst+dmb.sy.c
$GCC $GCCOPTS -S R+dsb.nshst+dmb.sy.c && awk -f show.awk R+dsb.nshst+dmb.sy.s > R+dsb.nshst+dmb.sy.t && /bin/rm R+dsb.nshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.nshsts.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.nshsts.c
$GCC $GCCOPTS -S R+dsb.nshsts.c && awk -f show.awk R+dsb.nshsts.s > R+dsb.nshsts.t && /bin/rm R+dsb.nshsts.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.osh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.osh+dmb.sy.c
$GCC $GCCOPTS -S R+dsb.osh+dmb.sy.c && awk -f show.awk R+dsb.osh+dmb.sy.s > R+dsb.osh+dmb.sy.t && /bin/rm R+dsb.osh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.oshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.oshld+dmb.sy.c
$GCC $GCCOPTS -S R+dsb.oshld+dmb.sy.c && awk -f show.awk R+dsb.oshld+dmb.sy.s > R+dsb.oshld+dmb.sy.t && /bin/rm R+dsb.oshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.oshlds.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.oshlds.c
$GCC $GCCOPTS -S R+dsb.oshlds.c && awk -f show.awk R+dsb.oshlds.s > R+dsb.oshlds.t && /bin/rm R+dsb.oshlds.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.oshs.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.oshs.c
$GCC $GCCOPTS -S R+dsb.oshs.c && awk -f show.awk R+dsb.oshs.s > R+dsb.oshs.t && /bin/rm R+dsb.oshs.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.oshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.oshst+dmb.sy.c
$GCC $GCCOPTS -S R+dsb.oshst+dmb.sy.c && awk -f show.awk R+dsb.oshst+dmb.sy.s > R+dsb.oshst+dmb.sy.t && /bin/rm R+dsb.oshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.oshsts.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.oshsts.c
$GCC $GCCOPTS -S R+dsb.oshsts.c && awk -f show.awk R+dsb.oshsts.s > R+dsb.oshsts.t && /bin/rm R+dsb.oshsts.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.st+dmb.sy.c
$GCC $GCCOPTS -S R+dsb.st+dmb.sy.c && awk -f show.awk R+dsb.st+dmb.sy.s > R+dsb.st+dmb.sy.t && /bin/rm R+dsb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.sts.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.sts.c
$GCC $GCCOPTS -S R+dsb.sts.c && awk -f show.awk R+dsb.sts.s > R+dsb.sts.t && /bin/rm R+dsb.sts.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S R+dsb.sy+dmb.sy.c && awk -f show.awk R+dsb.sy+dmb.sy.s > R+dsb.sy+dmb.sy.t && /bin/rm R+dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.sys.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.sys.c
$GCC $GCCOPTS -S R+dsb.sys.c && awk -f show.awk R+dsb.sys.s > R+dsb.sys.t && /bin/rm R+dsb.sys.s
$GCC $GCCOPTS $LINKOPTS -o R+isb+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+isb+dmb.sy.c
$GCC $GCCOPTS -S R+isb+dmb.sy.c && awk -f show.awk R+isb+dmb.sy.s > R+isb+dmb.sy.t && /bin/rm R+isb+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+isbs.exe affinity.o outs.o utils.o litmus_rand.o R+isbs.c
$GCC $GCCOPTS -S R+isbs.c && awk -f show.awk R+isbs.s > R+isbs.t && /bin/rm R+isbs.s
$GCC $GCCOPTS $LINKOPTS -o R+pos.exe affinity.o outs.o utils.o litmus_rand.o R+pos.c
$GCC $GCCOPTS -S R+pos.c && awk -f show.awk R+pos.s > R+pos.t && /bin/rm R+pos.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.ish+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.ish+dmb.sy.c
$GCC $GCCOPTS -S S+dmb.ish+dmb.sy.c && awk -f show.awk S+dmb.ish+dmb.sy.s > S+dmb.ish+dmb.sy.t && /bin/rm S+dmb.ish+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.ishld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.ishld+dmb.sy.c
$GCC $GCCOPTS -S S+dmb.ishld+dmb.sy.c && awk -f show.awk S+dmb.ishld+dmb.sy.s > S+dmb.ishld+dmb.sy.t && /bin/rm S+dmb.ishld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.ishlds.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.ishlds.c
$GCC $GCCOPTS -S S+dmb.ishlds.c && awk -f show.awk S+dmb.ishlds.s > S+dmb.ishlds.t && /bin/rm S+dmb.ishlds.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.ishs.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.ishs.c
$GCC $GCCOPTS -S S+dmb.ishs.c && awk -f show.awk S+dmb.ishs.s > S+dmb.ishs.t && /bin/rm S+dmb.ishs.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.ishst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.ishst+dmb.sy.c
$GCC $GCCOPTS -S S+dmb.ishst+dmb.sy.c && awk -f show.awk S+dmb.ishst+dmb.sy.s > S+dmb.ishst+dmb.sy.t && /bin/rm S+dmb.ishst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.ishsts.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.ishsts.c
$GCC $GCCOPTS -S S+dmb.ishsts.c && awk -f show.awk S+dmb.ishsts.s > S+dmb.ishsts.t && /bin/rm S+dmb.ishsts.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S S+dmb.ld+dmb.sy.c && awk -f show.awk S+dmb.ld+dmb.sy.s > S+dmb.ld+dmb.sy.t && /bin/rm S+dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.lds.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.lds.c
$GCC $GCCOPTS -S S+dmb.lds.c && awk -f show.awk S+dmb.lds.s > S+dmb.lds.t && /bin/rm S+dmb.lds.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.nsh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.nsh+dmb.sy.c
$GCC $GCCOPTS -S S+dmb.nsh+dmb.sy.c && awk -f show.awk S+dmb.nsh+dmb.sy.s > S+dmb.nsh+dmb.sy.t && /bin/rm S+dmb.nsh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.nshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.nshld+dmb.sy.c
$GCC $GCCOPTS -S S+dmb.nshld+dmb.sy.c && awk -f show.awk S+dmb.nshld+dmb.sy.s > S+dmb.nshld+dmb.sy.t && /bin/rm S+dmb.nshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.nshlds.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.nshlds.c
$GCC $GCCOPTS -S S+dmb.nshlds.c && awk -f show.awk S+dmb.nshlds.s > S+dmb.nshlds.t && /bin/rm S+dmb.nshlds.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.nshs.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.nshs.c
$GCC $GCCOPTS -S S+dmb.nshs.c && awk -f show.awk S+dmb.nshs.s > S+dmb.nshs.t && /bin/rm S+dmb.nshs.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.nshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.nshst+dmb.sy.c
$GCC $GCCOPTS -S S+dmb.nshst+dmb.sy.c && awk -f show.awk S+dmb.nshst+dmb.sy.s > S+dmb.nshst+dmb.sy.t && /bin/rm S+dmb.nshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.nshsts.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.nshsts.c
$GCC $GCCOPTS -S S+dmb.nshsts.c && awk -f show.awk S+dmb.nshsts.s > S+dmb.nshsts.t && /bin/rm S+dmb.nshsts.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.osh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.osh+dmb.sy.c
$GCC $GCCOPTS -S S+dmb.osh+dmb.sy.c && awk -f show.awk S+dmb.osh+dmb.sy.s > S+dmb.osh+dmb.sy.t && /bin/rm S+dmb.osh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.oshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.oshld+dmb.sy.c
$GCC $GCCOPTS -S S+dmb.oshld+dmb.sy.c && awk -f show.awk S+dmb.oshld+dmb.sy.s > S+dmb.oshld+dmb.sy.t && /bin/rm S+dmb.oshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.oshlds.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.oshlds.c
$GCC $GCCOPTS -S S+dmb.oshlds.c && awk -f show.awk S+dmb.oshlds.s > S+dmb.oshlds.t && /bin/rm S+dmb.oshlds.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.oshs.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.oshs.c
$GCC $GCCOPTS -S S+dmb.oshs.c && awk -f show.awk S+dmb.oshs.s > S+dmb.oshs.t && /bin/rm S+dmb.oshs.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.oshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.oshst+dmb.sy.c
$GCC $GCCOPTS -S S+dmb.oshst+dmb.sy.c && awk -f show.awk S+dmb.oshst+dmb.sy.s > S+dmb.oshst+dmb.sy.t && /bin/rm S+dmb.oshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.oshsts.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.oshsts.c
$GCC $GCCOPTS -S S+dmb.oshsts.c && awk -f show.awk S+dmb.oshsts.s > S+dmb.oshsts.t && /bin/rm S+dmb.oshsts.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+dmb.sy.c
$GCC $GCCOPTS -S S+dmb.st+dmb.sy.c && awk -f show.awk S+dmb.st+dmb.sy.s > S+dmb.st+dmb.sy.t && /bin/rm S+dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sts.c
$GCC $GCCOPTS -S S+dmb.sts.c && awk -f show.awk S+dmb.sts.s > S+dmb.sts.t && /bin/rm S+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dmb.ish.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dmb.ish.c
$GCC $GCCOPTS -S S+dmb.sy+dmb.ish.c && awk -f show.awk S+dmb.sy+dmb.ish.s > S+dmb.sy+dmb.ish.t && /bin/rm S+dmb.sy+dmb.ish.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dmb.ishld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dmb.ishld.c
$GCC $GCCOPTS -S S+dmb.sy+dmb.ishld.c && awk -f show.awk S+dmb.sy+dmb.ishld.s > S+dmb.sy+dmb.ishld.t && /bin/rm S+dmb.sy+dmb.ishld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dmb.ishst.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dmb.ishst.c
$GCC $GCCOPTS -S S+dmb.sy+dmb.ishst.c && awk -f show.awk S+dmb.sy+dmb.ishst.s > S+dmb.sy+dmb.ishst.t && /bin/rm S+dmb.sy+dmb.ishst.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+dmb.ld.c && awk -f show.awk S+dmb.sy+dmb.ld.s > S+dmb.sy+dmb.ld.t && /bin/rm S+dmb.sy+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dmb.nsh.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dmb.nsh.c
$GCC $GCCOPTS -S S+dmb.sy+dmb.nsh.c && awk -f show.awk S+dmb.sy+dmb.nsh.s > S+dmb.sy+dmb.nsh.t && /bin/rm S+dmb.sy+dmb.nsh.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dmb.nshld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dmb.nshld.c
$GCC $GCCOPTS -S S+dmb.sy+dmb.nshld.c && awk -f show.awk S+dmb.sy+dmb.nshld.s > S+dmb.sy+dmb.nshld.t && /bin/rm S+dmb.sy+dmb.nshld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dmb.nshst.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dmb.nshst.c
$GCC $GCCOPTS -S S+dmb.sy+dmb.nshst.c && awk -f show.awk S+dmb.sy+dmb.nshst.s > S+dmb.sy+dmb.nshst.t && /bin/rm S+dmb.sy+dmb.nshst.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dmb.osh.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dmb.osh.c
$GCC $GCCOPTS -S S+dmb.sy+dmb.osh.c && awk -f show.awk S+dmb.sy+dmb.osh.s > S+dmb.sy+dmb.osh.t && /bin/rm S+dmb.sy+dmb.osh.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dmb.oshld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dmb.oshld.c
$GCC $GCCOPTS -S S+dmb.sy+dmb.oshld.c && awk -f show.awk S+dmb.sy+dmb.oshld.s > S+dmb.sy+dmb.oshld.t && /bin/rm S+dmb.sy+dmb.oshld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dmb.oshst.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dmb.oshst.c
$GCC $GCCOPTS -S S+dmb.sy+dmb.oshst.c && awk -f show.awk S+dmb.sy+dmb.oshst.s > S+dmb.sy+dmb.oshst.t && /bin/rm S+dmb.sy+dmb.oshst.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dmb.st.c
$GCC $GCCOPTS -S S+dmb.sy+dmb.st.c && awk -f show.awk S+dmb.sy+dmb.st.s > S+dmb.sy+dmb.st.t && /bin/rm S+dmb.sy+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dsb.ish.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dsb.ish.c
$GCC $GCCOPTS -S S+dmb.sy+dsb.ish.c && awk -f show.awk S+dmb.sy+dsb.ish.s > S+dmb.sy+dsb.ish.t && /bin/rm S+dmb.sy+dsb.ish.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dsb.ishld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dsb.ishld.c
$GCC $GCCOPTS -S S+dmb.sy+dsb.ishld.c && awk -f show.awk S+dmb.sy+dsb.ishld.s > S+dmb.sy+dsb.ishld.t && /bin/rm S+dmb.sy+dsb.ishld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dsb.ishst.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dsb.ishst.c
$GCC $GCCOPTS -S S+dmb.sy+dsb.ishst.c && awk -f show.awk S+dmb.sy+dsb.ishst.s > S+dmb.sy+dsb.ishst.t && /bin/rm S+dmb.sy+dsb.ishst.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+dsb.ld.c && awk -f show.awk S+dmb.sy+dsb.ld.s > S+dmb.sy+dsb.ld.t && /bin/rm S+dmb.sy+dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dsb.nsh.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dsb.nsh.c
$GCC $GCCOPTS -S S+dmb.sy+dsb.nsh.c && awk -f show.awk S+dmb.sy+dsb.nsh.s > S+dmb.sy+dsb.nsh.t && /bin/rm S+dmb.sy+dsb.nsh.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dsb.nshld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dsb.nshld.c
$GCC $GCCOPTS -S S+dmb.sy+dsb.nshld.c && awk -f show.awk S+dmb.sy+dsb.nshld.s > S+dmb.sy+dsb.nshld.t && /bin/rm S+dmb.sy+dsb.nshld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dsb.nshst.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dsb.nshst.c
$GCC $GCCOPTS -S S+dmb.sy+dsb.nshst.c && awk -f show.awk S+dmb.sy+dsb.nshst.s > S+dmb.sy+dsb.nshst.t && /bin/rm S+dmb.sy+dsb.nshst.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dsb.osh.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dsb.osh.c
$GCC $GCCOPTS -S S+dmb.sy+dsb.osh.c && awk -f show.awk S+dmb.sy+dsb.osh.s > S+dmb.sy+dsb.osh.t && /bin/rm S+dmb.sy+dsb.osh.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dsb.oshld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dsb.oshld.c
$GCC $GCCOPTS -S S+dmb.sy+dsb.oshld.c && awk -f show.awk S+dmb.sy+dsb.oshld.s > S+dmb.sy+dsb.oshld.t && /bin/rm S+dmb.sy+dsb.oshld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dsb.oshst.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dsb.oshst.c
$GCC $GCCOPTS -S S+dmb.sy+dsb.oshst.c && awk -f show.awk S+dmb.sy+dsb.oshst.s > S+dmb.sy+dsb.oshst.t && /bin/rm S+dmb.sy+dsb.oshst.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dsb.st.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dsb.st.c
$GCC $GCCOPTS -S S+dmb.sy+dsb.st.c && awk -f show.awk S+dmb.sy+dsb.st.s > S+dmb.sy+dsb.st.t && /bin/rm S+dmb.sy+dsb.st.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dsb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+dsb.sy.c && awk -f show.awk S+dmb.sy+dsb.sy.s > S+dmb.sy+dsb.sy.t && /bin/rm S+dmb.sy+dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+isb.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+isb.c
$GCC $GCCOPTS -S S+dmb.sy+isb.c && awk -f show.awk S+dmb.sy+isb.s > S+dmb.sy+isb.t && /bin/rm S+dmb.sy+isb.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sys.c
$GCC $GCCOPTS -S S+dmb.sys.c && awk -f show.awk S+dmb.sys.s > S+dmb.sys.t && /bin/rm S+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.ish+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.ish+dmb.sy.c
$GCC $GCCOPTS -S S+dsb.ish+dmb.sy.c && awk -f show.awk S+dsb.ish+dmb.sy.s > S+dsb.ish+dmb.sy.t && /bin/rm S+dsb.ish+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.ishld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.ishld+dmb.sy.c
$GCC $GCCOPTS -S S+dsb.ishld+dmb.sy.c && awk -f show.awk S+dsb.ishld+dmb.sy.s > S+dsb.ishld+dmb.sy.t && /bin/rm S+dsb.ishld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.ishlds.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.ishlds.c
$GCC $GCCOPTS -S S+dsb.ishlds.c && awk -f show.awk S+dsb.ishlds.s > S+dsb.ishlds.t && /bin/rm S+dsb.ishlds.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.ishs.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.ishs.c
$GCC $GCCOPTS -S S+dsb.ishs.c && awk -f show.awk S+dsb.ishs.s > S+dsb.ishs.t && /bin/rm S+dsb.ishs.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.ishst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.ishst+dmb.sy.c
$GCC $GCCOPTS -S S+dsb.ishst+dmb.sy.c && awk -f show.awk S+dsb.ishst+dmb.sy.s > S+dsb.ishst+dmb.sy.t && /bin/rm S+dsb.ishst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.ishsts.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.ishsts.c
$GCC $GCCOPTS -S S+dsb.ishsts.c && awk -f show.awk S+dsb.ishsts.s > S+dsb.ishsts.t && /bin/rm S+dsb.ishsts.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S S+dsb.ld+dmb.sy.c && awk -f show.awk S+dsb.ld+dmb.sy.s > S+dsb.ld+dmb.sy.t && /bin/rm S+dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.lds.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.lds.c
$GCC $GCCOPTS -S S+dsb.lds.c && awk -f show.awk S+dsb.lds.s > S+dsb.lds.t && /bin/rm S+dsb.lds.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.nsh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.nsh+dmb.sy.c
$GCC $GCCOPTS -S S+dsb.nsh+dmb.sy.c && awk -f show.awk S+dsb.nsh+dmb.sy.s > S+dsb.nsh+dmb.sy.t && /bin/rm S+dsb.nsh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.nshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.nshld+dmb.sy.c
$GCC $GCCOPTS -S S+dsb.nshld+dmb.sy.c && awk -f show.awk S+dsb.nshld+dmb.sy.s > S+dsb.nshld+dmb.sy.t && /bin/rm S+dsb.nshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.nshlds.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.nshlds.c
$GCC $GCCOPTS -S S+dsb.nshlds.c && awk -f show.awk S+dsb.nshlds.s > S+dsb.nshlds.t && /bin/rm S+dsb.nshlds.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.nshs.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.nshs.c
$GCC $GCCOPTS -S S+dsb.nshs.c && awk -f show.awk S+dsb.nshs.s > S+dsb.nshs.t && /bin/rm S+dsb.nshs.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.nshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.nshst+dmb.sy.c
$GCC $GCCOPTS -S S+dsb.nshst+dmb.sy.c && awk -f show.awk S+dsb.nshst+dmb.sy.s > S+dsb.nshst+dmb.sy.t && /bin/rm S+dsb.nshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.nshsts.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.nshsts.c
$GCC $GCCOPTS -S S+dsb.nshsts.c && awk -f show.awk S+dsb.nshsts.s > S+dsb.nshsts.t && /bin/rm S+dsb.nshsts.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.osh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.osh+dmb.sy.c
$GCC $GCCOPTS -S S+dsb.osh+dmb.sy.c && awk -f show.awk S+dsb.osh+dmb.sy.s > S+dsb.osh+dmb.sy.t && /bin/rm S+dsb.osh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.oshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.oshld+dmb.sy.c
$GCC $GCCOPTS -S S+dsb.oshld+dmb.sy.c && awk -f show.awk S+dsb.oshld+dmb.sy.s > S+dsb.oshld+dmb.sy.t && /bin/rm S+dsb.oshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.oshlds.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.oshlds.c
$GCC $GCCOPTS -S S+dsb.oshlds.c && awk -f show.awk S+dsb.oshlds.s > S+dsb.oshlds.t && /bin/rm S+dsb.oshlds.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.oshs.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.oshs.c
$GCC $GCCOPTS -S S+dsb.oshs.c && awk -f show.awk S+dsb.oshs.s > S+dsb.oshs.t && /bin/rm S+dsb.oshs.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.oshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.oshst+dmb.sy.c
$GCC $GCCOPTS -S S+dsb.oshst+dmb.sy.c && awk -f show.awk S+dsb.oshst+dmb.sy.s > S+dsb.oshst+dmb.sy.t && /bin/rm S+dsb.oshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.oshsts.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.oshsts.c
$GCC $GCCOPTS -S S+dsb.oshsts.c && awk -f show.awk S+dsb.oshsts.s > S+dsb.oshsts.t && /bin/rm S+dsb.oshsts.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.st+dmb.sy.c
$GCC $GCCOPTS -S S+dsb.st+dmb.sy.c && awk -f show.awk S+dsb.st+dmb.sy.s > S+dsb.st+dmb.sy.t && /bin/rm S+dsb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.sts.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.sts.c
$GCC $GCCOPTS -S S+dsb.sts.c && awk -f show.awk S+dsb.sts.s > S+dsb.sts.t && /bin/rm S+dsb.sts.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S S+dsb.sy+dmb.sy.c && awk -f show.awk S+dsb.sy+dmb.sy.s > S+dsb.sy+dmb.sy.t && /bin/rm S+dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.sys.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.sys.c
$GCC $GCCOPTS -S S+dsb.sys.c && awk -f show.awk S+dsb.sys.s > S+dsb.sys.t && /bin/rm S+dsb.sys.s
$GCC $GCCOPTS $LINKOPTS -o S+isb+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+isb+dmb.sy.c
$GCC $GCCOPTS -S S+isb+dmb.sy.c && awk -f show.awk S+isb+dmb.sy.s > S+isb+dmb.sy.t && /bin/rm S+isb+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+isbs.exe affinity.o outs.o utils.o litmus_rand.o S+isbs.c
$GCC $GCCOPTS -S S+isbs.c && awk -f show.awk S+isbs.s > S+isbs.t && /bin/rm S+isbs.s
$GCC $GCCOPTS $LINKOPTS -o S+pos.exe affinity.o outs.o utils.o litmus_rand.o S+pos.c
$GCC $GCCOPTS -S S+pos.c && awk -f show.awk S+pos.s > S+pos.t && /bin/rm S+pos.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.ish+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.ish+dmb.sy.c
$GCC $GCCOPTS -S SB+dmb.ish+dmb.sy.c && awk -f show.awk SB+dmb.ish+dmb.sy.s > SB+dmb.ish+dmb.sy.t && /bin/rm SB+dmb.ish+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.ishld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.ishld+dmb.sy.c
$GCC $GCCOPTS -S SB+dmb.ishld+dmb.sy.c && awk -f show.awk SB+dmb.ishld+dmb.sy.s > SB+dmb.ishld+dmb.sy.t && /bin/rm SB+dmb.ishld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.ishlds.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.ishlds.c
$GCC $GCCOPTS -S SB+dmb.ishlds.c && awk -f show.awk SB+dmb.ishlds.s > SB+dmb.ishlds.t && /bin/rm SB+dmb.ishlds.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.ishs.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.ishs.c
$GCC $GCCOPTS -S SB+dmb.ishs.c && awk -f show.awk SB+dmb.ishs.s > SB+dmb.ishs.t && /bin/rm SB+dmb.ishs.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.ishst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.ishst+dmb.sy.c
$GCC $GCCOPTS -S SB+dmb.ishst+dmb.sy.c && awk -f show.awk SB+dmb.ishst+dmb.sy.s > SB+dmb.ishst+dmb.sy.t && /bin/rm SB+dmb.ishst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.ishsts.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.ishsts.c
$GCC $GCCOPTS -S SB+dmb.ishsts.c && awk -f show.awk SB+dmb.ishsts.s > SB+dmb.ishsts.t && /bin/rm SB+dmb.ishsts.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S SB+dmb.ld+dmb.sy.c && awk -f show.awk SB+dmb.ld+dmb.sy.s > SB+dmb.ld+dmb.sy.t && /bin/rm SB+dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.lds.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.lds.c
$GCC $GCCOPTS -S SB+dmb.lds.c && awk -f show.awk SB+dmb.lds.s > SB+dmb.lds.t && /bin/rm SB+dmb.lds.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.nsh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.nsh+dmb.sy.c
$GCC $GCCOPTS -S SB+dmb.nsh+dmb.sy.c && awk -f show.awk SB+dmb.nsh+dmb.sy.s > SB+dmb.nsh+dmb.sy.t && /bin/rm SB+dmb.nsh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.nshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.nshld+dmb.sy.c
$GCC $GCCOPTS -S SB+dmb.nshld+dmb.sy.c && awk -f show.awk SB+dmb.nshld+dmb.sy.s > SB+dmb.nshld+dmb.sy.t && /bin/rm SB+dmb.nshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.nshlds.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.nshlds.c
$GCC $GCCOPTS -S SB+dmb.nshlds.c && awk -f show.awk SB+dmb.nshlds.s > SB+dmb.nshlds.t && /bin/rm SB+dmb.nshlds.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.nshs.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.nshs.c
$GCC $GCCOPTS -S SB+dmb.nshs.c && awk -f show.awk SB+dmb.nshs.s > SB+dmb.nshs.t && /bin/rm SB+dmb.nshs.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.nshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.nshst+dmb.sy.c
$GCC $GCCOPTS -S SB+dmb.nshst+dmb.sy.c && awk -f show.awk SB+dmb.nshst+dmb.sy.s > SB+dmb.nshst+dmb.sy.t && /bin/rm SB+dmb.nshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.nshsts.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.nshsts.c
$GCC $GCCOPTS -S SB+dmb.nshsts.c && awk -f show.awk SB+dmb.nshsts.s > SB+dmb.nshsts.t && /bin/rm SB+dmb.nshsts.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.osh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.osh+dmb.sy.c
$GCC $GCCOPTS -S SB+dmb.osh+dmb.sy.c && awk -f show.awk SB+dmb.osh+dmb.sy.s > SB+dmb.osh+dmb.sy.t && /bin/rm SB+dmb.osh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.oshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.oshld+dmb.sy.c
$GCC $GCCOPTS -S SB+dmb.oshld+dmb.sy.c && awk -f show.awk SB+dmb.oshld+dmb.sy.s > SB+dmb.oshld+dmb.sy.t && /bin/rm SB+dmb.oshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.oshlds.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.oshlds.c
$GCC $GCCOPTS -S SB+dmb.oshlds.c && awk -f show.awk SB+dmb.oshlds.s > SB+dmb.oshlds.t && /bin/rm SB+dmb.oshlds.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.oshs.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.oshs.c
$GCC $GCCOPTS -S SB+dmb.oshs.c && awk -f show.awk SB+dmb.oshs.s > SB+dmb.oshs.t && /bin/rm SB+dmb.oshs.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.oshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.oshst+dmb.sy.c
$GCC $GCCOPTS -S SB+dmb.oshst+dmb.sy.c && awk -f show.awk SB+dmb.oshst+dmb.sy.s > SB+dmb.oshst+dmb.sy.t && /bin/rm SB+dmb.oshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.oshsts.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.oshsts.c
$GCC $GCCOPTS -S SB+dmb.oshsts.c && awk -f show.awk SB+dmb.oshsts.s > SB+dmb.oshsts.t && /bin/rm SB+dmb.oshsts.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.st+dmb.sy.c
$GCC $GCCOPTS -S SB+dmb.st+dmb.sy.c && awk -f show.awk SB+dmb.st+dmb.sy.s > SB+dmb.st+dmb.sy.t && /bin/rm SB+dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sts.c
$GCC $GCCOPTS -S SB+dmb.sts.c && awk -f show.awk SB+dmb.sts.s > SB+dmb.sts.t && /bin/rm SB+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sys.c
$GCC $GCCOPTS -S SB+dmb.sys.c && awk -f show.awk SB+dmb.sys.s > SB+dmb.sys.t && /bin/rm SB+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.ish+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.ish+dmb.sy.c
$GCC $GCCOPTS -S SB+dsb.ish+dmb.sy.c && awk -f show.awk SB+dsb.ish+dmb.sy.s > SB+dsb.ish+dmb.sy.t && /bin/rm SB+dsb.ish+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.ishld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.ishld+dmb.sy.c
$GCC $GCCOPTS -S SB+dsb.ishld+dmb.sy.c && awk -f show.awk SB+dsb.ishld+dmb.sy.s > SB+dsb.ishld+dmb.sy.t && /bin/rm SB+dsb.ishld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.ishlds.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.ishlds.c
$GCC $GCCOPTS -S SB+dsb.ishlds.c && awk -f show.awk SB+dsb.ishlds.s > SB+dsb.ishlds.t && /bin/rm SB+dsb.ishlds.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.ishs.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.ishs.c
$GCC $GCCOPTS -S SB+dsb.ishs.c && awk -f show.awk SB+dsb.ishs.s > SB+dsb.ishs.t && /bin/rm SB+dsb.ishs.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.ishst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.ishst+dmb.sy.c
$GCC $GCCOPTS -S SB+dsb.ishst+dmb.sy.c && awk -f show.awk SB+dsb.ishst+dmb.sy.s > SB+dsb.ishst+dmb.sy.t && /bin/rm SB+dsb.ishst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.ishsts.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.ishsts.c
$GCC $GCCOPTS -S SB+dsb.ishsts.c && awk -f show.awk SB+dsb.ishsts.s > SB+dsb.ishsts.t && /bin/rm SB+dsb.ishsts.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S SB+dsb.ld+dmb.sy.c && awk -f show.awk SB+dsb.ld+dmb.sy.s > SB+dsb.ld+dmb.sy.t && /bin/rm SB+dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.lds.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.lds.c
$GCC $GCCOPTS -S SB+dsb.lds.c && awk -f show.awk SB+dsb.lds.s > SB+dsb.lds.t && /bin/rm SB+dsb.lds.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.nsh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.nsh+dmb.sy.c
$GCC $GCCOPTS -S SB+dsb.nsh+dmb.sy.c && awk -f show.awk SB+dsb.nsh+dmb.sy.s > SB+dsb.nsh+dmb.sy.t && /bin/rm SB+dsb.nsh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.nshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.nshld+dmb.sy.c
$GCC $GCCOPTS -S SB+dsb.nshld+dmb.sy.c && awk -f show.awk SB+dsb.nshld+dmb.sy.s > SB+dsb.nshld+dmb.sy.t && /bin/rm SB+dsb.nshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.nshlds.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.nshlds.c
$GCC $GCCOPTS -S SB+dsb.nshlds.c && awk -f show.awk SB+dsb.nshlds.s > SB+dsb.nshlds.t && /bin/rm SB+dsb.nshlds.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.nshs.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.nshs.c
$GCC $GCCOPTS -S SB+dsb.nshs.c && awk -f show.awk SB+dsb.nshs.s > SB+dsb.nshs.t && /bin/rm SB+dsb.nshs.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.nshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.nshst+dmb.sy.c
$GCC $GCCOPTS -S SB+dsb.nshst+dmb.sy.c && awk -f show.awk SB+dsb.nshst+dmb.sy.s > SB+dsb.nshst+dmb.sy.t && /bin/rm SB+dsb.nshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.nshsts.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.nshsts.c
$GCC $GCCOPTS -S SB+dsb.nshsts.c && awk -f show.awk SB+dsb.nshsts.s > SB+dsb.nshsts.t && /bin/rm SB+dsb.nshsts.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.osh+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.osh+dmb.sy.c
$GCC $GCCOPTS -S SB+dsb.osh+dmb.sy.c && awk -f show.awk SB+dsb.osh+dmb.sy.s > SB+dsb.osh+dmb.sy.t && /bin/rm SB+dsb.osh+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.oshld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.oshld+dmb.sy.c
$GCC $GCCOPTS -S SB+dsb.oshld+dmb.sy.c && awk -f show.awk SB+dsb.oshld+dmb.sy.s > SB+dsb.oshld+dmb.sy.t && /bin/rm SB+dsb.oshld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.oshlds.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.oshlds.c
$GCC $GCCOPTS -S SB+dsb.oshlds.c && awk -f show.awk SB+dsb.oshlds.s > SB+dsb.oshlds.t && /bin/rm SB+dsb.oshlds.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.oshs.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.oshs.c
$GCC $GCCOPTS -S SB+dsb.oshs.c && awk -f show.awk SB+dsb.oshs.s > SB+dsb.oshs.t && /bin/rm SB+dsb.oshs.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.oshst+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.oshst+dmb.sy.c
$GCC $GCCOPTS -S SB+dsb.oshst+dmb.sy.c && awk -f show.awk SB+dsb.oshst+dmb.sy.s > SB+dsb.oshst+dmb.sy.t && /bin/rm SB+dsb.oshst+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.oshsts.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.oshsts.c
$GCC $GCCOPTS -S SB+dsb.oshsts.c && awk -f show.awk SB+dsb.oshsts.s > SB+dsb.oshsts.t && /bin/rm SB+dsb.oshsts.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.st+dmb.sy.c
$GCC $GCCOPTS -S SB+dsb.st+dmb.sy.c && awk -f show.awk SB+dsb.st+dmb.sy.s > SB+dsb.st+dmb.sy.t && /bin/rm SB+dsb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.sts.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.sts.c
$GCC $GCCOPTS -S SB+dsb.sts.c && awk -f show.awk SB+dsb.sts.s > SB+dsb.sts.t && /bin/rm SB+dsb.sts.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S SB+dsb.sy+dmb.sy.c && awk -f show.awk SB+dsb.sy+dmb.sy.s > SB+dsb.sy+dmb.sy.t && /bin/rm SB+dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.sys.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.sys.c
$GCC $GCCOPTS -S SB+dsb.sys.c && awk -f show.awk SB+dsb.sys.s > SB+dsb.sys.t && /bin/rm SB+dsb.sys.s
$GCC $GCCOPTS $LINKOPTS -o SB+isb+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+isb+dmb.sy.c
$GCC $GCCOPTS -S SB+isb+dmb.sy.c && awk -f show.awk SB+isb+dmb.sy.s > SB+isb+dmb.sy.t && /bin/rm SB+isb+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+isbs.exe affinity.o outs.o utils.o litmus_rand.o SB+isbs.c
$GCC $GCCOPTS -S SB+isbs.c && awk -f show.awk SB+isbs.s > SB+isbs.t && /bin/rm SB+isbs.s
$GCC $GCCOPTS $LINKOPTS -o SB+pos.exe affinity.o outs.o utils.o litmus_rand.o SB+pos.c
$GCC $GCCOPTS -S SB+pos.c && awk -f show.awk SB+pos.s > SB+pos.t && /bin/rm SB+pos.s
