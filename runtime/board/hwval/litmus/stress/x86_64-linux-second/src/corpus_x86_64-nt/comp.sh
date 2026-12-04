#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -fomit-frame-pointer -O2 -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o 2+2W+lfence+ponant.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+lfence+ponant.c
$GCC $GCCOPTS -S 2+2W+lfence+ponant.c && awk -f show.awk 2+2W+lfence+ponant.s > 2+2W+lfence+ponant.t && /bin/rm 2+2W+lfence+ponant.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+lfence+pontna.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+lfence+pontna.c
$GCC $GCCOPTS -S 2+2W+lfence+pontna.c && awk -f show.awk 2+2W+lfence+pontna.s > 2+2W+lfence+pontna.t && /bin/rm 2+2W+lfence+pontna.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+mfence+ponant.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+mfence+ponant.c
$GCC $GCCOPTS -S 2+2W+mfence+ponant.c && awk -f show.awk 2+2W+mfence+ponant.s > 2+2W+mfence+ponant.t && /bin/rm 2+2W+mfence+ponant.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+mfence+pontna.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+mfence+pontna.c
$GCC $GCCOPTS -S 2+2W+mfence+pontna.c && awk -f show.awk 2+2W+mfence+pontna.s > 2+2W+mfence+pontna.t && /bin/rm 2+2W+mfence+pontna.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+po+ponant.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+po+ponant.c
$GCC $GCCOPTS -S 2+2W+po+ponant.c && awk -f show.awk 2+2W+po+ponant.s > 2+2W+po+ponant.t && /bin/rm 2+2W+po+ponant.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+po+pontna.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+po+pontna.c
$GCC $GCCOPTS -S 2+2W+po+pontna.c && awk -f show.awk 2+2W+po+pontna.s > 2+2W+po+pontna.t && /bin/rm 2+2W+po+pontna.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+poaa+pontna.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+poaa+pontna.c
$GCC $GCCOPTS -S 2+2W+poaa+pontna.c && awk -f show.awk 2+2W+poaa+pontna.s > 2+2W+poaa+pontna.t && /bin/rm 2+2W+poaa+pontna.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+poana+pontna.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+poana+pontna.c
$GCC $GCCOPTS -S 2+2W+poana+pontna.c && awk -f show.awk 2+2W+poana+pontna.s > 2+2W+poana+pontna.t && /bin/rm 2+2W+poana+pontna.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ponaa+ponant.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ponaa+ponant.c
$GCC $GCCOPTS -S 2+2W+ponaa+ponant.c && awk -f show.awk 2+2W+ponaa+ponant.s > 2+2W+ponaa+ponant.t && /bin/rm 2+2W+ponaa+ponant.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ponaa+pontna.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ponaa+pontna.c
$GCC $GCCOPTS -S 2+2W+ponaa+pontna.c && awk -f show.awk 2+2W+ponaa+pontna.s > 2+2W+ponaa+pontna.t && /bin/rm 2+2W+ponaa+pontna.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ponant+poaa.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ponant+poaa.c
$GCC $GCCOPTS -S 2+2W+ponant+poaa.c && awk -f show.awk 2+2W+ponant+poaa.s > 2+2W+ponant+poaa.t && /bin/rm 2+2W+ponant+poaa.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ponant+poana.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ponant+poana.c
$GCC $GCCOPTS -S 2+2W+ponant+poana.c && awk -f show.awk 2+2W+ponant+poana.s > 2+2W+ponant+poana.t && /bin/rm 2+2W+ponant+poana.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ponant+pontna.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ponant+pontna.c
$GCC $GCCOPTS -S 2+2W+ponant+pontna.c && awk -f show.awk 2+2W+ponant+pontna.s > 2+2W+ponant+pontna.t && /bin/rm 2+2W+ponant+pontna.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ponants.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ponants.c
$GCC $GCCOPTS -S 2+2W+ponants.c && awk -f show.awk 2+2W+ponants.s > 2+2W+ponants.t && /bin/rm 2+2W+ponants.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+pontnas.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+pontnas.c
$GCC $GCCOPTS -S 2+2W+pontnas.c && awk -f show.awk 2+2W+pontnas.s > 2+2W+pontnas.t && /bin/rm 2+2W+pontnas.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+sfence+ponant.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+sfence+ponant.c
$GCC $GCCOPTS -S 2+2W+sfence+ponant.c && awk -f show.awk 2+2W+sfence+ponant.s > 2+2W+sfence+ponant.t && /bin/rm 2+2W+sfence+ponant.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+sfence+pontna.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+sfence+pontna.c
$GCC $GCCOPTS -S 2+2W+sfence+pontna.c && awk -f show.awk 2+2W+sfence+pontna.s > 2+2W+sfence+pontna.t && /bin/rm 2+2W+sfence+pontna.s
$GCC $GCCOPTS $LINKOPTS -o LB+lfence+ponant.exe affinity.o outs.o utils.o litmus_rand.o LB+lfence+ponant.c
$GCC $GCCOPTS -S LB+lfence+ponant.c && awk -f show.awk LB+lfence+ponant.s > LB+lfence+ponant.t && /bin/rm LB+lfence+ponant.s
$GCC $GCCOPTS $LINKOPTS -o LB+mfence+ponant.exe affinity.o outs.o utils.o litmus_rand.o LB+mfence+ponant.c
$GCC $GCCOPTS -S LB+mfence+ponant.c && awk -f show.awk LB+mfence+ponant.s > LB+mfence+ponant.t && /bin/rm LB+mfence+ponant.s
$GCC $GCCOPTS $LINKOPTS -o LB+po+ponant.exe affinity.o outs.o utils.o litmus_rand.o LB+po+ponant.c
$GCC $GCCOPTS -S LB+po+ponant.c && awk -f show.awk LB+po+ponant.s > LB+po+ponant.t && /bin/rm LB+po+ponant.s
$GCC $GCCOPTS $LINKOPTS -o LB+ponaa+ponant.exe affinity.o outs.o utils.o litmus_rand.o LB+ponaa+ponant.c
$GCC $GCCOPTS -S LB+ponaa+ponant.c && awk -f show.awk LB+ponaa+ponant.s > LB+ponaa+ponant.t && /bin/rm LB+ponaa+ponant.s
$GCC $GCCOPTS $LINKOPTS -o LB+ponants.exe affinity.o outs.o utils.o litmus_rand.o LB+ponants.c
$GCC $GCCOPTS -S LB+ponants.c && awk -f show.awk LB+ponants.s > LB+ponants.t && /bin/rm LB+ponants.s
$GCC $GCCOPTS $LINKOPTS -o LB+sfence+ponant.exe affinity.o outs.o utils.o litmus_rand.o LB+sfence+ponant.c
$GCC $GCCOPTS -S LB+sfence+ponant.c && awk -f show.awk LB+sfence+ponant.s > LB+sfence+ponant.t && /bin/rm LB+sfence+ponant.s
$GCC $GCCOPTS $LINKOPTS -o MP+ponant+lfence.exe affinity.o outs.o utils.o litmus_rand.o MP+ponant+lfence.c
$GCC $GCCOPTS -S MP+ponant+lfence.c && awk -f show.awk MP+ponant+lfence.s > MP+ponant+lfence.t && /bin/rm MP+ponant+lfence.s
$GCC $GCCOPTS $LINKOPTS -o MP+ponant+mfence.exe affinity.o outs.o utils.o litmus_rand.o MP+ponant+mfence.c
$GCC $GCCOPTS -S MP+ponant+mfence.c && awk -f show.awk MP+ponant+mfence.s > MP+ponant+mfence.t && /bin/rm MP+ponant+mfence.s
$GCC $GCCOPTS $LINKOPTS -o MP+ponant+po.exe affinity.o outs.o utils.o litmus_rand.o MP+ponant+po.c
$GCC $GCCOPTS -S MP+ponant+po.c && awk -f show.awk MP+ponant+po.s > MP+ponant+po.t && /bin/rm MP+ponant+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+ponant+sfence.exe affinity.o outs.o utils.o litmus_rand.o MP+ponant+sfence.c
$GCC $GCCOPTS -S MP+ponant+sfence.c && awk -f show.awk MP+ponant+sfence.s > MP+ponant+sfence.t && /bin/rm MP+ponant+sfence.s
$GCC $GCCOPTS $LINKOPTS -o MP+pontna+lfence.exe affinity.o outs.o utils.o litmus_rand.o MP+pontna+lfence.c
$GCC $GCCOPTS -S MP+pontna+lfence.c && awk -f show.awk MP+pontna+lfence.s > MP+pontna+lfence.t && /bin/rm MP+pontna+lfence.s
$GCC $GCCOPTS $LINKOPTS -o MP+pontna+mfence.exe affinity.o outs.o utils.o litmus_rand.o MP+pontna+mfence.c
$GCC $GCCOPTS -S MP+pontna+mfence.c && awk -f show.awk MP+pontna+mfence.s > MP+pontna+mfence.t && /bin/rm MP+pontna+mfence.s
$GCC $GCCOPTS $LINKOPTS -o MP+pontna+po.exe affinity.o outs.o utils.o litmus_rand.o MP+pontna+po.c
$GCC $GCCOPTS -S MP+pontna+po.c && awk -f show.awk MP+pontna+po.s > MP+pontna+po.t && /bin/rm MP+pontna+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+pontna+sfence.exe affinity.o outs.o utils.o litmus_rand.o MP+pontna+sfence.c
$GCC $GCCOPTS -S MP+pontna+sfence.c && awk -f show.awk MP+pontna+sfence.s > MP+pontna+sfence.t && /bin/rm MP+pontna+sfence.s
$GCC $GCCOPTS $LINKOPTS -o MP-xchg+ponant+rmw-lfence.exe affinity.o outs.o utils.o litmus_rand.o MP-xchg+ponant+rmw-lfence.c
$GCC $GCCOPTS -S MP-xchg+ponant+rmw-lfence.c && awk -f show.awk MP-xchg+ponant+rmw-lfence.s > MP-xchg+ponant+rmw-lfence.t && /bin/rm MP-xchg+ponant+rmw-lfence.s
$GCC $GCCOPTS $LINKOPTS -o MP-xchg+ponant+rmw-mfence.exe affinity.o outs.o utils.o litmus_rand.o MP-xchg+ponant+rmw-mfence.c
$GCC $GCCOPTS -S MP-xchg+ponant+rmw-mfence.c && awk -f show.awk MP-xchg+ponant+rmw-mfence.s > MP-xchg+ponant+rmw-mfence.t && /bin/rm MP-xchg+ponant+rmw-mfence.s
$GCC $GCCOPTS $LINKOPTS -o MP-xchg+ponant+rmw-po.exe affinity.o outs.o utils.o litmus_rand.o MP-xchg+ponant+rmw-po.c
$GCC $GCCOPTS -S MP-xchg+ponant+rmw-po.c && awk -f show.awk MP-xchg+ponant+rmw-po.s > MP-xchg+ponant+rmw-po.t && /bin/rm MP-xchg+ponant+rmw-po.s
$GCC $GCCOPTS $LINKOPTS -o MP-xchg+ponant+rmw-sfence.exe affinity.o outs.o utils.o litmus_rand.o MP-xchg+ponant+rmw-sfence.c
$GCC $GCCOPTS -S MP-xchg+ponant+rmw-sfence.c && awk -f show.awk MP-xchg+ponant+rmw-sfence.s > MP-xchg+ponant+rmw-sfence.t && /bin/rm MP-xchg+ponant+rmw-sfence.s
$GCC $GCCOPTS $LINKOPTS -o MP-xchg+ponant+rmwnaa-poana.exe affinity.o outs.o utils.o litmus_rand.o MP-xchg+ponant+rmwnaa-poana.c
$GCC $GCCOPTS -S MP-xchg+ponant+rmwnaa-poana.c && awk -f show.awk MP-xchg+ponant+rmwnaa-poana.s > MP-xchg+ponant+rmwnaa-poana.t && /bin/rm MP-xchg+ponant+rmwnaa-poana.s
$GCC $GCCOPTS $LINKOPTS -o MP-xchg+ponant+rmwnant-pontna.exe affinity.o outs.o utils.o litmus_rand.o MP-xchg+ponant+rmwnant-pontna.c
$GCC $GCCOPTS -S MP-xchg+ponant+rmwnant-pontna.c && awk -f show.awk MP-xchg+ponant+rmwnant-pontna.s > MP-xchg+ponant+rmwnant-pontna.t && /bin/rm MP-xchg+ponant+rmwnant-pontna.s
$GCC $GCCOPTS $LINKOPTS -o MP-xchg+pontna+rmw-lfence.exe affinity.o outs.o utils.o litmus_rand.o MP-xchg+pontna+rmw-lfence.c
$GCC $GCCOPTS -S MP-xchg+pontna+rmw-lfence.c && awk -f show.awk MP-xchg+pontna+rmw-lfence.s > MP-xchg+pontna+rmw-lfence.t && /bin/rm MP-xchg+pontna+rmw-lfence.s
$GCC $GCCOPTS $LINKOPTS -o MP-xchg+pontna+rmw-mfence.exe affinity.o outs.o utils.o litmus_rand.o MP-xchg+pontna+rmw-mfence.c
$GCC $GCCOPTS -S MP-xchg+pontna+rmw-mfence.c && awk -f show.awk MP-xchg+pontna+rmw-mfence.s > MP-xchg+pontna+rmw-mfence.t && /bin/rm MP-xchg+pontna+rmw-mfence.s
$GCC $GCCOPTS $LINKOPTS -o MP-xchg+pontna+rmw-po.exe affinity.o outs.o utils.o litmus_rand.o MP-xchg+pontna+rmw-po.c
$GCC $GCCOPTS -S MP-xchg+pontna+rmw-po.c && awk -f show.awk MP-xchg+pontna+rmw-po.s > MP-xchg+pontna+rmw-po.t && /bin/rm MP-xchg+pontna+rmw-po.s
$GCC $GCCOPTS $LINKOPTS -o MP-xchg+pontna+rmw-sfence.exe affinity.o outs.o utils.o litmus_rand.o MP-xchg+pontna+rmw-sfence.c
$GCC $GCCOPTS -S MP-xchg+pontna+rmw-sfence.c && awk -f show.awk MP-xchg+pontna+rmw-sfence.s > MP-xchg+pontna+rmw-sfence.t && /bin/rm MP-xchg+pontna+rmw-sfence.s
$GCC $GCCOPTS $LINKOPTS -o MP-xchg+pontna+rmwnaa-poana.exe affinity.o outs.o utils.o litmus_rand.o MP-xchg+pontna+rmwnaa-poana.c
$GCC $GCCOPTS -S MP-xchg+pontna+rmwnaa-poana.c && awk -f show.awk MP-xchg+pontna+rmwnaa-poana.s > MP-xchg+pontna+rmwnaa-poana.t && /bin/rm MP-xchg+pontna+rmwnaa-poana.s
$GCC $GCCOPTS $LINKOPTS -o MP-xchg+pontna+rmwnant-pontna.exe affinity.o outs.o utils.o litmus_rand.o MP-xchg+pontna+rmwnant-pontna.c
$GCC $GCCOPTS -S MP-xchg+pontna+rmwnant-pontna.c && awk -f show.awk MP-xchg+pontna+rmwnant-pontna.s > MP-xchg+pontna+rmwnant-pontna.t && /bin/rm MP-xchg+pontna+rmwnant-pontna.s
$GCC $GCCOPTS $LINKOPTS -o R+lfence+pontna.exe affinity.o outs.o utils.o litmus_rand.o R+lfence+pontna.c
$GCC $GCCOPTS -S R+lfence+pontna.c && awk -f show.awk R+lfence+pontna.s > R+lfence+pontna.t && /bin/rm R+lfence+pontna.s
$GCC $GCCOPTS $LINKOPTS -o R+mfence+pontna.exe affinity.o outs.o utils.o litmus_rand.o R+mfence+pontna.c
$GCC $GCCOPTS -S R+mfence+pontna.c && awk -f show.awk R+mfence+pontna.s > R+mfence+pontna.t && /bin/rm R+mfence+pontna.s
$GCC $GCCOPTS $LINKOPTS -o R+po+pontna.exe affinity.o outs.o utils.o litmus_rand.o R+po+pontna.c
$GCC $GCCOPTS -S R+po+pontna.c && awk -f show.awk R+po+pontna.s > R+po+pontna.t && /bin/rm R+po+pontna.s
$GCC $GCCOPTS $LINKOPTS -o R+poaa+pontna.exe affinity.o outs.o utils.o litmus_rand.o R+poaa+pontna.c
$GCC $GCCOPTS -S R+poaa+pontna.c && awk -f show.awk R+poaa+pontna.s > R+poaa+pontna.t && /bin/rm R+poaa+pontna.s
$GCC $GCCOPTS $LINKOPTS -o R+poana+pontna.exe affinity.o outs.o utils.o litmus_rand.o R+poana+pontna.c
$GCC $GCCOPTS -S R+poana+pontna.c && awk -f show.awk R+poana+pontna.s > R+poana+pontna.t && /bin/rm R+poana+pontna.s
$GCC $GCCOPTS $LINKOPTS -o R+ponaa+pontna.exe affinity.o outs.o utils.o litmus_rand.o R+ponaa+pontna.c
$GCC $GCCOPTS -S R+ponaa+pontna.c && awk -f show.awk R+ponaa+pontna.s > R+ponaa+pontna.t && /bin/rm R+ponaa+pontna.s
$GCC $GCCOPTS $LINKOPTS -o R+ponant+lfence.exe affinity.o outs.o utils.o litmus_rand.o R+ponant+lfence.c
$GCC $GCCOPTS -S R+ponant+lfence.c && awk -f show.awk R+ponant+lfence.s > R+ponant+lfence.t && /bin/rm R+ponant+lfence.s
$GCC $GCCOPTS $LINKOPTS -o R+ponant+mfence.exe affinity.o outs.o utils.o litmus_rand.o R+ponant+mfence.c
$GCC $GCCOPTS -S R+ponant+mfence.c && awk -f show.awk R+ponant+mfence.s > R+ponant+mfence.t && /bin/rm R+ponant+mfence.s
$GCC $GCCOPTS $LINKOPTS -o R+ponant+po.exe affinity.o outs.o utils.o litmus_rand.o R+ponant+po.c
$GCC $GCCOPTS -S R+ponant+po.c && awk -f show.awk R+ponant+po.s > R+ponant+po.t && /bin/rm R+ponant+po.s
$GCC $GCCOPTS $LINKOPTS -o R+ponant+poana.exe affinity.o outs.o utils.o litmus_rand.o R+ponant+poana.c
$GCC $GCCOPTS -S R+ponant+poana.c && awk -f show.awk R+ponant+poana.s > R+ponant+poana.t && /bin/rm R+ponant+poana.s
$GCC $GCCOPTS $LINKOPTS -o R+ponant+pontna.exe affinity.o outs.o utils.o litmus_rand.o R+ponant+pontna.c
$GCC $GCCOPTS -S R+ponant+pontna.c && awk -f show.awk R+ponant+pontna.s > R+ponant+pontna.t && /bin/rm R+ponant+pontna.s
$GCC $GCCOPTS $LINKOPTS -o R+ponant+sfence.exe affinity.o outs.o utils.o litmus_rand.o R+ponant+sfence.c
$GCC $GCCOPTS -S R+ponant+sfence.c && awk -f show.awk R+ponant+sfence.s > R+ponant+sfence.t && /bin/rm R+ponant+sfence.s
$GCC $GCCOPTS $LINKOPTS -o R+pontna+lfence.exe affinity.o outs.o utils.o litmus_rand.o R+pontna+lfence.c
$GCC $GCCOPTS -S R+pontna+lfence.c && awk -f show.awk R+pontna+lfence.s > R+pontna+lfence.t && /bin/rm R+pontna+lfence.s
$GCC $GCCOPTS $LINKOPTS -o R+pontna+mfence.exe affinity.o outs.o utils.o litmus_rand.o R+pontna+mfence.c
$GCC $GCCOPTS -S R+pontna+mfence.c && awk -f show.awk R+pontna+mfence.s > R+pontna+mfence.t && /bin/rm R+pontna+mfence.s
$GCC $GCCOPTS $LINKOPTS -o R+pontna+po.exe affinity.o outs.o utils.o litmus_rand.o R+pontna+po.c
$GCC $GCCOPTS -S R+pontna+po.c && awk -f show.awk R+pontna+po.s > R+pontna+po.t && /bin/rm R+pontna+po.s
$GCC $GCCOPTS $LINKOPTS -o R+pontna+poana.exe affinity.o outs.o utils.o litmus_rand.o R+pontna+poana.c
$GCC $GCCOPTS -S R+pontna+poana.c && awk -f show.awk R+pontna+poana.s > R+pontna+poana.t && /bin/rm R+pontna+poana.s
$GCC $GCCOPTS $LINKOPTS -o R+pontna+sfence.exe affinity.o outs.o utils.o litmus_rand.o R+pontna+sfence.c
$GCC $GCCOPTS -S R+pontna+sfence.c && awk -f show.awk R+pontna+sfence.s > R+pontna+sfence.t && /bin/rm R+pontna+sfence.s
$GCC $GCCOPTS $LINKOPTS -o R+pontnas.exe affinity.o outs.o utils.o litmus_rand.o R+pontnas.c
$GCC $GCCOPTS -S R+pontnas.c && awk -f show.awk R+pontnas.s > R+pontnas.t && /bin/rm R+pontnas.s
$GCC $GCCOPTS $LINKOPTS -o R+sfence+pontna.exe affinity.o outs.o utils.o litmus_rand.o R+sfence+pontna.c
$GCC $GCCOPTS -S R+sfence+pontna.c && awk -f show.awk R+sfence+pontna.s > R+sfence+pontna.t && /bin/rm R+sfence+pontna.s
$GCC $GCCOPTS $LINKOPTS -o RWC+lfence+pontna.exe affinity.o outs.o utils.o litmus_rand.o RWC+lfence+pontna.c
$GCC $GCCOPTS -S RWC+lfence+pontna.c && awk -f show.awk RWC+lfence+pontna.s > RWC+lfence+pontna.t && /bin/rm RWC+lfence+pontna.s
$GCC $GCCOPTS $LINKOPTS -o RWC+mfence+pontna.exe affinity.o outs.o utils.o litmus_rand.o RWC+mfence+pontna.c
$GCC $GCCOPTS -S RWC+mfence+pontna.c && awk -f show.awk RWC+mfence+pontna.s > RWC+mfence+pontna.t && /bin/rm RWC+mfence+pontna.s
$GCC $GCCOPTS $LINKOPTS -o RWC+po+pontna.exe affinity.o outs.o utils.o litmus_rand.o RWC+po+pontna.c
$GCC $GCCOPTS -S RWC+po+pontna.c && awk -f show.awk RWC+po+pontna.s > RWC+po+pontna.t && /bin/rm RWC+po+pontna.s
$GCC $GCCOPTS $LINKOPTS -o RWC+sfence+pontna.exe affinity.o outs.o utils.o litmus_rand.o RWC+sfence+pontna.c
$GCC $GCCOPTS -S RWC+sfence+pontna.c && awk -f show.awk RWC+sfence+pontna.s > RWC+sfence+pontna.t && /bin/rm RWC+sfence+pontna.s
$GCC $GCCOPTS $LINKOPTS -o S+lfence+ponant.exe affinity.o outs.o utils.o litmus_rand.o S+lfence+ponant.c
$GCC $GCCOPTS -S S+lfence+ponant.c && awk -f show.awk S+lfence+ponant.s > S+lfence+ponant.t && /bin/rm S+lfence+ponant.s
$GCC $GCCOPTS $LINKOPTS -o S+mfence+ponant.exe affinity.o outs.o utils.o litmus_rand.o S+mfence+ponant.c
$GCC $GCCOPTS -S S+mfence+ponant.c && awk -f show.awk S+mfence+ponant.s > S+mfence+ponant.t && /bin/rm S+mfence+ponant.s
$GCC $GCCOPTS $LINKOPTS -o S+po+ponant.exe affinity.o outs.o utils.o litmus_rand.o S+po+ponant.c
$GCC $GCCOPTS -S S+po+ponant.c && awk -f show.awk S+po+ponant.s > S+po+ponant.t && /bin/rm S+po+ponant.s
$GCC $GCCOPTS $LINKOPTS -o S+poaa+ponant.exe affinity.o outs.o utils.o litmus_rand.o S+poaa+ponant.c
$GCC $GCCOPTS -S S+poaa+ponant.c && awk -f show.awk S+poaa+ponant.s > S+poaa+ponant.t && /bin/rm S+poaa+ponant.s
$GCC $GCCOPTS $LINKOPTS -o S+poana+ponant.exe affinity.o outs.o utils.o litmus_rand.o S+poana+ponant.c
$GCC $GCCOPTS -S S+poana+ponant.c && awk -f show.awk S+poana+ponant.s > S+poana+ponant.t && /bin/rm S+poana+ponant.s
$GCC $GCCOPTS $LINKOPTS -o S+ponaa+ponant.exe affinity.o outs.o utils.o litmus_rand.o S+ponaa+ponant.c
$GCC $GCCOPTS -S S+ponaa+ponant.c && awk -f show.awk S+ponaa+ponant.s > S+ponaa+ponant.t && /bin/rm S+ponaa+ponant.s
$GCC $GCCOPTS $LINKOPTS -o S+ponant+lfence.exe affinity.o outs.o utils.o litmus_rand.o S+ponant+lfence.c
$GCC $GCCOPTS -S S+ponant+lfence.c && awk -f show.awk S+ponant+lfence.s > S+ponant+lfence.t && /bin/rm S+ponant+lfence.s
$GCC $GCCOPTS $LINKOPTS -o S+ponant+mfence.exe affinity.o outs.o utils.o litmus_rand.o S+ponant+mfence.c
$GCC $GCCOPTS -S S+ponant+mfence.c && awk -f show.awk S+ponant+mfence.s > S+ponant+mfence.t && /bin/rm S+ponant+mfence.s
$GCC $GCCOPTS $LINKOPTS -o S+ponant+po.exe affinity.o outs.o utils.o litmus_rand.o S+ponant+po.c
$GCC $GCCOPTS -S S+ponant+po.c && awk -f show.awk S+ponant+po.s > S+ponant+po.t && /bin/rm S+ponant+po.s
$GCC $GCCOPTS $LINKOPTS -o S+ponant+ponaa.exe affinity.o outs.o utils.o litmus_rand.o S+ponant+ponaa.c
$GCC $GCCOPTS -S S+ponant+ponaa.c && awk -f show.awk S+ponant+ponaa.s > S+ponant+ponaa.t && /bin/rm S+ponant+ponaa.s
$GCC $GCCOPTS $LINKOPTS -o S+ponant+sfence.exe affinity.o outs.o utils.o litmus_rand.o S+ponant+sfence.c
$GCC $GCCOPTS -S S+ponant+sfence.c && awk -f show.awk S+ponant+sfence.s > S+ponant+sfence.t && /bin/rm S+ponant+sfence.s
$GCC $GCCOPTS $LINKOPTS -o S+ponants.exe affinity.o outs.o utils.o litmus_rand.o S+ponants.c
$GCC $GCCOPTS -S S+ponants.c && awk -f show.awk S+ponants.s > S+ponants.t && /bin/rm S+ponants.s
$GCC $GCCOPTS $LINKOPTS -o S+pontna+lfence.exe affinity.o outs.o utils.o litmus_rand.o S+pontna+lfence.c
$GCC $GCCOPTS -S S+pontna+lfence.c && awk -f show.awk S+pontna+lfence.s > S+pontna+lfence.t && /bin/rm S+pontna+lfence.s
$GCC $GCCOPTS $LINKOPTS -o S+pontna+mfence.exe affinity.o outs.o utils.o litmus_rand.o S+pontna+mfence.c
$GCC $GCCOPTS -S S+pontna+mfence.c && awk -f show.awk S+pontna+mfence.s > S+pontna+mfence.t && /bin/rm S+pontna+mfence.s
$GCC $GCCOPTS $LINKOPTS -o S+pontna+po.exe affinity.o outs.o utils.o litmus_rand.o S+pontna+po.c
$GCC $GCCOPTS -S S+pontna+po.c && awk -f show.awk S+pontna+po.s > S+pontna+po.t && /bin/rm S+pontna+po.s
$GCC $GCCOPTS $LINKOPTS -o S+pontna+ponaa.exe affinity.o outs.o utils.o litmus_rand.o S+pontna+ponaa.c
$GCC $GCCOPTS -S S+pontna+ponaa.c && awk -f show.awk S+pontna+ponaa.s > S+pontna+ponaa.t && /bin/rm S+pontna+ponaa.s
$GCC $GCCOPTS $LINKOPTS -o S+pontna+ponant.exe affinity.o outs.o utils.o litmus_rand.o S+pontna+ponant.c
$GCC $GCCOPTS -S S+pontna+ponant.c && awk -f show.awk S+pontna+ponant.s > S+pontna+ponant.t && /bin/rm S+pontna+ponant.s
$GCC $GCCOPTS $LINKOPTS -o S+pontna+sfence.exe affinity.o outs.o utils.o litmus_rand.o S+pontna+sfence.c
$GCC $GCCOPTS -S S+pontna+sfence.c && awk -f show.awk S+pontna+sfence.s > S+pontna+sfence.t && /bin/rm S+pontna+sfence.s
$GCC $GCCOPTS $LINKOPTS -o S+sfence+ponant.exe affinity.o outs.o utils.o litmus_rand.o S+sfence+ponant.c
$GCC $GCCOPTS -S S+sfence+ponant.c && awk -f show.awk S+sfence+ponant.s > S+sfence+ponant.t && /bin/rm S+sfence+ponant.s
$GCC $GCCOPTS $LINKOPTS -o SB+lfence+pontna.exe affinity.o outs.o utils.o litmus_rand.o SB+lfence+pontna.c
$GCC $GCCOPTS -S SB+lfence+pontna.c && awk -f show.awk SB+lfence+pontna.s > SB+lfence+pontna.t && /bin/rm SB+lfence+pontna.s
$GCC $GCCOPTS $LINKOPTS -o SB+mfence+pontna.exe affinity.o outs.o utils.o litmus_rand.o SB+mfence+pontna.c
$GCC $GCCOPTS -S SB+mfence+pontna.c && awk -f show.awk SB+mfence+pontna.s > SB+mfence+pontna.t && /bin/rm SB+mfence+pontna.s
$GCC $GCCOPTS $LINKOPTS -o SB+po+pontna.exe affinity.o outs.o utils.o litmus_rand.o SB+po+pontna.c
$GCC $GCCOPTS -S SB+po+pontna.c && awk -f show.awk SB+po+pontna.s > SB+po+pontna.t && /bin/rm SB+po+pontna.s
$GCC $GCCOPTS $LINKOPTS -o SB+poana+pontna.exe affinity.o outs.o utils.o litmus_rand.o SB+poana+pontna.c
$GCC $GCCOPTS -S SB+poana+pontna.c && awk -f show.awk SB+poana+pontna.s > SB+poana+pontna.t && /bin/rm SB+poana+pontna.s
$GCC $GCCOPTS $LINKOPTS -o SB+pontnas.exe affinity.o outs.o utils.o litmus_rand.o SB+pontnas.c
$GCC $GCCOPTS -S SB+pontnas.c && awk -f show.awk SB+pontnas.s > SB+pontnas.t && /bin/rm SB+pontnas.s
$GCC $GCCOPTS $LINKOPTS -o SB+sfence+pontna.exe affinity.o outs.o utils.o litmus_rand.o SB+sfence+pontna.c
$GCC $GCCOPTS -S SB+sfence+pontna.c && awk -f show.awk SB+sfence+pontna.s > SB+sfence+pontna.t && /bin/rm SB+sfence+pontna.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ponant+lfence.exe affinity.o outs.o utils.o litmus_rand.o WRC+ponant+lfence.c
$GCC $GCCOPTS -S WRC+ponant+lfence.c && awk -f show.awk WRC+ponant+lfence.s > WRC+ponant+lfence.t && /bin/rm WRC+ponant+lfence.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ponant+mfence.exe affinity.o outs.o utils.o litmus_rand.o WRC+ponant+mfence.c
$GCC $GCCOPTS -S WRC+ponant+mfence.c && awk -f show.awk WRC+ponant+mfence.s > WRC+ponant+mfence.t && /bin/rm WRC+ponant+mfence.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ponant+po.exe affinity.o outs.o utils.o litmus_rand.o WRC+ponant+po.c
$GCC $GCCOPTS -S WRC+ponant+po.c && awk -f show.awk WRC+ponant+po.s > WRC+ponant+po.t && /bin/rm WRC+ponant+po.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ponant+sfence.exe affinity.o outs.o utils.o litmus_rand.o WRC+ponant+sfence.c
$GCC $GCCOPTS -S WRC+ponant+sfence.c && awk -f show.awk WRC+ponant+sfence.s > WRC+ponant+sfence.t && /bin/rm WRC+ponant+sfence.s
