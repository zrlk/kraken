#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o 2+2W+cas.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+cas.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+cas.zr-dmb.ld+dmb.sy.c && awk -f show.awk 2+2W+cas.zr-dmb.ld+dmb.sy.s > 2+2W+cas.zr-dmb.ld+dmb.sy.t && /bin/rm 2+2W+cas.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+cas.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+cas.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+cas.zr-dmb.sy+dmb.sy.c && awk -f show.awk 2+2W+cas.zr-dmb.sy+dmb.sy.s > 2+2W+cas.zr-dmb.sy+dmb.sy.t && /bin/rm 2+2W+cas.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+cas.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+cas.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+cas.zr-dsb.ld+dmb.sy.c && awk -f show.awk 2+2W+cas.zr-dsb.ld+dmb.sy.s > 2+2W+cas.zr-dsb.ld+dmb.sy.t && /bin/rm 2+2W+cas.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+cas.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+cas.zr-po+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+cas.zr-po+dmb.sy.c && awk -f show.awk 2+2W+cas.zr-po+dmb.sy.s > 2+2W+cas.zr-po+dmb.sy.t && /bin/rm 2+2W+cas.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+casa.reg-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+casa.reg-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+casa.reg-dmb.ld+dmb.sy.c && awk -f show.awk 2+2W+casa.reg-dmb.ld+dmb.sy.s > 2+2W+casa.reg-dmb.ld+dmb.sy.t && /bin/rm 2+2W+casa.reg-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+casa.reg-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+casa.reg-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+casa.reg-dmb.sy+dmb.sy.c && awk -f show.awk 2+2W+casa.reg-dmb.sy+dmb.sy.s > 2+2W+casa.reg-dmb.sy+dmb.sy.t && /bin/rm 2+2W+casa.reg-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+casa.reg-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+casa.reg-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+casa.reg-dsb.ld+dmb.sy.c && awk -f show.awk 2+2W+casa.reg-dsb.ld+dmb.sy.s > 2+2W+casa.reg-dsb.ld+dmb.sy.t && /bin/rm 2+2W+casa.reg-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+casa.reg-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+casa.reg-po+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+casa.reg-po+dmb.sy.c && awk -f show.awk 2+2W+casa.reg-po+dmb.sy.s > 2+2W+casa.reg-po+dmb.sy.t && /bin/rm 2+2W+casa.reg-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+casa.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+casa.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+casa.zr-dmb.ld+dmb.sy.c && awk -f show.awk 2+2W+casa.zr-dmb.ld+dmb.sy.s > 2+2W+casa.zr-dmb.ld+dmb.sy.t && /bin/rm 2+2W+casa.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+casa.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+casa.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+casa.zr-dmb.sy+dmb.sy.c && awk -f show.awk 2+2W+casa.zr-dmb.sy+dmb.sy.s > 2+2W+casa.zr-dmb.sy+dmb.sy.t && /bin/rm 2+2W+casa.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+casa.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+casa.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+casa.zr-dsb.ld+dmb.sy.c && awk -f show.awk 2+2W+casa.zr-dsb.ld+dmb.sy.s > 2+2W+casa.zr-dsb.ld+dmb.sy.t && /bin/rm 2+2W+casa.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+casa.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+casa.zr-po+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+casa.zr-po+dmb.sy.c && awk -f show.awk 2+2W+casa.zr-po+dmb.sy.s > 2+2W+casa.zr-po+dmb.sy.t && /bin/rm 2+2W+casa.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sy+dmb.sy-amo.stadd.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sy+dmb.sy-amo.stadd.c
$GCC $GCCOPTS -S 2+2W+dmb.sy+dmb.sy-amo.stadd.c && awk -f show.awk 2+2W+dmb.sy+dmb.sy-amo.stadd.s > 2+2W+dmb.sy+dmb.sy-amo.stadd.t && /bin/rm 2+2W+dmb.sy+dmb.sy-amo.stadd.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sy+dmb.sy-amo.stclr.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sy+dmb.sy-amo.stclr.c
$GCC $GCCOPTS -S 2+2W+dmb.sy+dmb.sy-amo.stclr.c && awk -f show.awk 2+2W+dmb.sy+dmb.sy-amo.stclr.s > 2+2W+dmb.sy+dmb.sy-amo.stclr.t && /bin/rm 2+2W+dmb.sy+dmb.sy-amo.stclr.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sy+dmb.sy-amo.steor.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sy+dmb.sy-amo.steor.c
$GCC $GCCOPTS -S 2+2W+dmb.sy+dmb.sy-amo.steor.c && awk -f show.awk 2+2W+dmb.sy+dmb.sy-amo.steor.s > 2+2W+dmb.sy+dmb.sy-amo.steor.t && /bin/rm 2+2W+dmb.sy+dmb.sy-amo.steor.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sy+dmb.sy-amo.stset.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sy+dmb.sy-amo.stset.c
$GCC $GCCOPTS -S 2+2W+dmb.sy+dmb.sy-amo.stset.c && awk -f show.awk 2+2W+dmb.sy+dmb.sy-amo.stset.s > 2+2W+dmb.sy+dmb.sy-amo.stset.t && /bin/rm 2+2W+dmb.sy+dmb.sy-amo.stset.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ldadd.reg-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ldadd.reg-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+ldadd.reg-dmb.ld+dmb.sy.c && awk -f show.awk 2+2W+ldadd.reg-dmb.ld+dmb.sy.s > 2+2W+ldadd.reg-dmb.ld+dmb.sy.t && /bin/rm 2+2W+ldadd.reg-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ldadd.reg-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ldadd.reg-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+ldadd.reg-dmb.sy+dmb.sy.c && awk -f show.awk 2+2W+ldadd.reg-dmb.sy+dmb.sy.s > 2+2W+ldadd.reg-dmb.sy+dmb.sy.t && /bin/rm 2+2W+ldadd.reg-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ldadd.reg-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ldadd.reg-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+ldadd.reg-dsb.ld+dmb.sy.c && awk -f show.awk 2+2W+ldadd.reg-dsb.ld+dmb.sy.s > 2+2W+ldadd.reg-dsb.ld+dmb.sy.t && /bin/rm 2+2W+ldadd.reg-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ldadd.reg-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ldadd.reg-po+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+ldadd.reg-po+dmb.sy.c && awk -f show.awk 2+2W+ldadd.reg-po+dmb.sy.s > 2+2W+ldadd.reg-po+dmb.sy.t && /bin/rm 2+2W+ldadd.reg-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ldadd.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ldadd.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+ldadd.zr-dmb.ld+dmb.sy.c && awk -f show.awk 2+2W+ldadd.zr-dmb.ld+dmb.sy.s > 2+2W+ldadd.zr-dmb.ld+dmb.sy.t && /bin/rm 2+2W+ldadd.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ldadd.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ldadd.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+ldadd.zr-dmb.sy+dmb.sy.c && awk -f show.awk 2+2W+ldadd.zr-dmb.sy+dmb.sy.s > 2+2W+ldadd.zr-dmb.sy+dmb.sy.t && /bin/rm 2+2W+ldadd.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ldadd.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ldadd.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+ldadd.zr-dsb.ld+dmb.sy.c && awk -f show.awk 2+2W+ldadd.zr-dsb.ld+dmb.sy.s > 2+2W+ldadd.zr-dsb.ld+dmb.sy.t && /bin/rm 2+2W+ldadd.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ldadd.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ldadd.zr-po+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+ldadd.zr-po+dmb.sy.c && awk -f show.awk 2+2W+ldadd.zr-po+dmb.sy.s > 2+2W+ldadd.zr-po+dmb.sy.t && /bin/rm 2+2W+ldadd.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ldadda.reg-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ldadda.reg-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+ldadda.reg-dmb.ld+dmb.sy.c && awk -f show.awk 2+2W+ldadda.reg-dmb.ld+dmb.sy.s > 2+2W+ldadda.reg-dmb.ld+dmb.sy.t && /bin/rm 2+2W+ldadda.reg-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ldadda.reg-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ldadda.reg-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+ldadda.reg-dmb.sy+dmb.sy.c && awk -f show.awk 2+2W+ldadda.reg-dmb.sy+dmb.sy.s > 2+2W+ldadda.reg-dmb.sy+dmb.sy.t && /bin/rm 2+2W+ldadda.reg-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ldadda.reg-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ldadda.reg-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+ldadda.reg-dsb.ld+dmb.sy.c && awk -f show.awk 2+2W+ldadda.reg-dsb.ld+dmb.sy.s > 2+2W+ldadda.reg-dsb.ld+dmb.sy.t && /bin/rm 2+2W+ldadda.reg-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ldadda.reg-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ldadda.reg-po+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+ldadda.reg-po+dmb.sy.c && awk -f show.awk 2+2W+ldadda.reg-po+dmb.sy.s > 2+2W+ldadda.reg-po+dmb.sy.t && /bin/rm 2+2W+ldadda.reg-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ldadda.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ldadda.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+ldadda.zr-dmb.ld+dmb.sy.c && awk -f show.awk 2+2W+ldadda.zr-dmb.ld+dmb.sy.s > 2+2W+ldadda.zr-dmb.ld+dmb.sy.t && /bin/rm 2+2W+ldadda.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ldadda.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ldadda.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+ldadda.zr-dmb.sy+dmb.sy.c && awk -f show.awk 2+2W+ldadda.zr-dmb.sy+dmb.sy.s > 2+2W+ldadda.zr-dmb.sy+dmb.sy.t && /bin/rm 2+2W+ldadda.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ldadda.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ldadda.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+ldadda.zr-dsb.ld+dmb.sy.c && awk -f show.awk 2+2W+ldadda.zr-dsb.ld+dmb.sy.s > 2+2W+ldadda.zr-dsb.ld+dmb.sy.t && /bin/rm 2+2W+ldadda.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+ldadda.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+ldadda.zr-po+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+ldadda.zr-po+dmb.sy.c && awk -f show.awk 2+2W+ldadda.zr-po+dmb.sy.s > 2+2W+ldadda.zr-po+dmb.sy.t && /bin/rm 2+2W+ldadda.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+staddl-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+staddl-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+staddl-dmb.ld+dmb.sy.c && awk -f show.awk 2+2W+staddl-dmb.ld+dmb.sy.s > 2+2W+staddl-dmb.ld+dmb.sy.t && /bin/rm 2+2W+staddl-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+staddl-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+staddl-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+staddl-dmb.sy+dmb.sy.c && awk -f show.awk 2+2W+staddl-dmb.sy+dmb.sy.s > 2+2W+staddl-dmb.sy+dmb.sy.t && /bin/rm 2+2W+staddl-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+staddl-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+staddl-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+staddl-dsb.ld+dmb.sy.c && awk -f show.awk 2+2W+staddl-dsb.ld+dmb.sy.s > 2+2W+staddl-dsb.ld+dmb.sy.t && /bin/rm 2+2W+staddl-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+staddl-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+staddl-po+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+staddl-po+dmb.sy.c && awk -f show.awk 2+2W+staddl-po+dmb.sy.s > 2+2W+staddl-po+dmb.sy.t && /bin/rm 2+2W+staddl-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+swpa.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+swpa.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+swpa.zr-dmb.ld+dmb.sy.c && awk -f show.awk 2+2W+swpa.zr-dmb.ld+dmb.sy.s > 2+2W+swpa.zr-dmb.ld+dmb.sy.t && /bin/rm 2+2W+swpa.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+swpa.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+swpa.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+swpa.zr-dmb.sy+dmb.sy.c && awk -f show.awk 2+2W+swpa.zr-dmb.sy+dmb.sy.s > 2+2W+swpa.zr-dmb.sy+dmb.sy.t && /bin/rm 2+2W+swpa.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+swpa.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+swpa.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+swpa.zr-dsb.ld+dmb.sy.c && awk -f show.awk 2+2W+swpa.zr-dsb.ld+dmb.sy.s > 2+2W+swpa.zr-dsb.ld+dmb.sy.t && /bin/rm 2+2W+swpa.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+swpa.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+swpa.zr-po+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+swpa.zr-po+dmb.sy.c && awk -f show.awk 2+2W+swpa.zr-po+dmb.sy.s > 2+2W+swpa.zr-po+dmb.sy.t && /bin/rm 2+2W+swpa.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o CAS-fail-LB+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o CAS-fail-LB+dmb.sy.c
$GCC $GCCOPTS -S CAS-fail-LB+dmb.sy.c && awk -f show.awk CAS-fail-LB+dmb.sy.s > CAS-fail-LB+dmb.sy.t && /bin/rm CAS-fail-LB+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o CAS-fail-MP+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o CAS-fail-MP+dmb.ld.c
$GCC $GCCOPTS -S CAS-fail-MP+dmb.ld.c && awk -f show.awk CAS-fail-MP+dmb.ld.s > CAS-fail-MP+dmb.ld.t && /bin/rm CAS-fail-MP+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o CAS-fail-SB+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o CAS-fail-SB+dmb.sy.c
$GCC $GCCOPTS -S CAS-fail-SB+dmb.sy.c && awk -f show.awk CAS-fail-SB+dmb.sy.s > CAS-fail-SB+dmb.sy.t && /bin/rm CAS-fail-SB+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o CAS-fail-coRR.exe affinity.o outs.o utils.o litmus_rand.o CAS-fail-coRR.c
$GCC $GCCOPTS -S CAS-fail-coRR.c && awk -f show.awk CAS-fail-coRR.s > CAS-fail-coRR.t && /bin/rm CAS-fail-coRR.s
$GCC $GCCOPTS $LINKOPTS -o CASA-reg-MP.exe affinity.o outs.o utils.o litmus_rand.o CASA-reg-MP.c
$GCC $GCCOPTS -S CASA-reg-MP.c && awk -f show.awk CASA-reg-MP.s > CASA-reg-MP.t && /bin/rm CASA-reg-MP.s
$GCC $GCCOPTS $LINKOPTS -o CASA-zr-MP.exe affinity.o outs.o utils.o litmus_rand.o CASA-zr-MP.c
$GCC $GCCOPTS -S CASA-zr-MP.c && awk -f show.awk CASA-zr-MP.s > CASA-zr-MP.t && /bin/rm CASA-zr-MP.s
$GCC $GCCOPTS $LINKOPTS -o CASAL-zr-MP.exe affinity.o outs.o utils.o litmus_rand.o CASAL-zr-MP.c
$GCC $GCCOPTS -S CASAL-zr-MP.c && awk -f show.awk CASAL-zr-MP.s > CASAL-zr-MP.t && /bin/rm CASAL-zr-MP.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+cas.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+cas.zr-dmb.ld+dmb.sy.c && awk -f show.awk LB+cas.zr-dmb.ld+dmb.sy.s > LB+cas.zr-dmb.ld+dmb.sy.t && /bin/rm LB+cas.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas.zr-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+cas.zr-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+cas.zr-dmb.st+dmb.sy.c && awk -f show.awk LB+cas.zr-dmb.st+dmb.sy.s > LB+cas.zr-dmb.st+dmb.sy.t && /bin/rm LB+cas.zr-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+cas.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+cas.zr-dmb.sy+dmb.sy.c && awk -f show.awk LB+cas.zr-dmb.sy+dmb.sy.s > LB+cas.zr-dmb.sy+dmb.sy.t && /bin/rm LB+cas.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+cas.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+cas.zr-dsb.ld+dmb.sy.c && awk -f show.awk LB+cas.zr-dsb.ld+dmb.sy.s > LB+cas.zr-dsb.ld+dmb.sy.t && /bin/rm LB+cas.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas.zr-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+cas.zr-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+cas.zr-dsb.sy+dmb.sy.c && awk -f show.awk LB+cas.zr-dsb.sy+dmb.sy.s > LB+cas.zr-dsb.sy+dmb.sy.t && /bin/rm LB+cas.zr-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+cas.zr-po+dmb.sy.c
$GCC $GCCOPTS -S LB+cas.zr-po+dmb.sy.c && awk -f show.awk LB+cas.zr-po+dmb.sy.s > LB+cas.zr-po+dmb.sy.t && /bin/rm LB+cas.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas.zr-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+cas.zr-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+cas.zr-popl+dmb.sy.c && awk -f show.awk LB+cas.zr-popl+dmb.sy.s > LB+cas.zr-popl+dmb.sy.t && /bin/rm LB+cas.zr-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casa.reg-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casa.reg-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+casa.reg-dmb.ld+dmb.sy.c && awk -f show.awk LB+casa.reg-dmb.ld+dmb.sy.s > LB+casa.reg-dmb.ld+dmb.sy.t && /bin/rm LB+casa.reg-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casa.reg-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casa.reg-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+casa.reg-dmb.st+dmb.sy.c && awk -f show.awk LB+casa.reg-dmb.st+dmb.sy.s > LB+casa.reg-dmb.st+dmb.sy.t && /bin/rm LB+casa.reg-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casa.reg-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casa.reg-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+casa.reg-dmb.sy+dmb.sy.c && awk -f show.awk LB+casa.reg-dmb.sy+dmb.sy.s > LB+casa.reg-dmb.sy+dmb.sy.t && /bin/rm LB+casa.reg-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casa.reg-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casa.reg-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+casa.reg-dsb.ld+dmb.sy.c && awk -f show.awk LB+casa.reg-dsb.ld+dmb.sy.s > LB+casa.reg-dsb.ld+dmb.sy.t && /bin/rm LB+casa.reg-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casa.reg-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casa.reg-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+casa.reg-dsb.sy+dmb.sy.c && awk -f show.awk LB+casa.reg-dsb.sy+dmb.sy.s > LB+casa.reg-dsb.sy+dmb.sy.t && /bin/rm LB+casa.reg-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casa.reg-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casa.reg-po+dmb.sy.c
$GCC $GCCOPTS -S LB+casa.reg-po+dmb.sy.c && awk -f show.awk LB+casa.reg-po+dmb.sy.s > LB+casa.reg-po+dmb.sy.t && /bin/rm LB+casa.reg-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casa.reg-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casa.reg-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+casa.reg-popl+dmb.sy.c && awk -f show.awk LB+casa.reg-popl+dmb.sy.s > LB+casa.reg-popl+dmb.sy.t && /bin/rm LB+casa.reg-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casa.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casa.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+casa.zr-dmb.ld+dmb.sy.c && awk -f show.awk LB+casa.zr-dmb.ld+dmb.sy.s > LB+casa.zr-dmb.ld+dmb.sy.t && /bin/rm LB+casa.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casa.zr-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casa.zr-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+casa.zr-dmb.st+dmb.sy.c && awk -f show.awk LB+casa.zr-dmb.st+dmb.sy.s > LB+casa.zr-dmb.st+dmb.sy.t && /bin/rm LB+casa.zr-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casa.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casa.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+casa.zr-dmb.sy+dmb.sy.c && awk -f show.awk LB+casa.zr-dmb.sy+dmb.sy.s > LB+casa.zr-dmb.sy+dmb.sy.t && /bin/rm LB+casa.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casa.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casa.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+casa.zr-dsb.ld+dmb.sy.c && awk -f show.awk LB+casa.zr-dsb.ld+dmb.sy.s > LB+casa.zr-dsb.ld+dmb.sy.t && /bin/rm LB+casa.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casa.zr-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casa.zr-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+casa.zr-dsb.sy+dmb.sy.c && awk -f show.awk LB+casa.zr-dsb.sy+dmb.sy.s > LB+casa.zr-dsb.sy+dmb.sy.t && /bin/rm LB+casa.zr-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casa.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casa.zr-po+dmb.sy.c
$GCC $GCCOPTS -S LB+casa.zr-po+dmb.sy.c && awk -f show.awk LB+casa.zr-po+dmb.sy.s > LB+casa.zr-po+dmb.sy.t && /bin/rm LB+casa.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casa.zr-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casa.zr-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+casa.zr-popl+dmb.sy.c && awk -f show.awk LB+casa.zr-popl+dmb.sy.s > LB+casa.zr-popl+dmb.sy.t && /bin/rm LB+casa.zr-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casal.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casal.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+casal.zr-dmb.ld+dmb.sy.c && awk -f show.awk LB+casal.zr-dmb.ld+dmb.sy.s > LB+casal.zr-dmb.ld+dmb.sy.t && /bin/rm LB+casal.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casal.zr-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casal.zr-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+casal.zr-dmb.st+dmb.sy.c && awk -f show.awk LB+casal.zr-dmb.st+dmb.sy.s > LB+casal.zr-dmb.st+dmb.sy.t && /bin/rm LB+casal.zr-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casal.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casal.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+casal.zr-dmb.sy+dmb.sy.c && awk -f show.awk LB+casal.zr-dmb.sy+dmb.sy.s > LB+casal.zr-dmb.sy+dmb.sy.t && /bin/rm LB+casal.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casal.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casal.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+casal.zr-dsb.ld+dmb.sy.c && awk -f show.awk LB+casal.zr-dsb.ld+dmb.sy.s > LB+casal.zr-dsb.ld+dmb.sy.t && /bin/rm LB+casal.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casal.zr-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casal.zr-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+casal.zr-dsb.sy+dmb.sy.c && awk -f show.awk LB+casal.zr-dsb.sy+dmb.sy.s > LB+casal.zr-dsb.sy+dmb.sy.t && /bin/rm LB+casal.zr-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casal.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casal.zr-po+dmb.sy.c
$GCC $GCCOPTS -S LB+casal.zr-po+dmb.sy.c && awk -f show.awk LB+casal.zr-po+dmb.sy.s > LB+casal.zr-po+dmb.sy.t && /bin/rm LB+casal.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casal.zr-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casal.zr-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+casal.zr-popl+dmb.sy.c && awk -f show.awk LB+casal.zr-popl+dmb.sy.s > LB+casal.zr-popl+dmb.sy.t && /bin/rm LB+casal.zr-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casl.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casl.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+casl.zr-dmb.ld+dmb.sy.c && awk -f show.awk LB+casl.zr-dmb.ld+dmb.sy.s > LB+casl.zr-dmb.ld+dmb.sy.t && /bin/rm LB+casl.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casl.zr-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casl.zr-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+casl.zr-dmb.st+dmb.sy.c && awk -f show.awk LB+casl.zr-dmb.st+dmb.sy.s > LB+casl.zr-dmb.st+dmb.sy.t && /bin/rm LB+casl.zr-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casl.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casl.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+casl.zr-dmb.sy+dmb.sy.c && awk -f show.awk LB+casl.zr-dmb.sy+dmb.sy.s > LB+casl.zr-dmb.sy+dmb.sy.t && /bin/rm LB+casl.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casl.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casl.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+casl.zr-dsb.ld+dmb.sy.c && awk -f show.awk LB+casl.zr-dsb.ld+dmb.sy.s > LB+casl.zr-dsb.ld+dmb.sy.t && /bin/rm LB+casl.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casl.zr-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casl.zr-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+casl.zr-dsb.sy+dmb.sy.c && awk -f show.awk LB+casl.zr-dsb.sy+dmb.sy.s > LB+casl.zr-dsb.sy+dmb.sy.t && /bin/rm LB+casl.zr-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casl.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casl.zr-po+dmb.sy.c
$GCC $GCCOPTS -S LB+casl.zr-po+dmb.sy.c && awk -f show.awk LB+casl.zr-po+dmb.sy.s > LB+casl.zr-po+dmb.sy.t && /bin/rm LB+casl.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+casl.zr-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+casl.zr-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+casl.zr-popl+dmb.sy.c && awk -f show.awk LB+casl.zr-popl+dmb.sy.s > LB+casl.zr-popl+dmb.sy.t && /bin/rm LB+casl.zr-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stadd-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stadd-dmb.ld.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stadd-dmb.ld.c && awk -f show.awk LB+dmb.sy+amo.stadd-dmb.ld.s > LB+dmb.sy+amo.stadd-dmb.ld.t && /bin/rm LB+dmb.sy+amo.stadd-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stadd-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stadd-dmb.sy.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stadd-dmb.sy.c && awk -f show.awk LB+dmb.sy+amo.stadd-dmb.sy.s > LB+dmb.sy+amo.stadd-dmb.sy.t && /bin/rm LB+dmb.sy+amo.stadd-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stadd-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stadd-dsb.ld.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stadd-dsb.ld.c && awk -f show.awk LB+dmb.sy+amo.stadd-dsb.ld.s > LB+dmb.sy+amo.stadd-dsb.ld.t && /bin/rm LB+dmb.sy+amo.stadd-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stadd-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stadd-dsb.sy.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stadd-dsb.sy.c && awk -f show.awk LB+dmb.sy+amo.stadd-dsb.sy.s > LB+dmb.sy+amo.stadd-dsb.sy.t && /bin/rm LB+dmb.sy+amo.stadd-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stadd-po.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stadd-po.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stadd-po.c && awk -f show.awk LB+dmb.sy+amo.stadd-po.s > LB+dmb.sy+amo.stadd-po.t && /bin/rm LB+dmb.sy+amo.stadd-po.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stadd-popl.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stadd-popl.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stadd-popl.c && awk -f show.awk LB+dmb.sy+amo.stadd-popl.s > LB+dmb.sy+amo.stadd-popl.t && /bin/rm LB+dmb.sy+amo.stadd-popl.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stclr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stclr-dmb.ld.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stclr-dmb.ld.c && awk -f show.awk LB+dmb.sy+amo.stclr-dmb.ld.s > LB+dmb.sy+amo.stclr-dmb.ld.t && /bin/rm LB+dmb.sy+amo.stclr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stclr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stclr-dmb.sy.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stclr-dmb.sy.c && awk -f show.awk LB+dmb.sy+amo.stclr-dmb.sy.s > LB+dmb.sy+amo.stclr-dmb.sy.t && /bin/rm LB+dmb.sy+amo.stclr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stclr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stclr-dsb.ld.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stclr-dsb.ld.c && awk -f show.awk LB+dmb.sy+amo.stclr-dsb.ld.s > LB+dmb.sy+amo.stclr-dsb.ld.t && /bin/rm LB+dmb.sy+amo.stclr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stclr-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stclr-dsb.sy.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stclr-dsb.sy.c && awk -f show.awk LB+dmb.sy+amo.stclr-dsb.sy.s > LB+dmb.sy+amo.stclr-dsb.sy.t && /bin/rm LB+dmb.sy+amo.stclr-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stclr-po.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stclr-po.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stclr-po.c && awk -f show.awk LB+dmb.sy+amo.stclr-po.s > LB+dmb.sy+amo.stclr-po.t && /bin/rm LB+dmb.sy+amo.stclr-po.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stclr-popl.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stclr-popl.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stclr-popl.c && awk -f show.awk LB+dmb.sy+amo.stclr-popl.s > LB+dmb.sy+amo.stclr-popl.t && /bin/rm LB+dmb.sy+amo.stclr-popl.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.steor-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.steor-dmb.ld.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.steor-dmb.ld.c && awk -f show.awk LB+dmb.sy+amo.steor-dmb.ld.s > LB+dmb.sy+amo.steor-dmb.ld.t && /bin/rm LB+dmb.sy+amo.steor-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.steor-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.steor-dmb.sy.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.steor-dmb.sy.c && awk -f show.awk LB+dmb.sy+amo.steor-dmb.sy.s > LB+dmb.sy+amo.steor-dmb.sy.t && /bin/rm LB+dmb.sy+amo.steor-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.steor-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.steor-dsb.ld.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.steor-dsb.ld.c && awk -f show.awk LB+dmb.sy+amo.steor-dsb.ld.s > LB+dmb.sy+amo.steor-dsb.ld.t && /bin/rm LB+dmb.sy+amo.steor-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.steor-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.steor-dsb.sy.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.steor-dsb.sy.c && awk -f show.awk LB+dmb.sy+amo.steor-dsb.sy.s > LB+dmb.sy+amo.steor-dsb.sy.t && /bin/rm LB+dmb.sy+amo.steor-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.steor-po.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.steor-po.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.steor-po.c && awk -f show.awk LB+dmb.sy+amo.steor-po.s > LB+dmb.sy+amo.steor-po.t && /bin/rm LB+dmb.sy+amo.steor-po.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.steor-popl.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.steor-popl.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.steor-popl.c && awk -f show.awk LB+dmb.sy+amo.steor-popl.s > LB+dmb.sy+amo.steor-popl.t && /bin/rm LB+dmb.sy+amo.steor-popl.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stset-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stset-dmb.ld.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stset-dmb.ld.c && awk -f show.awk LB+dmb.sy+amo.stset-dmb.ld.s > LB+dmb.sy+amo.stset-dmb.ld.t && /bin/rm LB+dmb.sy+amo.stset-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stset-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stset-dmb.sy.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stset-dmb.sy.c && awk -f show.awk LB+dmb.sy+amo.stset-dmb.sy.s > LB+dmb.sy+amo.stset-dmb.sy.t && /bin/rm LB+dmb.sy+amo.stset-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stset-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stset-dsb.ld.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stset-dsb.ld.c && awk -f show.awk LB+dmb.sy+amo.stset-dsb.ld.s > LB+dmb.sy+amo.stset-dsb.ld.t && /bin/rm LB+dmb.sy+amo.stset-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stset-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stset-dsb.sy.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stset-dsb.sy.c && awk -f show.awk LB+dmb.sy+amo.stset-dsb.sy.s > LB+dmb.sy+amo.stset-dsb.sy.t && /bin/rm LB+dmb.sy+amo.stset-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stset-po.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stset-po.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stset-po.c && awk -f show.awk LB+dmb.sy+amo.stset-po.s > LB+dmb.sy+amo.stset-po.t && /bin/rm LB+dmb.sy+amo.stset-po.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+amo.stset-popl.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+amo.stset-popl.c
$GCC $GCCOPTS -S LB+dmb.sy+amo.stset-popl.c && awk -f show.awk LB+dmb.sy+amo.stset-popl.s > LB+dmb.sy+amo.stset-popl.t && /bin/rm LB+dmb.sy+amo.stset-popl.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadd.reg-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadd.reg-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadd.reg-dmb.ld+dmb.sy.c && awk -f show.awk LB+ldadd.reg-dmb.ld+dmb.sy.s > LB+ldadd.reg-dmb.ld+dmb.sy.t && /bin/rm LB+ldadd.reg-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadd.reg-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadd.reg-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadd.reg-dmb.st+dmb.sy.c && awk -f show.awk LB+ldadd.reg-dmb.st+dmb.sy.s > LB+ldadd.reg-dmb.st+dmb.sy.t && /bin/rm LB+ldadd.reg-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadd.reg-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadd.reg-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadd.reg-dmb.sy+dmb.sy.c && awk -f show.awk LB+ldadd.reg-dmb.sy+dmb.sy.s > LB+ldadd.reg-dmb.sy+dmb.sy.t && /bin/rm LB+ldadd.reg-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadd.reg-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadd.reg-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadd.reg-dsb.ld+dmb.sy.c && awk -f show.awk LB+ldadd.reg-dsb.ld+dmb.sy.s > LB+ldadd.reg-dsb.ld+dmb.sy.t && /bin/rm LB+ldadd.reg-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadd.reg-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadd.reg-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadd.reg-dsb.sy+dmb.sy.c && awk -f show.awk LB+ldadd.reg-dsb.sy+dmb.sy.s > LB+ldadd.reg-dsb.sy+dmb.sy.t && /bin/rm LB+ldadd.reg-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadd.reg-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadd.reg-po+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadd.reg-po+dmb.sy.c && awk -f show.awk LB+ldadd.reg-po+dmb.sy.s > LB+ldadd.reg-po+dmb.sy.t && /bin/rm LB+ldadd.reg-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadd.reg-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadd.reg-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadd.reg-popl+dmb.sy.c && awk -f show.awk LB+ldadd.reg-popl+dmb.sy.s > LB+ldadd.reg-popl+dmb.sy.t && /bin/rm LB+ldadd.reg-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadd.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadd.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadd.zr-dmb.ld+dmb.sy.c && awk -f show.awk LB+ldadd.zr-dmb.ld+dmb.sy.s > LB+ldadd.zr-dmb.ld+dmb.sy.t && /bin/rm LB+ldadd.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadd.zr-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadd.zr-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadd.zr-dmb.st+dmb.sy.c && awk -f show.awk LB+ldadd.zr-dmb.st+dmb.sy.s > LB+ldadd.zr-dmb.st+dmb.sy.t && /bin/rm LB+ldadd.zr-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadd.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadd.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadd.zr-dmb.sy+dmb.sy.c && awk -f show.awk LB+ldadd.zr-dmb.sy+dmb.sy.s > LB+ldadd.zr-dmb.sy+dmb.sy.t && /bin/rm LB+ldadd.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadd.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadd.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadd.zr-dsb.ld+dmb.sy.c && awk -f show.awk LB+ldadd.zr-dsb.ld+dmb.sy.s > LB+ldadd.zr-dsb.ld+dmb.sy.t && /bin/rm LB+ldadd.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadd.zr-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadd.zr-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadd.zr-dsb.sy+dmb.sy.c && awk -f show.awk LB+ldadd.zr-dsb.sy+dmb.sy.s > LB+ldadd.zr-dsb.sy+dmb.sy.t && /bin/rm LB+ldadd.zr-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadd.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadd.zr-po+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadd.zr-po+dmb.sy.c && awk -f show.awk LB+ldadd.zr-po+dmb.sy.s > LB+ldadd.zr-po+dmb.sy.t && /bin/rm LB+ldadd.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadd.zr-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadd.zr-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadd.zr-popl+dmb.sy.c && awk -f show.awk LB+ldadd.zr-popl+dmb.sy.s > LB+ldadd.zr-popl+dmb.sy.t && /bin/rm LB+ldadd.zr-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadda.reg-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadda.reg-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadda.reg-dmb.ld+dmb.sy.c && awk -f show.awk LB+ldadda.reg-dmb.ld+dmb.sy.s > LB+ldadda.reg-dmb.ld+dmb.sy.t && /bin/rm LB+ldadda.reg-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadda.reg-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadda.reg-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadda.reg-dmb.st+dmb.sy.c && awk -f show.awk LB+ldadda.reg-dmb.st+dmb.sy.s > LB+ldadda.reg-dmb.st+dmb.sy.t && /bin/rm LB+ldadda.reg-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadda.reg-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadda.reg-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadda.reg-dmb.sy+dmb.sy.c && awk -f show.awk LB+ldadda.reg-dmb.sy+dmb.sy.s > LB+ldadda.reg-dmb.sy+dmb.sy.t && /bin/rm LB+ldadda.reg-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadda.reg-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadda.reg-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadda.reg-dsb.ld+dmb.sy.c && awk -f show.awk LB+ldadda.reg-dsb.ld+dmb.sy.s > LB+ldadda.reg-dsb.ld+dmb.sy.t && /bin/rm LB+ldadda.reg-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadda.reg-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadda.reg-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadda.reg-dsb.sy+dmb.sy.c && awk -f show.awk LB+ldadda.reg-dsb.sy+dmb.sy.s > LB+ldadda.reg-dsb.sy+dmb.sy.t && /bin/rm LB+ldadda.reg-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadda.reg-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadda.reg-po+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadda.reg-po+dmb.sy.c && awk -f show.awk LB+ldadda.reg-po+dmb.sy.s > LB+ldadda.reg-po+dmb.sy.t && /bin/rm LB+ldadda.reg-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadda.reg-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadda.reg-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadda.reg-popl+dmb.sy.c && awk -f show.awk LB+ldadda.reg-popl+dmb.sy.s > LB+ldadda.reg-popl+dmb.sy.t && /bin/rm LB+ldadda.reg-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadda.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadda.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadda.zr-dmb.ld+dmb.sy.c && awk -f show.awk LB+ldadda.zr-dmb.ld+dmb.sy.s > LB+ldadda.zr-dmb.ld+dmb.sy.t && /bin/rm LB+ldadda.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadda.zr-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadda.zr-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadda.zr-dmb.st+dmb.sy.c && awk -f show.awk LB+ldadda.zr-dmb.st+dmb.sy.s > LB+ldadda.zr-dmb.st+dmb.sy.t && /bin/rm LB+ldadda.zr-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadda.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadda.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadda.zr-dmb.sy+dmb.sy.c && awk -f show.awk LB+ldadda.zr-dmb.sy+dmb.sy.s > LB+ldadda.zr-dmb.sy+dmb.sy.t && /bin/rm LB+ldadda.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadda.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadda.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadda.zr-dsb.ld+dmb.sy.c && awk -f show.awk LB+ldadda.zr-dsb.ld+dmb.sy.s > LB+ldadda.zr-dsb.ld+dmb.sy.t && /bin/rm LB+ldadda.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadda.zr-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadda.zr-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadda.zr-dsb.sy+dmb.sy.c && awk -f show.awk LB+ldadda.zr-dsb.sy+dmb.sy.s > LB+ldadda.zr-dsb.sy+dmb.sy.t && /bin/rm LB+ldadda.zr-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadda.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadda.zr-po+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadda.zr-po+dmb.sy.c && awk -f show.awk LB+ldadda.zr-po+dmb.sy.s > LB+ldadda.zr-po+dmb.sy.t && /bin/rm LB+ldadda.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldadda.zr-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldadda.zr-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+ldadda.zr-popl+dmb.sy.c && awk -f show.awk LB+ldadda.zr-popl+dmb.sy.s > LB+ldadda.zr-popl+dmb.sy.t && /bin/rm LB+ldadda.zr-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldaddal.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldaddal.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+ldaddal.zr-dmb.ld+dmb.sy.c && awk -f show.awk LB+ldaddal.zr-dmb.ld+dmb.sy.s > LB+ldaddal.zr-dmb.ld+dmb.sy.t && /bin/rm LB+ldaddal.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldaddal.zr-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldaddal.zr-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+ldaddal.zr-dmb.st+dmb.sy.c && awk -f show.awk LB+ldaddal.zr-dmb.st+dmb.sy.s > LB+ldaddal.zr-dmb.st+dmb.sy.t && /bin/rm LB+ldaddal.zr-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldaddal.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldaddal.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+ldaddal.zr-dmb.sy+dmb.sy.c && awk -f show.awk LB+ldaddal.zr-dmb.sy+dmb.sy.s > LB+ldaddal.zr-dmb.sy+dmb.sy.t && /bin/rm LB+ldaddal.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldaddal.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldaddal.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+ldaddal.zr-dsb.ld+dmb.sy.c && awk -f show.awk LB+ldaddal.zr-dsb.ld+dmb.sy.s > LB+ldaddal.zr-dsb.ld+dmb.sy.t && /bin/rm LB+ldaddal.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldaddal.zr-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldaddal.zr-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+ldaddal.zr-dsb.sy+dmb.sy.c && awk -f show.awk LB+ldaddal.zr-dsb.sy+dmb.sy.s > LB+ldaddal.zr-dsb.sy+dmb.sy.t && /bin/rm LB+ldaddal.zr-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldaddal.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldaddal.zr-po+dmb.sy.c
$GCC $GCCOPTS -S LB+ldaddal.zr-po+dmb.sy.c && awk -f show.awk LB+ldaddal.zr-po+dmb.sy.s > LB+ldaddal.zr-po+dmb.sy.t && /bin/rm LB+ldaddal.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldaddal.zr-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldaddal.zr-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+ldaddal.zr-popl+dmb.sy.c && awk -f show.awk LB+ldaddal.zr-popl+dmb.sy.s > LB+ldaddal.zr-popl+dmb.sy.t && /bin/rm LB+ldaddal.zr-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldaddl.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldaddl.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+ldaddl.zr-dmb.ld+dmb.sy.c && awk -f show.awk LB+ldaddl.zr-dmb.ld+dmb.sy.s > LB+ldaddl.zr-dmb.ld+dmb.sy.t && /bin/rm LB+ldaddl.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldaddl.zr-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldaddl.zr-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+ldaddl.zr-dmb.st+dmb.sy.c && awk -f show.awk LB+ldaddl.zr-dmb.st+dmb.sy.s > LB+ldaddl.zr-dmb.st+dmb.sy.t && /bin/rm LB+ldaddl.zr-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldaddl.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldaddl.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+ldaddl.zr-dmb.sy+dmb.sy.c && awk -f show.awk LB+ldaddl.zr-dmb.sy+dmb.sy.s > LB+ldaddl.zr-dmb.sy+dmb.sy.t && /bin/rm LB+ldaddl.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldaddl.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldaddl.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+ldaddl.zr-dsb.ld+dmb.sy.c && awk -f show.awk LB+ldaddl.zr-dsb.ld+dmb.sy.s > LB+ldaddl.zr-dsb.ld+dmb.sy.t && /bin/rm LB+ldaddl.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldaddl.zr-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldaddl.zr-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+ldaddl.zr-dsb.sy+dmb.sy.c && awk -f show.awk LB+ldaddl.zr-dsb.sy+dmb.sy.s > LB+ldaddl.zr-dsb.sy+dmb.sy.t && /bin/rm LB+ldaddl.zr-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldaddl.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldaddl.zr-po+dmb.sy.c
$GCC $GCCOPTS -S LB+ldaddl.zr-po+dmb.sy.c && awk -f show.awk LB+ldaddl.zr-po+dmb.sy.s > LB+ldaddl.zr-po+dmb.sy.t && /bin/rm LB+ldaddl.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldaddl.zr-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldaddl.zr-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+ldaddl.zr-popl+dmb.sy.c && awk -f show.awk LB+ldaddl.zr-popl+dmb.sy.s > LB+ldaddl.zr-popl+dmb.sy.t && /bin/rm LB+ldaddl.zr-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldclr.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldclr.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+ldclr.zr-dmb.ld+dmb.sy.c && awk -f show.awk LB+ldclr.zr-dmb.ld+dmb.sy.s > LB+ldclr.zr-dmb.ld+dmb.sy.t && /bin/rm LB+ldclr.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldclr.zr-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldclr.zr-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+ldclr.zr-dmb.st+dmb.sy.c && awk -f show.awk LB+ldclr.zr-dmb.st+dmb.sy.s > LB+ldclr.zr-dmb.st+dmb.sy.t && /bin/rm LB+ldclr.zr-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldclr.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldclr.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+ldclr.zr-dmb.sy+dmb.sy.c && awk -f show.awk LB+ldclr.zr-dmb.sy+dmb.sy.s > LB+ldclr.zr-dmb.sy+dmb.sy.t && /bin/rm LB+ldclr.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldclr.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldclr.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+ldclr.zr-dsb.ld+dmb.sy.c && awk -f show.awk LB+ldclr.zr-dsb.ld+dmb.sy.s > LB+ldclr.zr-dsb.ld+dmb.sy.t && /bin/rm LB+ldclr.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldclr.zr-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldclr.zr-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+ldclr.zr-dsb.sy+dmb.sy.c && awk -f show.awk LB+ldclr.zr-dsb.sy+dmb.sy.s > LB+ldclr.zr-dsb.sy+dmb.sy.t && /bin/rm LB+ldclr.zr-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldclr.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldclr.zr-po+dmb.sy.c
$GCC $GCCOPTS -S LB+ldclr.zr-po+dmb.sy.c && awk -f show.awk LB+ldclr.zr-po+dmb.sy.s > LB+ldclr.zr-po+dmb.sy.t && /bin/rm LB+ldclr.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+ldclr.zr-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+ldclr.zr-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+ldclr.zr-popl+dmb.sy.c && awk -f show.awk LB+ldclr.zr-popl+dmb.sy.s > LB+ldclr.zr-popl+dmb.sy.t && /bin/rm LB+ldclr.zr-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+staddl-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+staddl-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+staddl-dmb.ld+dmb.sy.c && awk -f show.awk LB+staddl-dmb.ld+dmb.sy.s > LB+staddl-dmb.ld+dmb.sy.t && /bin/rm LB+staddl-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+staddl-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+staddl-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+staddl-dmb.st+dmb.sy.c && awk -f show.awk LB+staddl-dmb.st+dmb.sy.s > LB+staddl-dmb.st+dmb.sy.t && /bin/rm LB+staddl-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+staddl-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+staddl-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+staddl-dmb.sy+dmb.sy.c && awk -f show.awk LB+staddl-dmb.sy+dmb.sy.s > LB+staddl-dmb.sy+dmb.sy.t && /bin/rm LB+staddl-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+staddl-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+staddl-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+staddl-dsb.ld+dmb.sy.c && awk -f show.awk LB+staddl-dsb.ld+dmb.sy.s > LB+staddl-dsb.ld+dmb.sy.t && /bin/rm LB+staddl-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+staddl-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+staddl-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+staddl-dsb.sy+dmb.sy.c && awk -f show.awk LB+staddl-dsb.sy+dmb.sy.s > LB+staddl-dsb.sy+dmb.sy.t && /bin/rm LB+staddl-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+staddl-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+staddl-po+dmb.sy.c
$GCC $GCCOPTS -S LB+staddl-po+dmb.sy.c && awk -f show.awk LB+staddl-po+dmb.sy.s > LB+staddl-po+dmb.sy.t && /bin/rm LB+staddl-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+staddl-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+staddl-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+staddl-popl+dmb.sy.c && awk -f show.awk LB+staddl-popl+dmb.sy.s > LB+staddl-popl+dmb.sy.t && /bin/rm LB+staddl-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swp.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swp.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+swp.zr-dmb.ld+dmb.sy.c && awk -f show.awk LB+swp.zr-dmb.ld+dmb.sy.s > LB+swp.zr-dmb.ld+dmb.sy.t && /bin/rm LB+swp.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swp.zr-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swp.zr-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+swp.zr-dmb.st+dmb.sy.c && awk -f show.awk LB+swp.zr-dmb.st+dmb.sy.s > LB+swp.zr-dmb.st+dmb.sy.t && /bin/rm LB+swp.zr-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swp.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swp.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+swp.zr-dmb.sy+dmb.sy.c && awk -f show.awk LB+swp.zr-dmb.sy+dmb.sy.s > LB+swp.zr-dmb.sy+dmb.sy.t && /bin/rm LB+swp.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swp.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swp.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+swp.zr-dsb.ld+dmb.sy.c && awk -f show.awk LB+swp.zr-dsb.ld+dmb.sy.s > LB+swp.zr-dsb.ld+dmb.sy.t && /bin/rm LB+swp.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swp.zr-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swp.zr-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+swp.zr-dsb.sy+dmb.sy.c && awk -f show.awk LB+swp.zr-dsb.sy+dmb.sy.s > LB+swp.zr-dsb.sy+dmb.sy.t && /bin/rm LB+swp.zr-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swp.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swp.zr-po+dmb.sy.c
$GCC $GCCOPTS -S LB+swp.zr-po+dmb.sy.c && awk -f show.awk LB+swp.zr-po+dmb.sy.s > LB+swp.zr-po+dmb.sy.t && /bin/rm LB+swp.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swp.zr-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swp.zr-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+swp.zr-popl+dmb.sy.c && awk -f show.awk LB+swp.zr-popl+dmb.sy.s > LB+swp.zr-popl+dmb.sy.t && /bin/rm LB+swp.zr-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpa.reg-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpa.reg-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+swpa.reg-dmb.ld+dmb.sy.c && awk -f show.awk LB+swpa.reg-dmb.ld+dmb.sy.s > LB+swpa.reg-dmb.ld+dmb.sy.t && /bin/rm LB+swpa.reg-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpa.reg-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpa.reg-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+swpa.reg-dmb.st+dmb.sy.c && awk -f show.awk LB+swpa.reg-dmb.st+dmb.sy.s > LB+swpa.reg-dmb.st+dmb.sy.t && /bin/rm LB+swpa.reg-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpa.reg-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpa.reg-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+swpa.reg-dmb.sy+dmb.sy.c && awk -f show.awk LB+swpa.reg-dmb.sy+dmb.sy.s > LB+swpa.reg-dmb.sy+dmb.sy.t && /bin/rm LB+swpa.reg-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpa.reg-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpa.reg-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+swpa.reg-dsb.ld+dmb.sy.c && awk -f show.awk LB+swpa.reg-dsb.ld+dmb.sy.s > LB+swpa.reg-dsb.ld+dmb.sy.t && /bin/rm LB+swpa.reg-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpa.reg-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpa.reg-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+swpa.reg-dsb.sy+dmb.sy.c && awk -f show.awk LB+swpa.reg-dsb.sy+dmb.sy.s > LB+swpa.reg-dsb.sy+dmb.sy.t && /bin/rm LB+swpa.reg-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpa.reg-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpa.reg-po+dmb.sy.c
$GCC $GCCOPTS -S LB+swpa.reg-po+dmb.sy.c && awk -f show.awk LB+swpa.reg-po+dmb.sy.s > LB+swpa.reg-po+dmb.sy.t && /bin/rm LB+swpa.reg-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpa.reg-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpa.reg-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+swpa.reg-popl+dmb.sy.c && awk -f show.awk LB+swpa.reg-popl+dmb.sy.s > LB+swpa.reg-popl+dmb.sy.t && /bin/rm LB+swpa.reg-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpa.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpa.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+swpa.zr-dmb.ld+dmb.sy.c && awk -f show.awk LB+swpa.zr-dmb.ld+dmb.sy.s > LB+swpa.zr-dmb.ld+dmb.sy.t && /bin/rm LB+swpa.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpa.zr-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpa.zr-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+swpa.zr-dmb.st+dmb.sy.c && awk -f show.awk LB+swpa.zr-dmb.st+dmb.sy.s > LB+swpa.zr-dmb.st+dmb.sy.t && /bin/rm LB+swpa.zr-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpa.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpa.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+swpa.zr-dmb.sy+dmb.sy.c && awk -f show.awk LB+swpa.zr-dmb.sy+dmb.sy.s > LB+swpa.zr-dmb.sy+dmb.sy.t && /bin/rm LB+swpa.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpa.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpa.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+swpa.zr-dsb.ld+dmb.sy.c && awk -f show.awk LB+swpa.zr-dsb.ld+dmb.sy.s > LB+swpa.zr-dsb.ld+dmb.sy.t && /bin/rm LB+swpa.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpa.zr-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpa.zr-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+swpa.zr-dsb.sy+dmb.sy.c && awk -f show.awk LB+swpa.zr-dsb.sy+dmb.sy.s > LB+swpa.zr-dsb.sy+dmb.sy.t && /bin/rm LB+swpa.zr-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpa.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpa.zr-po+dmb.sy.c
$GCC $GCCOPTS -S LB+swpa.zr-po+dmb.sy.c && awk -f show.awk LB+swpa.zr-po+dmb.sy.s > LB+swpa.zr-po+dmb.sy.t && /bin/rm LB+swpa.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpa.zr-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpa.zr-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+swpa.zr-popl+dmb.sy.c && awk -f show.awk LB+swpa.zr-popl+dmb.sy.s > LB+swpa.zr-popl+dmb.sy.t && /bin/rm LB+swpa.zr-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpal.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpal.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+swpal.zr-dmb.ld+dmb.sy.c && awk -f show.awk LB+swpal.zr-dmb.ld+dmb.sy.s > LB+swpal.zr-dmb.ld+dmb.sy.t && /bin/rm LB+swpal.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpal.zr-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpal.zr-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+swpal.zr-dmb.st+dmb.sy.c && awk -f show.awk LB+swpal.zr-dmb.st+dmb.sy.s > LB+swpal.zr-dmb.st+dmb.sy.t && /bin/rm LB+swpal.zr-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpal.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpal.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+swpal.zr-dmb.sy+dmb.sy.c && awk -f show.awk LB+swpal.zr-dmb.sy+dmb.sy.s > LB+swpal.zr-dmb.sy+dmb.sy.t && /bin/rm LB+swpal.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpal.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpal.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+swpal.zr-dsb.ld+dmb.sy.c && awk -f show.awk LB+swpal.zr-dsb.ld+dmb.sy.s > LB+swpal.zr-dsb.ld+dmb.sy.t && /bin/rm LB+swpal.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpal.zr-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpal.zr-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+swpal.zr-dsb.sy+dmb.sy.c && awk -f show.awk LB+swpal.zr-dsb.sy+dmb.sy.s > LB+swpal.zr-dsb.sy+dmb.sy.t && /bin/rm LB+swpal.zr-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpal.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpal.zr-po+dmb.sy.c
$GCC $GCCOPTS -S LB+swpal.zr-po+dmb.sy.c && awk -f show.awk LB+swpal.zr-po+dmb.sy.s > LB+swpal.zr-po+dmb.sy.t && /bin/rm LB+swpal.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpal.zr-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpal.zr-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+swpal.zr-popl+dmb.sy.c && awk -f show.awk LB+swpal.zr-popl+dmb.sy.s > LB+swpal.zr-popl+dmb.sy.t && /bin/rm LB+swpal.zr-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpl.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpl.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+swpl.zr-dmb.ld+dmb.sy.c && awk -f show.awk LB+swpl.zr-dmb.ld+dmb.sy.s > LB+swpl.zr-dmb.ld+dmb.sy.t && /bin/rm LB+swpl.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpl.zr-dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpl.zr-dmb.st+dmb.sy.c
$GCC $GCCOPTS -S LB+swpl.zr-dmb.st+dmb.sy.c && awk -f show.awk LB+swpl.zr-dmb.st+dmb.sy.s > LB+swpl.zr-dmb.st+dmb.sy.t && /bin/rm LB+swpl.zr-dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpl.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpl.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+swpl.zr-dmb.sy+dmb.sy.c && awk -f show.awk LB+swpl.zr-dmb.sy+dmb.sy.s > LB+swpl.zr-dmb.sy+dmb.sy.t && /bin/rm LB+swpl.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpl.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpl.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+swpl.zr-dsb.ld+dmb.sy.c && awk -f show.awk LB+swpl.zr-dsb.ld+dmb.sy.s > LB+swpl.zr-dsb.ld+dmb.sy.t && /bin/rm LB+swpl.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpl.zr-dsb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpl.zr-dsb.sy+dmb.sy.c
$GCC $GCCOPTS -S LB+swpl.zr-dsb.sy+dmb.sy.c && awk -f show.awk LB+swpl.zr-dsb.sy+dmb.sy.s > LB+swpl.zr-dsb.sy+dmb.sy.t && /bin/rm LB+swpl.zr-dsb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpl.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpl.zr-po+dmb.sy.c
$GCC $GCCOPTS -S LB+swpl.zr-po+dmb.sy.c && awk -f show.awk LB+swpl.zr-po+dmb.sy.s > LB+swpl.zr-po+dmb.sy.t && /bin/rm LB+swpl.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+swpl.zr-popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+swpl.zr-popl+dmb.sy.c
$GCC $GCCOPTS -S LB+swpl.zr-popl+dmb.sy.c && awk -f show.awk LB+swpl.zr-popl+dmb.sy.s > LB+swpl.zr-popl+dmb.sy.t && /bin/rm LB+swpl.zr-popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.stadd-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.stadd-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.stadd-dmb.ld.c && awk -f show.awk MP+dmb.sy+amo.stadd-dmb.ld.s > MP+dmb.sy+amo.stadd-dmb.ld.t && /bin/rm MP+dmb.sy+amo.stadd-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.stadd-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.stadd-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.stadd-dmb.sy.c && awk -f show.awk MP+dmb.sy+amo.stadd-dmb.sy.s > MP+dmb.sy+amo.stadd-dmb.sy.t && /bin/rm MP+dmb.sy+amo.stadd-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.stadd-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.stadd-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.stadd-dsb.ld.c && awk -f show.awk MP+dmb.sy+amo.stadd-dsb.ld.s > MP+dmb.sy+amo.stadd-dsb.ld.t && /bin/rm MP+dmb.sy+amo.stadd-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.stadd-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.stadd-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.stadd-dsb.sy.c && awk -f show.awk MP+dmb.sy+amo.stadd-dsb.sy.s > MP+dmb.sy+amo.stadd-dsb.sy.t && /bin/rm MP+dmb.sy+amo.stadd-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.stadd-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.stadd-po.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.stadd-po.c && awk -f show.awk MP+dmb.sy+amo.stadd-po.s > MP+dmb.sy+amo.stadd-po.t && /bin/rm MP+dmb.sy+amo.stadd-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.stclr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.stclr-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.stclr-dmb.ld.c && awk -f show.awk MP+dmb.sy+amo.stclr-dmb.ld.s > MP+dmb.sy+amo.stclr-dmb.ld.t && /bin/rm MP+dmb.sy+amo.stclr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.stclr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.stclr-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.stclr-dmb.sy.c && awk -f show.awk MP+dmb.sy+amo.stclr-dmb.sy.s > MP+dmb.sy+amo.stclr-dmb.sy.t && /bin/rm MP+dmb.sy+amo.stclr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.stclr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.stclr-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.stclr-dsb.ld.c && awk -f show.awk MP+dmb.sy+amo.stclr-dsb.ld.s > MP+dmb.sy+amo.stclr-dsb.ld.t && /bin/rm MP+dmb.sy+amo.stclr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.stclr-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.stclr-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.stclr-dsb.sy.c && awk -f show.awk MP+dmb.sy+amo.stclr-dsb.sy.s > MP+dmb.sy+amo.stclr-dsb.sy.t && /bin/rm MP+dmb.sy+amo.stclr-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.stclr-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.stclr-po.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.stclr-po.c && awk -f show.awk MP+dmb.sy+amo.stclr-po.s > MP+dmb.sy+amo.stclr-po.t && /bin/rm MP+dmb.sy+amo.stclr-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.steor-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.steor-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.steor-dmb.ld.c && awk -f show.awk MP+dmb.sy+amo.steor-dmb.ld.s > MP+dmb.sy+amo.steor-dmb.ld.t && /bin/rm MP+dmb.sy+amo.steor-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.steor-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.steor-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.steor-dmb.sy.c && awk -f show.awk MP+dmb.sy+amo.steor-dmb.sy.s > MP+dmb.sy+amo.steor-dmb.sy.t && /bin/rm MP+dmb.sy+amo.steor-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.steor-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.steor-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.steor-dsb.ld.c && awk -f show.awk MP+dmb.sy+amo.steor-dsb.ld.s > MP+dmb.sy+amo.steor-dsb.ld.t && /bin/rm MP+dmb.sy+amo.steor-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.steor-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.steor-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.steor-dsb.sy.c && awk -f show.awk MP+dmb.sy+amo.steor-dsb.sy.s > MP+dmb.sy+amo.steor-dsb.sy.t && /bin/rm MP+dmb.sy+amo.steor-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.steor-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.steor-po.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.steor-po.c && awk -f show.awk MP+dmb.sy+amo.steor-po.s > MP+dmb.sy+amo.steor-po.t && /bin/rm MP+dmb.sy+amo.steor-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.stset-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.stset-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.stset-dmb.ld.c && awk -f show.awk MP+dmb.sy+amo.stset-dmb.ld.s > MP+dmb.sy+amo.stset-dmb.ld.t && /bin/rm MP+dmb.sy+amo.stset-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.stset-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.stset-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.stset-dmb.sy.c && awk -f show.awk MP+dmb.sy+amo.stset-dmb.sy.s > MP+dmb.sy+amo.stset-dmb.sy.t && /bin/rm MP+dmb.sy+amo.stset-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.stset-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.stset-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.stset-dsb.ld.c && awk -f show.awk MP+dmb.sy+amo.stset-dsb.ld.s > MP+dmb.sy+amo.stset-dsb.ld.t && /bin/rm MP+dmb.sy+amo.stset-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.stset-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.stset-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.stset-dsb.sy.c && awk -f show.awk MP+dmb.sy+amo.stset-dsb.sy.s > MP+dmb.sy+amo.stset-dsb.sy.t && /bin/rm MP+dmb.sy+amo.stset-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+amo.stset-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+amo.stset-po.c
$GCC $GCCOPTS -S MP+dmb.sy+amo.stset-po.c && awk -f show.awk MP+dmb.sy+amo.stset-po.s > MP+dmb.sy+amo.stset-po.t && /bin/rm MP+dmb.sy+amo.stset-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+cas.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+cas.zr-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+cas.zr-dmb.ld.c && awk -f show.awk MP+dmb.sy+cas.zr-dmb.ld.s > MP+dmb.sy+cas.zr-dmb.ld.t && /bin/rm MP+dmb.sy+cas.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+cas.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+cas.zr-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+cas.zr-dmb.sy.c && awk -f show.awk MP+dmb.sy+cas.zr-dmb.sy.s > MP+dmb.sy+cas.zr-dmb.sy.t && /bin/rm MP+dmb.sy+cas.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+cas.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+cas.zr-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+cas.zr-dsb.ld.c && awk -f show.awk MP+dmb.sy+cas.zr-dsb.ld.s > MP+dmb.sy+cas.zr-dsb.ld.t && /bin/rm MP+dmb.sy+cas.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+cas.zr-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+cas.zr-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+cas.zr-dsb.sy.c && awk -f show.awk MP+dmb.sy+cas.zr-dsb.sy.s > MP+dmb.sy+cas.zr-dsb.sy.t && /bin/rm MP+dmb.sy+cas.zr-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+cas.zr-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+cas.zr-po.c
$GCC $GCCOPTS -S MP+dmb.sy+cas.zr-po.c && awk -f show.awk MP+dmb.sy+cas.zr-po.s > MP+dmb.sy+cas.zr-po.t && /bin/rm MP+dmb.sy+cas.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casa.reg-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casa.reg-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+casa.reg-dmb.ld.c && awk -f show.awk MP+dmb.sy+casa.reg-dmb.ld.s > MP+dmb.sy+casa.reg-dmb.ld.t && /bin/rm MP+dmb.sy+casa.reg-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casa.reg-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casa.reg-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+casa.reg-dmb.sy.c && awk -f show.awk MP+dmb.sy+casa.reg-dmb.sy.s > MP+dmb.sy+casa.reg-dmb.sy.t && /bin/rm MP+dmb.sy+casa.reg-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casa.reg-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casa.reg-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+casa.reg-dsb.ld.c && awk -f show.awk MP+dmb.sy+casa.reg-dsb.ld.s > MP+dmb.sy+casa.reg-dsb.ld.t && /bin/rm MP+dmb.sy+casa.reg-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casa.reg-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casa.reg-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+casa.reg-dsb.sy.c && awk -f show.awk MP+dmb.sy+casa.reg-dsb.sy.s > MP+dmb.sy+casa.reg-dsb.sy.t && /bin/rm MP+dmb.sy+casa.reg-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casa.reg-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casa.reg-po.c
$GCC $GCCOPTS -S MP+dmb.sy+casa.reg-po.c && awk -f show.awk MP+dmb.sy+casa.reg-po.s > MP+dmb.sy+casa.reg-po.t && /bin/rm MP+dmb.sy+casa.reg-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casa.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casa.zr-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+casa.zr-dmb.ld.c && awk -f show.awk MP+dmb.sy+casa.zr-dmb.ld.s > MP+dmb.sy+casa.zr-dmb.ld.t && /bin/rm MP+dmb.sy+casa.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casa.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casa.zr-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+casa.zr-dmb.sy.c && awk -f show.awk MP+dmb.sy+casa.zr-dmb.sy.s > MP+dmb.sy+casa.zr-dmb.sy.t && /bin/rm MP+dmb.sy+casa.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casa.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casa.zr-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+casa.zr-dsb.ld.c && awk -f show.awk MP+dmb.sy+casa.zr-dsb.ld.s > MP+dmb.sy+casa.zr-dsb.ld.t && /bin/rm MP+dmb.sy+casa.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casa.zr-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casa.zr-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+casa.zr-dsb.sy.c && awk -f show.awk MP+dmb.sy+casa.zr-dsb.sy.s > MP+dmb.sy+casa.zr-dsb.sy.t && /bin/rm MP+dmb.sy+casa.zr-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casa.zr-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casa.zr-po.c
$GCC $GCCOPTS -S MP+dmb.sy+casa.zr-po.c && awk -f show.awk MP+dmb.sy+casa.zr-po.s > MP+dmb.sy+casa.zr-po.t && /bin/rm MP+dmb.sy+casa.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casal.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casal.zr-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+casal.zr-dmb.ld.c && awk -f show.awk MP+dmb.sy+casal.zr-dmb.ld.s > MP+dmb.sy+casal.zr-dmb.ld.t && /bin/rm MP+dmb.sy+casal.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casal.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casal.zr-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+casal.zr-dmb.sy.c && awk -f show.awk MP+dmb.sy+casal.zr-dmb.sy.s > MP+dmb.sy+casal.zr-dmb.sy.t && /bin/rm MP+dmb.sy+casal.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casal.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casal.zr-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+casal.zr-dsb.ld.c && awk -f show.awk MP+dmb.sy+casal.zr-dsb.ld.s > MP+dmb.sy+casal.zr-dsb.ld.t && /bin/rm MP+dmb.sy+casal.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casal.zr-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casal.zr-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+casal.zr-dsb.sy.c && awk -f show.awk MP+dmb.sy+casal.zr-dsb.sy.s > MP+dmb.sy+casal.zr-dsb.sy.t && /bin/rm MP+dmb.sy+casal.zr-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casal.zr-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casal.zr-po.c
$GCC $GCCOPTS -S MP+dmb.sy+casal.zr-po.c && awk -f show.awk MP+dmb.sy+casal.zr-po.s > MP+dmb.sy+casal.zr-po.t && /bin/rm MP+dmb.sy+casal.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casl.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casl.zr-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+casl.zr-dmb.ld.c && awk -f show.awk MP+dmb.sy+casl.zr-dmb.ld.s > MP+dmb.sy+casl.zr-dmb.ld.t && /bin/rm MP+dmb.sy+casl.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casl.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casl.zr-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+casl.zr-dmb.sy.c && awk -f show.awk MP+dmb.sy+casl.zr-dmb.sy.s > MP+dmb.sy+casl.zr-dmb.sy.t && /bin/rm MP+dmb.sy+casl.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casl.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casl.zr-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+casl.zr-dsb.ld.c && awk -f show.awk MP+dmb.sy+casl.zr-dsb.ld.s > MP+dmb.sy+casl.zr-dsb.ld.t && /bin/rm MP+dmb.sy+casl.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casl.zr-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casl.zr-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+casl.zr-dsb.sy.c && awk -f show.awk MP+dmb.sy+casl.zr-dsb.sy.s > MP+dmb.sy+casl.zr-dsb.sy.t && /bin/rm MP+dmb.sy+casl.zr-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casl.zr-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casl.zr-po.c
$GCC $GCCOPTS -S MP+dmb.sy+casl.zr-po.c && awk -f show.awk MP+dmb.sy+casl.zr-po.s > MP+dmb.sy+casl.zr-po.t && /bin/rm MP+dmb.sy+casl.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadd.reg-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadd.reg-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadd.reg-dmb.ld.c && awk -f show.awk MP+dmb.sy+ldadd.reg-dmb.ld.s > MP+dmb.sy+ldadd.reg-dmb.ld.t && /bin/rm MP+dmb.sy+ldadd.reg-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadd.reg-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadd.reg-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadd.reg-dmb.sy.c && awk -f show.awk MP+dmb.sy+ldadd.reg-dmb.sy.s > MP+dmb.sy+ldadd.reg-dmb.sy.t && /bin/rm MP+dmb.sy+ldadd.reg-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadd.reg-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadd.reg-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadd.reg-dsb.ld.c && awk -f show.awk MP+dmb.sy+ldadd.reg-dsb.ld.s > MP+dmb.sy+ldadd.reg-dsb.ld.t && /bin/rm MP+dmb.sy+ldadd.reg-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadd.reg-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadd.reg-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadd.reg-dsb.sy.c && awk -f show.awk MP+dmb.sy+ldadd.reg-dsb.sy.s > MP+dmb.sy+ldadd.reg-dsb.sy.t && /bin/rm MP+dmb.sy+ldadd.reg-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadd.reg-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadd.reg-po.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadd.reg-po.c && awk -f show.awk MP+dmb.sy+ldadd.reg-po.s > MP+dmb.sy+ldadd.reg-po.t && /bin/rm MP+dmb.sy+ldadd.reg-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadd.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadd.zr-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadd.zr-dmb.ld.c && awk -f show.awk MP+dmb.sy+ldadd.zr-dmb.ld.s > MP+dmb.sy+ldadd.zr-dmb.ld.t && /bin/rm MP+dmb.sy+ldadd.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadd.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadd.zr-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadd.zr-dmb.sy.c && awk -f show.awk MP+dmb.sy+ldadd.zr-dmb.sy.s > MP+dmb.sy+ldadd.zr-dmb.sy.t && /bin/rm MP+dmb.sy+ldadd.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadd.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadd.zr-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadd.zr-dsb.ld.c && awk -f show.awk MP+dmb.sy+ldadd.zr-dsb.ld.s > MP+dmb.sy+ldadd.zr-dsb.ld.t && /bin/rm MP+dmb.sy+ldadd.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadd.zr-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadd.zr-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadd.zr-dsb.sy.c && awk -f show.awk MP+dmb.sy+ldadd.zr-dsb.sy.s > MP+dmb.sy+ldadd.zr-dsb.sy.t && /bin/rm MP+dmb.sy+ldadd.zr-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadd.zr-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadd.zr-po.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadd.zr-po.c && awk -f show.awk MP+dmb.sy+ldadd.zr-po.s > MP+dmb.sy+ldadd.zr-po.t && /bin/rm MP+dmb.sy+ldadd.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadda.reg-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadda.reg-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadda.reg-dmb.ld.c && awk -f show.awk MP+dmb.sy+ldadda.reg-dmb.ld.s > MP+dmb.sy+ldadda.reg-dmb.ld.t && /bin/rm MP+dmb.sy+ldadda.reg-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadda.reg-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadda.reg-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadda.reg-dmb.sy.c && awk -f show.awk MP+dmb.sy+ldadda.reg-dmb.sy.s > MP+dmb.sy+ldadda.reg-dmb.sy.t && /bin/rm MP+dmb.sy+ldadda.reg-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadda.reg-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadda.reg-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadda.reg-dsb.ld.c && awk -f show.awk MP+dmb.sy+ldadda.reg-dsb.ld.s > MP+dmb.sy+ldadda.reg-dsb.ld.t && /bin/rm MP+dmb.sy+ldadda.reg-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadda.reg-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadda.reg-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadda.reg-dsb.sy.c && awk -f show.awk MP+dmb.sy+ldadda.reg-dsb.sy.s > MP+dmb.sy+ldadda.reg-dsb.sy.t && /bin/rm MP+dmb.sy+ldadda.reg-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadda.reg-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadda.reg-po.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadda.reg-po.c && awk -f show.awk MP+dmb.sy+ldadda.reg-po.s > MP+dmb.sy+ldadda.reg-po.t && /bin/rm MP+dmb.sy+ldadda.reg-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadda.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadda.zr-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadda.zr-dmb.ld.c && awk -f show.awk MP+dmb.sy+ldadda.zr-dmb.ld.s > MP+dmb.sy+ldadda.zr-dmb.ld.t && /bin/rm MP+dmb.sy+ldadda.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadda.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadda.zr-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadda.zr-dmb.sy.c && awk -f show.awk MP+dmb.sy+ldadda.zr-dmb.sy.s > MP+dmb.sy+ldadda.zr-dmb.sy.t && /bin/rm MP+dmb.sy+ldadda.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadda.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadda.zr-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadda.zr-dsb.ld.c && awk -f show.awk MP+dmb.sy+ldadda.zr-dsb.ld.s > MP+dmb.sy+ldadda.zr-dsb.ld.t && /bin/rm MP+dmb.sy+ldadda.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadda.zr-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadda.zr-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadda.zr-dsb.sy.c && awk -f show.awk MP+dmb.sy+ldadda.zr-dsb.sy.s > MP+dmb.sy+ldadda.zr-dsb.sy.t && /bin/rm MP+dmb.sy+ldadda.zr-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldadda.zr-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldadda.zr-po.c
$GCC $GCCOPTS -S MP+dmb.sy+ldadda.zr-po.c && awk -f show.awk MP+dmb.sy+ldadda.zr-po.s > MP+dmb.sy+ldadda.zr-po.t && /bin/rm MP+dmb.sy+ldadda.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldaddal.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldaddal.zr-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+ldaddal.zr-dmb.ld.c && awk -f show.awk MP+dmb.sy+ldaddal.zr-dmb.ld.s > MP+dmb.sy+ldaddal.zr-dmb.ld.t && /bin/rm MP+dmb.sy+ldaddal.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldaddal.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldaddal.zr-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+ldaddal.zr-dmb.sy.c && awk -f show.awk MP+dmb.sy+ldaddal.zr-dmb.sy.s > MP+dmb.sy+ldaddal.zr-dmb.sy.t && /bin/rm MP+dmb.sy+ldaddal.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldaddal.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldaddal.zr-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+ldaddal.zr-dsb.ld.c && awk -f show.awk MP+dmb.sy+ldaddal.zr-dsb.ld.s > MP+dmb.sy+ldaddal.zr-dsb.ld.t && /bin/rm MP+dmb.sy+ldaddal.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldaddal.zr-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldaddal.zr-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+ldaddal.zr-dsb.sy.c && awk -f show.awk MP+dmb.sy+ldaddal.zr-dsb.sy.s > MP+dmb.sy+ldaddal.zr-dsb.sy.t && /bin/rm MP+dmb.sy+ldaddal.zr-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldaddal.zr-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldaddal.zr-po.c
$GCC $GCCOPTS -S MP+dmb.sy+ldaddal.zr-po.c && awk -f show.awk MP+dmb.sy+ldaddal.zr-po.s > MP+dmb.sy+ldaddal.zr-po.t && /bin/rm MP+dmb.sy+ldaddal.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldaddl.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldaddl.zr-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+ldaddl.zr-dmb.ld.c && awk -f show.awk MP+dmb.sy+ldaddl.zr-dmb.ld.s > MP+dmb.sy+ldaddl.zr-dmb.ld.t && /bin/rm MP+dmb.sy+ldaddl.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldaddl.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldaddl.zr-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+ldaddl.zr-dmb.sy.c && awk -f show.awk MP+dmb.sy+ldaddl.zr-dmb.sy.s > MP+dmb.sy+ldaddl.zr-dmb.sy.t && /bin/rm MP+dmb.sy+ldaddl.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldaddl.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldaddl.zr-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+ldaddl.zr-dsb.ld.c && awk -f show.awk MP+dmb.sy+ldaddl.zr-dsb.ld.s > MP+dmb.sy+ldaddl.zr-dsb.ld.t && /bin/rm MP+dmb.sy+ldaddl.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldaddl.zr-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldaddl.zr-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+ldaddl.zr-dsb.sy.c && awk -f show.awk MP+dmb.sy+ldaddl.zr-dsb.sy.s > MP+dmb.sy+ldaddl.zr-dsb.sy.t && /bin/rm MP+dmb.sy+ldaddl.zr-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldaddl.zr-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldaddl.zr-po.c
$GCC $GCCOPTS -S MP+dmb.sy+ldaddl.zr-po.c && awk -f show.awk MP+dmb.sy+ldaddl.zr-po.s > MP+dmb.sy+ldaddl.zr-po.t && /bin/rm MP+dmb.sy+ldaddl.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldclr.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldclr.zr-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+ldclr.zr-dmb.ld.c && awk -f show.awk MP+dmb.sy+ldclr.zr-dmb.ld.s > MP+dmb.sy+ldclr.zr-dmb.ld.t && /bin/rm MP+dmb.sy+ldclr.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldclr.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldclr.zr-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+ldclr.zr-dmb.sy.c && awk -f show.awk MP+dmb.sy+ldclr.zr-dmb.sy.s > MP+dmb.sy+ldclr.zr-dmb.sy.t && /bin/rm MP+dmb.sy+ldclr.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldclr.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldclr.zr-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+ldclr.zr-dsb.ld.c && awk -f show.awk MP+dmb.sy+ldclr.zr-dsb.ld.s > MP+dmb.sy+ldclr.zr-dsb.ld.t && /bin/rm MP+dmb.sy+ldclr.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldclr.zr-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldclr.zr-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+ldclr.zr-dsb.sy.c && awk -f show.awk MP+dmb.sy+ldclr.zr-dsb.sy.s > MP+dmb.sy+ldclr.zr-dsb.sy.t && /bin/rm MP+dmb.sy+ldclr.zr-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldclr.zr-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldclr.zr-po.c
$GCC $GCCOPTS -S MP+dmb.sy+ldclr.zr-po.c && awk -f show.awk MP+dmb.sy+ldclr.zr-po.s > MP+dmb.sy+ldclr.zr-po.t && /bin/rm MP+dmb.sy+ldclr.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+staddl-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+staddl-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+staddl-dmb.ld.c && awk -f show.awk MP+dmb.sy+staddl-dmb.ld.s > MP+dmb.sy+staddl-dmb.ld.t && /bin/rm MP+dmb.sy+staddl-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+staddl-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+staddl-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+staddl-dmb.sy.c && awk -f show.awk MP+dmb.sy+staddl-dmb.sy.s > MP+dmb.sy+staddl-dmb.sy.t && /bin/rm MP+dmb.sy+staddl-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+staddl-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+staddl-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+staddl-dsb.ld.c && awk -f show.awk MP+dmb.sy+staddl-dsb.ld.s > MP+dmb.sy+staddl-dsb.ld.t && /bin/rm MP+dmb.sy+staddl-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+staddl-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+staddl-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+staddl-dsb.sy.c && awk -f show.awk MP+dmb.sy+staddl-dsb.sy.s > MP+dmb.sy+staddl-dsb.sy.t && /bin/rm MP+dmb.sy+staddl-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+staddl-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+staddl-po.c
$GCC $GCCOPTS -S MP+dmb.sy+staddl-po.c && awk -f show.awk MP+dmb.sy+staddl-po.s > MP+dmb.sy+staddl-po.t && /bin/rm MP+dmb.sy+staddl-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swp.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swp.zr-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+swp.zr-dmb.ld.c && awk -f show.awk MP+dmb.sy+swp.zr-dmb.ld.s > MP+dmb.sy+swp.zr-dmb.ld.t && /bin/rm MP+dmb.sy+swp.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swp.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swp.zr-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+swp.zr-dmb.sy.c && awk -f show.awk MP+dmb.sy+swp.zr-dmb.sy.s > MP+dmb.sy+swp.zr-dmb.sy.t && /bin/rm MP+dmb.sy+swp.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swp.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swp.zr-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+swp.zr-dsb.ld.c && awk -f show.awk MP+dmb.sy+swp.zr-dsb.ld.s > MP+dmb.sy+swp.zr-dsb.ld.t && /bin/rm MP+dmb.sy+swp.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swp.zr-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swp.zr-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+swp.zr-dsb.sy.c && awk -f show.awk MP+dmb.sy+swp.zr-dsb.sy.s > MP+dmb.sy+swp.zr-dsb.sy.t && /bin/rm MP+dmb.sy+swp.zr-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swp.zr-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swp.zr-po.c
$GCC $GCCOPTS -S MP+dmb.sy+swp.zr-po.c && awk -f show.awk MP+dmb.sy+swp.zr-po.s > MP+dmb.sy+swp.zr-po.t && /bin/rm MP+dmb.sy+swp.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpa.reg-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpa.reg-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+swpa.reg-dmb.ld.c && awk -f show.awk MP+dmb.sy+swpa.reg-dmb.ld.s > MP+dmb.sy+swpa.reg-dmb.ld.t && /bin/rm MP+dmb.sy+swpa.reg-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpa.reg-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpa.reg-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+swpa.reg-dmb.sy.c && awk -f show.awk MP+dmb.sy+swpa.reg-dmb.sy.s > MP+dmb.sy+swpa.reg-dmb.sy.t && /bin/rm MP+dmb.sy+swpa.reg-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpa.reg-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpa.reg-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+swpa.reg-dsb.ld.c && awk -f show.awk MP+dmb.sy+swpa.reg-dsb.ld.s > MP+dmb.sy+swpa.reg-dsb.ld.t && /bin/rm MP+dmb.sy+swpa.reg-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpa.reg-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpa.reg-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+swpa.reg-dsb.sy.c && awk -f show.awk MP+dmb.sy+swpa.reg-dsb.sy.s > MP+dmb.sy+swpa.reg-dsb.sy.t && /bin/rm MP+dmb.sy+swpa.reg-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpa.reg-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpa.reg-po.c
$GCC $GCCOPTS -S MP+dmb.sy+swpa.reg-po.c && awk -f show.awk MP+dmb.sy+swpa.reg-po.s > MP+dmb.sy+swpa.reg-po.t && /bin/rm MP+dmb.sy+swpa.reg-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpa.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpa.zr-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+swpa.zr-dmb.ld.c && awk -f show.awk MP+dmb.sy+swpa.zr-dmb.ld.s > MP+dmb.sy+swpa.zr-dmb.ld.t && /bin/rm MP+dmb.sy+swpa.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpa.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpa.zr-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+swpa.zr-dmb.sy.c && awk -f show.awk MP+dmb.sy+swpa.zr-dmb.sy.s > MP+dmb.sy+swpa.zr-dmb.sy.t && /bin/rm MP+dmb.sy+swpa.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpa.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpa.zr-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+swpa.zr-dsb.ld.c && awk -f show.awk MP+dmb.sy+swpa.zr-dsb.ld.s > MP+dmb.sy+swpa.zr-dsb.ld.t && /bin/rm MP+dmb.sy+swpa.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpa.zr-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpa.zr-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+swpa.zr-dsb.sy.c && awk -f show.awk MP+dmb.sy+swpa.zr-dsb.sy.s > MP+dmb.sy+swpa.zr-dsb.sy.t && /bin/rm MP+dmb.sy+swpa.zr-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpa.zr-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpa.zr-po.c
$GCC $GCCOPTS -S MP+dmb.sy+swpa.zr-po.c && awk -f show.awk MP+dmb.sy+swpa.zr-po.s > MP+dmb.sy+swpa.zr-po.t && /bin/rm MP+dmb.sy+swpa.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpal.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpal.zr-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+swpal.zr-dmb.ld.c && awk -f show.awk MP+dmb.sy+swpal.zr-dmb.ld.s > MP+dmb.sy+swpal.zr-dmb.ld.t && /bin/rm MP+dmb.sy+swpal.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpal.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpal.zr-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+swpal.zr-dmb.sy.c && awk -f show.awk MP+dmb.sy+swpal.zr-dmb.sy.s > MP+dmb.sy+swpal.zr-dmb.sy.t && /bin/rm MP+dmb.sy+swpal.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpal.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpal.zr-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+swpal.zr-dsb.ld.c && awk -f show.awk MP+dmb.sy+swpal.zr-dsb.ld.s > MP+dmb.sy+swpal.zr-dsb.ld.t && /bin/rm MP+dmb.sy+swpal.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpal.zr-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpal.zr-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+swpal.zr-dsb.sy.c && awk -f show.awk MP+dmb.sy+swpal.zr-dsb.sy.s > MP+dmb.sy+swpal.zr-dsb.sy.t && /bin/rm MP+dmb.sy+swpal.zr-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpal.zr-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpal.zr-po.c
$GCC $GCCOPTS -S MP+dmb.sy+swpal.zr-po.c && awk -f show.awk MP+dmb.sy+swpal.zr-po.s > MP+dmb.sy+swpal.zr-po.t && /bin/rm MP+dmb.sy+swpal.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpl.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpl.zr-dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+swpl.zr-dmb.ld.c && awk -f show.awk MP+dmb.sy+swpl.zr-dmb.ld.s > MP+dmb.sy+swpl.zr-dmb.ld.t && /bin/rm MP+dmb.sy+swpl.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpl.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpl.zr-dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+swpl.zr-dmb.sy.c && awk -f show.awk MP+dmb.sy+swpl.zr-dmb.sy.s > MP+dmb.sy+swpl.zr-dmb.sy.t && /bin/rm MP+dmb.sy+swpl.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpl.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpl.zr-dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+swpl.zr-dsb.ld.c && awk -f show.awk MP+dmb.sy+swpl.zr-dsb.ld.s > MP+dmb.sy+swpl.zr-dsb.ld.t && /bin/rm MP+dmb.sy+swpl.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpl.zr-dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpl.zr-dsb.sy.c
$GCC $GCCOPTS -S MP+dmb.sy+swpl.zr-dsb.sy.c && awk -f show.awk MP+dmb.sy+swpl.zr-dsb.sy.s > MP+dmb.sy+swpl.zr-dsb.sy.t && /bin/rm MP+dmb.sy+swpl.zr-dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+swpl.zr-po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+swpl.zr-po.c
$GCC $GCCOPTS -S MP+dmb.sy+swpl.zr-po.c && awk -f show.awk MP+dmb.sy+swpl.zr-po.s > MP+dmb.sy+swpl.zr-po.t && /bin/rm MP+dmb.sy+swpl.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.sy-amo.stadd-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.sy-amo.stadd-dmb.ld.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.sy-amo.stadd-dmb.ld.c && awk -f show.awk R+dmb.sy+dmb.sy-amo.stadd-dmb.ld.s > R+dmb.sy+dmb.sy-amo.stadd-dmb.ld.t && /bin/rm R+dmb.sy+dmb.sy-amo.stadd-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.sy-amo.stadd-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.sy-amo.stadd-dmb.sy.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.sy-amo.stadd-dmb.sy.c && awk -f show.awk R+dmb.sy+dmb.sy-amo.stadd-dmb.sy.s > R+dmb.sy+dmb.sy-amo.stadd-dmb.sy.t && /bin/rm R+dmb.sy+dmb.sy-amo.stadd-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.sy-amo.stclr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.sy-amo.stclr-dmb.ld.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.sy-amo.stclr-dmb.ld.c && awk -f show.awk R+dmb.sy+dmb.sy-amo.stclr-dmb.ld.s > R+dmb.sy+dmb.sy-amo.stclr-dmb.ld.t && /bin/rm R+dmb.sy+dmb.sy-amo.stclr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.sy-amo.stclr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.sy-amo.stclr-dmb.sy.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.sy-amo.stclr-dmb.sy.c && awk -f show.awk R+dmb.sy+dmb.sy-amo.stclr-dmb.sy.s > R+dmb.sy+dmb.sy-amo.stclr-dmb.sy.t && /bin/rm R+dmb.sy+dmb.sy-amo.stclr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.sy-amo.steor-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.sy-amo.steor-dmb.ld.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.sy-amo.steor-dmb.ld.c && awk -f show.awk R+dmb.sy+dmb.sy-amo.steor-dmb.ld.s > R+dmb.sy+dmb.sy-amo.steor-dmb.ld.t && /bin/rm R+dmb.sy+dmb.sy-amo.steor-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.sy-amo.steor-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.sy-amo.steor-dmb.sy.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.sy-amo.steor-dmb.sy.c && awk -f show.awk R+dmb.sy+dmb.sy-amo.steor-dmb.sy.s > R+dmb.sy+dmb.sy-amo.steor-dmb.sy.t && /bin/rm R+dmb.sy+dmb.sy-amo.steor-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.sy-amo.stset-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.sy-amo.stset-dmb.ld.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.sy-amo.stset-dmb.ld.c && awk -f show.awk R+dmb.sy+dmb.sy-amo.stset-dmb.ld.s > R+dmb.sy+dmb.sy-amo.stset-dmb.ld.t && /bin/rm R+dmb.sy+dmb.sy-amo.stset-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.sy-amo.stset-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.sy-amo.stset-dmb.sy.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.sy-amo.stset-dmb.sy.c && awk -f show.awk R+dmb.sy+dmb.sy-amo.stset-dmb.sy.s > R+dmb.sy+dmb.sy-amo.stset-dmb.sy.t && /bin/rm R+dmb.sy+dmb.sy-amo.stset-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+amo.stadd-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+amo.stadd-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+amo.stadd-dmb.ld.c && awk -f show.awk S+dmb.sy+amo.stadd-dmb.ld.s > S+dmb.sy+amo.stadd-dmb.ld.t && /bin/rm S+dmb.sy+amo.stadd-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+amo.stadd-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+amo.stadd-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+amo.stadd-dmb.sy.c && awk -f show.awk S+dmb.sy+amo.stadd-dmb.sy.s > S+dmb.sy+amo.stadd-dmb.sy.t && /bin/rm S+dmb.sy+amo.stadd-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+amo.stadd-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+amo.stadd-po.c
$GCC $GCCOPTS -S S+dmb.sy+amo.stadd-po.c && awk -f show.awk S+dmb.sy+amo.stadd-po.s > S+dmb.sy+amo.stadd-po.t && /bin/rm S+dmb.sy+amo.stadd-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+amo.stadd-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+amo.stadd-popl.c
$GCC $GCCOPTS -S S+dmb.sy+amo.stadd-popl.c && awk -f show.awk S+dmb.sy+amo.stadd-popl.s > S+dmb.sy+amo.stadd-popl.t && /bin/rm S+dmb.sy+amo.stadd-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+amo.stclr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+amo.stclr-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+amo.stclr-dmb.ld.c && awk -f show.awk S+dmb.sy+amo.stclr-dmb.ld.s > S+dmb.sy+amo.stclr-dmb.ld.t && /bin/rm S+dmb.sy+amo.stclr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+amo.stclr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+amo.stclr-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+amo.stclr-dmb.sy.c && awk -f show.awk S+dmb.sy+amo.stclr-dmb.sy.s > S+dmb.sy+amo.stclr-dmb.sy.t && /bin/rm S+dmb.sy+amo.stclr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+amo.stclr-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+amo.stclr-po.c
$GCC $GCCOPTS -S S+dmb.sy+amo.stclr-po.c && awk -f show.awk S+dmb.sy+amo.stclr-po.s > S+dmb.sy+amo.stclr-po.t && /bin/rm S+dmb.sy+amo.stclr-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+amo.stclr-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+amo.stclr-popl.c
$GCC $GCCOPTS -S S+dmb.sy+amo.stclr-popl.c && awk -f show.awk S+dmb.sy+amo.stclr-popl.s > S+dmb.sy+amo.stclr-popl.t && /bin/rm S+dmb.sy+amo.stclr-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+amo.steor-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+amo.steor-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+amo.steor-dmb.ld.c && awk -f show.awk S+dmb.sy+amo.steor-dmb.ld.s > S+dmb.sy+amo.steor-dmb.ld.t && /bin/rm S+dmb.sy+amo.steor-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+amo.steor-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+amo.steor-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+amo.steor-dmb.sy.c && awk -f show.awk S+dmb.sy+amo.steor-dmb.sy.s > S+dmb.sy+amo.steor-dmb.sy.t && /bin/rm S+dmb.sy+amo.steor-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+amo.steor-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+amo.steor-po.c
$GCC $GCCOPTS -S S+dmb.sy+amo.steor-po.c && awk -f show.awk S+dmb.sy+amo.steor-po.s > S+dmb.sy+amo.steor-po.t && /bin/rm S+dmb.sy+amo.steor-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+amo.steor-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+amo.steor-popl.c
$GCC $GCCOPTS -S S+dmb.sy+amo.steor-popl.c && awk -f show.awk S+dmb.sy+amo.steor-popl.s > S+dmb.sy+amo.steor-popl.t && /bin/rm S+dmb.sy+amo.steor-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+amo.stset-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+amo.stset-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+amo.stset-dmb.ld.c && awk -f show.awk S+dmb.sy+amo.stset-dmb.ld.s > S+dmb.sy+amo.stset-dmb.ld.t && /bin/rm S+dmb.sy+amo.stset-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+amo.stset-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+amo.stset-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+amo.stset-dmb.sy.c && awk -f show.awk S+dmb.sy+amo.stset-dmb.sy.s > S+dmb.sy+amo.stset-dmb.sy.t && /bin/rm S+dmb.sy+amo.stset-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+amo.stset-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+amo.stset-po.c
$GCC $GCCOPTS -S S+dmb.sy+amo.stset-po.c && awk -f show.awk S+dmb.sy+amo.stset-po.s > S+dmb.sy+amo.stset-po.t && /bin/rm S+dmb.sy+amo.stset-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+amo.stset-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+amo.stset-popl.c
$GCC $GCCOPTS -S S+dmb.sy+amo.stset-popl.c && awk -f show.awk S+dmb.sy+amo.stset-popl.s > S+dmb.sy+amo.stset-popl.t && /bin/rm S+dmb.sy+amo.stset-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+cas.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+cas.zr-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+cas.zr-dmb.ld.c && awk -f show.awk S+dmb.sy+cas.zr-dmb.ld.s > S+dmb.sy+cas.zr-dmb.ld.t && /bin/rm S+dmb.sy+cas.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+cas.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+cas.zr-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+cas.zr-dmb.sy.c && awk -f show.awk S+dmb.sy+cas.zr-dmb.sy.s > S+dmb.sy+cas.zr-dmb.sy.t && /bin/rm S+dmb.sy+cas.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+cas.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+cas.zr-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+cas.zr-dsb.ld.c && awk -f show.awk S+dmb.sy+cas.zr-dsb.ld.s > S+dmb.sy+cas.zr-dsb.ld.t && /bin/rm S+dmb.sy+cas.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+cas.zr-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+cas.zr-po.c
$GCC $GCCOPTS -S S+dmb.sy+cas.zr-po.c && awk -f show.awk S+dmb.sy+cas.zr-po.s > S+dmb.sy+cas.zr-po.t && /bin/rm S+dmb.sy+cas.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+cas.zr-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+cas.zr-popl.c
$GCC $GCCOPTS -S S+dmb.sy+cas.zr-popl.c && awk -f show.awk S+dmb.sy+cas.zr-popl.s > S+dmb.sy+cas.zr-popl.t && /bin/rm S+dmb.sy+cas.zr-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casa.reg-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casa.reg-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+casa.reg-dmb.ld.c && awk -f show.awk S+dmb.sy+casa.reg-dmb.ld.s > S+dmb.sy+casa.reg-dmb.ld.t && /bin/rm S+dmb.sy+casa.reg-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casa.reg-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casa.reg-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+casa.reg-dmb.sy.c && awk -f show.awk S+dmb.sy+casa.reg-dmb.sy.s > S+dmb.sy+casa.reg-dmb.sy.t && /bin/rm S+dmb.sy+casa.reg-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casa.reg-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casa.reg-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+casa.reg-dsb.ld.c && awk -f show.awk S+dmb.sy+casa.reg-dsb.ld.s > S+dmb.sy+casa.reg-dsb.ld.t && /bin/rm S+dmb.sy+casa.reg-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casa.reg-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casa.reg-po.c
$GCC $GCCOPTS -S S+dmb.sy+casa.reg-po.c && awk -f show.awk S+dmb.sy+casa.reg-po.s > S+dmb.sy+casa.reg-po.t && /bin/rm S+dmb.sy+casa.reg-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casa.reg-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casa.reg-popl.c
$GCC $GCCOPTS -S S+dmb.sy+casa.reg-popl.c && awk -f show.awk S+dmb.sy+casa.reg-popl.s > S+dmb.sy+casa.reg-popl.t && /bin/rm S+dmb.sy+casa.reg-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casa.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casa.zr-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+casa.zr-dmb.ld.c && awk -f show.awk S+dmb.sy+casa.zr-dmb.ld.s > S+dmb.sy+casa.zr-dmb.ld.t && /bin/rm S+dmb.sy+casa.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casa.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casa.zr-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+casa.zr-dmb.sy.c && awk -f show.awk S+dmb.sy+casa.zr-dmb.sy.s > S+dmb.sy+casa.zr-dmb.sy.t && /bin/rm S+dmb.sy+casa.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casa.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casa.zr-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+casa.zr-dsb.ld.c && awk -f show.awk S+dmb.sy+casa.zr-dsb.ld.s > S+dmb.sy+casa.zr-dsb.ld.t && /bin/rm S+dmb.sy+casa.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casa.zr-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casa.zr-po.c
$GCC $GCCOPTS -S S+dmb.sy+casa.zr-po.c && awk -f show.awk S+dmb.sy+casa.zr-po.s > S+dmb.sy+casa.zr-po.t && /bin/rm S+dmb.sy+casa.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casa.zr-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casa.zr-popl.c
$GCC $GCCOPTS -S S+dmb.sy+casa.zr-popl.c && awk -f show.awk S+dmb.sy+casa.zr-popl.s > S+dmb.sy+casa.zr-popl.t && /bin/rm S+dmb.sy+casa.zr-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casal.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casal.zr-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+casal.zr-dmb.ld.c && awk -f show.awk S+dmb.sy+casal.zr-dmb.ld.s > S+dmb.sy+casal.zr-dmb.ld.t && /bin/rm S+dmb.sy+casal.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casal.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casal.zr-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+casal.zr-dmb.sy.c && awk -f show.awk S+dmb.sy+casal.zr-dmb.sy.s > S+dmb.sy+casal.zr-dmb.sy.t && /bin/rm S+dmb.sy+casal.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casal.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casal.zr-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+casal.zr-dsb.ld.c && awk -f show.awk S+dmb.sy+casal.zr-dsb.ld.s > S+dmb.sy+casal.zr-dsb.ld.t && /bin/rm S+dmb.sy+casal.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casal.zr-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casal.zr-po.c
$GCC $GCCOPTS -S S+dmb.sy+casal.zr-po.c && awk -f show.awk S+dmb.sy+casal.zr-po.s > S+dmb.sy+casal.zr-po.t && /bin/rm S+dmb.sy+casal.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casal.zr-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casal.zr-popl.c
$GCC $GCCOPTS -S S+dmb.sy+casal.zr-popl.c && awk -f show.awk S+dmb.sy+casal.zr-popl.s > S+dmb.sy+casal.zr-popl.t && /bin/rm S+dmb.sy+casal.zr-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casl.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casl.zr-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+casl.zr-dmb.ld.c && awk -f show.awk S+dmb.sy+casl.zr-dmb.ld.s > S+dmb.sy+casl.zr-dmb.ld.t && /bin/rm S+dmb.sy+casl.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casl.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casl.zr-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+casl.zr-dmb.sy.c && awk -f show.awk S+dmb.sy+casl.zr-dmb.sy.s > S+dmb.sy+casl.zr-dmb.sy.t && /bin/rm S+dmb.sy+casl.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casl.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casl.zr-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+casl.zr-dsb.ld.c && awk -f show.awk S+dmb.sy+casl.zr-dsb.ld.s > S+dmb.sy+casl.zr-dsb.ld.t && /bin/rm S+dmb.sy+casl.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casl.zr-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casl.zr-po.c
$GCC $GCCOPTS -S S+dmb.sy+casl.zr-po.c && awk -f show.awk S+dmb.sy+casl.zr-po.s > S+dmb.sy+casl.zr-po.t && /bin/rm S+dmb.sy+casl.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+casl.zr-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+casl.zr-popl.c
$GCC $GCCOPTS -S S+dmb.sy+casl.zr-popl.c && awk -f show.awk S+dmb.sy+casl.zr-popl.s > S+dmb.sy+casl.zr-popl.t && /bin/rm S+dmb.sy+casl.zr-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadd.reg-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadd.reg-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+ldadd.reg-dmb.ld.c && awk -f show.awk S+dmb.sy+ldadd.reg-dmb.ld.s > S+dmb.sy+ldadd.reg-dmb.ld.t && /bin/rm S+dmb.sy+ldadd.reg-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadd.reg-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadd.reg-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+ldadd.reg-dmb.sy.c && awk -f show.awk S+dmb.sy+ldadd.reg-dmb.sy.s > S+dmb.sy+ldadd.reg-dmb.sy.t && /bin/rm S+dmb.sy+ldadd.reg-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadd.reg-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadd.reg-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+ldadd.reg-dsb.ld.c && awk -f show.awk S+dmb.sy+ldadd.reg-dsb.ld.s > S+dmb.sy+ldadd.reg-dsb.ld.t && /bin/rm S+dmb.sy+ldadd.reg-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadd.reg-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadd.reg-po.c
$GCC $GCCOPTS -S S+dmb.sy+ldadd.reg-po.c && awk -f show.awk S+dmb.sy+ldadd.reg-po.s > S+dmb.sy+ldadd.reg-po.t && /bin/rm S+dmb.sy+ldadd.reg-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadd.reg-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadd.reg-popl.c
$GCC $GCCOPTS -S S+dmb.sy+ldadd.reg-popl.c && awk -f show.awk S+dmb.sy+ldadd.reg-popl.s > S+dmb.sy+ldadd.reg-popl.t && /bin/rm S+dmb.sy+ldadd.reg-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadd.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadd.zr-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+ldadd.zr-dmb.ld.c && awk -f show.awk S+dmb.sy+ldadd.zr-dmb.ld.s > S+dmb.sy+ldadd.zr-dmb.ld.t && /bin/rm S+dmb.sy+ldadd.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadd.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadd.zr-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+ldadd.zr-dmb.sy.c && awk -f show.awk S+dmb.sy+ldadd.zr-dmb.sy.s > S+dmb.sy+ldadd.zr-dmb.sy.t && /bin/rm S+dmb.sy+ldadd.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadd.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadd.zr-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+ldadd.zr-dsb.ld.c && awk -f show.awk S+dmb.sy+ldadd.zr-dsb.ld.s > S+dmb.sy+ldadd.zr-dsb.ld.t && /bin/rm S+dmb.sy+ldadd.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadd.zr-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadd.zr-po.c
$GCC $GCCOPTS -S S+dmb.sy+ldadd.zr-po.c && awk -f show.awk S+dmb.sy+ldadd.zr-po.s > S+dmb.sy+ldadd.zr-po.t && /bin/rm S+dmb.sy+ldadd.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadd.zr-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadd.zr-popl.c
$GCC $GCCOPTS -S S+dmb.sy+ldadd.zr-popl.c && awk -f show.awk S+dmb.sy+ldadd.zr-popl.s > S+dmb.sy+ldadd.zr-popl.t && /bin/rm S+dmb.sy+ldadd.zr-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadda.reg-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadda.reg-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+ldadda.reg-dmb.ld.c && awk -f show.awk S+dmb.sy+ldadda.reg-dmb.ld.s > S+dmb.sy+ldadda.reg-dmb.ld.t && /bin/rm S+dmb.sy+ldadda.reg-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadda.reg-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadda.reg-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+ldadda.reg-dmb.sy.c && awk -f show.awk S+dmb.sy+ldadda.reg-dmb.sy.s > S+dmb.sy+ldadda.reg-dmb.sy.t && /bin/rm S+dmb.sy+ldadda.reg-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadda.reg-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadda.reg-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+ldadda.reg-dsb.ld.c && awk -f show.awk S+dmb.sy+ldadda.reg-dsb.ld.s > S+dmb.sy+ldadda.reg-dsb.ld.t && /bin/rm S+dmb.sy+ldadda.reg-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadda.reg-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadda.reg-po.c
$GCC $GCCOPTS -S S+dmb.sy+ldadda.reg-po.c && awk -f show.awk S+dmb.sy+ldadda.reg-po.s > S+dmb.sy+ldadda.reg-po.t && /bin/rm S+dmb.sy+ldadda.reg-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadda.reg-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadda.reg-popl.c
$GCC $GCCOPTS -S S+dmb.sy+ldadda.reg-popl.c && awk -f show.awk S+dmb.sy+ldadda.reg-popl.s > S+dmb.sy+ldadda.reg-popl.t && /bin/rm S+dmb.sy+ldadda.reg-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadda.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadda.zr-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+ldadda.zr-dmb.ld.c && awk -f show.awk S+dmb.sy+ldadda.zr-dmb.ld.s > S+dmb.sy+ldadda.zr-dmb.ld.t && /bin/rm S+dmb.sy+ldadda.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadda.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadda.zr-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+ldadda.zr-dmb.sy.c && awk -f show.awk S+dmb.sy+ldadda.zr-dmb.sy.s > S+dmb.sy+ldadda.zr-dmb.sy.t && /bin/rm S+dmb.sy+ldadda.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadda.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadda.zr-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+ldadda.zr-dsb.ld.c && awk -f show.awk S+dmb.sy+ldadda.zr-dsb.ld.s > S+dmb.sy+ldadda.zr-dsb.ld.t && /bin/rm S+dmb.sy+ldadda.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadda.zr-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadda.zr-po.c
$GCC $GCCOPTS -S S+dmb.sy+ldadda.zr-po.c && awk -f show.awk S+dmb.sy+ldadda.zr-po.s > S+dmb.sy+ldadda.zr-po.t && /bin/rm S+dmb.sy+ldadda.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldadda.zr-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldadda.zr-popl.c
$GCC $GCCOPTS -S S+dmb.sy+ldadda.zr-popl.c && awk -f show.awk S+dmb.sy+ldadda.zr-popl.s > S+dmb.sy+ldadda.zr-popl.t && /bin/rm S+dmb.sy+ldadda.zr-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldaddal.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldaddal.zr-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+ldaddal.zr-dmb.ld.c && awk -f show.awk S+dmb.sy+ldaddal.zr-dmb.ld.s > S+dmb.sy+ldaddal.zr-dmb.ld.t && /bin/rm S+dmb.sy+ldaddal.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldaddal.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldaddal.zr-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+ldaddal.zr-dmb.sy.c && awk -f show.awk S+dmb.sy+ldaddal.zr-dmb.sy.s > S+dmb.sy+ldaddal.zr-dmb.sy.t && /bin/rm S+dmb.sy+ldaddal.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldaddal.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldaddal.zr-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+ldaddal.zr-dsb.ld.c && awk -f show.awk S+dmb.sy+ldaddal.zr-dsb.ld.s > S+dmb.sy+ldaddal.zr-dsb.ld.t && /bin/rm S+dmb.sy+ldaddal.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldaddal.zr-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldaddal.zr-po.c
$GCC $GCCOPTS -S S+dmb.sy+ldaddal.zr-po.c && awk -f show.awk S+dmb.sy+ldaddal.zr-po.s > S+dmb.sy+ldaddal.zr-po.t && /bin/rm S+dmb.sy+ldaddal.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldaddal.zr-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldaddal.zr-popl.c
$GCC $GCCOPTS -S S+dmb.sy+ldaddal.zr-popl.c && awk -f show.awk S+dmb.sy+ldaddal.zr-popl.s > S+dmb.sy+ldaddal.zr-popl.t && /bin/rm S+dmb.sy+ldaddal.zr-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldaddl.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldaddl.zr-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+ldaddl.zr-dmb.ld.c && awk -f show.awk S+dmb.sy+ldaddl.zr-dmb.ld.s > S+dmb.sy+ldaddl.zr-dmb.ld.t && /bin/rm S+dmb.sy+ldaddl.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldaddl.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldaddl.zr-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+ldaddl.zr-dmb.sy.c && awk -f show.awk S+dmb.sy+ldaddl.zr-dmb.sy.s > S+dmb.sy+ldaddl.zr-dmb.sy.t && /bin/rm S+dmb.sy+ldaddl.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldaddl.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldaddl.zr-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+ldaddl.zr-dsb.ld.c && awk -f show.awk S+dmb.sy+ldaddl.zr-dsb.ld.s > S+dmb.sy+ldaddl.zr-dsb.ld.t && /bin/rm S+dmb.sy+ldaddl.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldaddl.zr-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldaddl.zr-po.c
$GCC $GCCOPTS -S S+dmb.sy+ldaddl.zr-po.c && awk -f show.awk S+dmb.sy+ldaddl.zr-po.s > S+dmb.sy+ldaddl.zr-po.t && /bin/rm S+dmb.sy+ldaddl.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldaddl.zr-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldaddl.zr-popl.c
$GCC $GCCOPTS -S S+dmb.sy+ldaddl.zr-popl.c && awk -f show.awk S+dmb.sy+ldaddl.zr-popl.s > S+dmb.sy+ldaddl.zr-popl.t && /bin/rm S+dmb.sy+ldaddl.zr-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldclr.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldclr.zr-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+ldclr.zr-dmb.ld.c && awk -f show.awk S+dmb.sy+ldclr.zr-dmb.ld.s > S+dmb.sy+ldclr.zr-dmb.ld.t && /bin/rm S+dmb.sy+ldclr.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldclr.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldclr.zr-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+ldclr.zr-dmb.sy.c && awk -f show.awk S+dmb.sy+ldclr.zr-dmb.sy.s > S+dmb.sy+ldclr.zr-dmb.sy.t && /bin/rm S+dmb.sy+ldclr.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldclr.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldclr.zr-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+ldclr.zr-dsb.ld.c && awk -f show.awk S+dmb.sy+ldclr.zr-dsb.ld.s > S+dmb.sy+ldclr.zr-dsb.ld.t && /bin/rm S+dmb.sy+ldclr.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldclr.zr-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldclr.zr-po.c
$GCC $GCCOPTS -S S+dmb.sy+ldclr.zr-po.c && awk -f show.awk S+dmb.sy+ldclr.zr-po.s > S+dmb.sy+ldclr.zr-po.t && /bin/rm S+dmb.sy+ldclr.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ldclr.zr-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ldclr.zr-popl.c
$GCC $GCCOPTS -S S+dmb.sy+ldclr.zr-popl.c && awk -f show.awk S+dmb.sy+ldclr.zr-popl.s > S+dmb.sy+ldclr.zr-popl.t && /bin/rm S+dmb.sy+ldclr.zr-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+staddl-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+staddl-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+staddl-dmb.ld.c && awk -f show.awk S+dmb.sy+staddl-dmb.ld.s > S+dmb.sy+staddl-dmb.ld.t && /bin/rm S+dmb.sy+staddl-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+staddl-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+staddl-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+staddl-dmb.sy.c && awk -f show.awk S+dmb.sy+staddl-dmb.sy.s > S+dmb.sy+staddl-dmb.sy.t && /bin/rm S+dmb.sy+staddl-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+staddl-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+staddl-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+staddl-dsb.ld.c && awk -f show.awk S+dmb.sy+staddl-dsb.ld.s > S+dmb.sy+staddl-dsb.ld.t && /bin/rm S+dmb.sy+staddl-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+staddl-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+staddl-po.c
$GCC $GCCOPTS -S S+dmb.sy+staddl-po.c && awk -f show.awk S+dmb.sy+staddl-po.s > S+dmb.sy+staddl-po.t && /bin/rm S+dmb.sy+staddl-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+staddl-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+staddl-popl.c
$GCC $GCCOPTS -S S+dmb.sy+staddl-popl.c && awk -f show.awk S+dmb.sy+staddl-popl.s > S+dmb.sy+staddl-popl.t && /bin/rm S+dmb.sy+staddl-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swp.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swp.zr-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+swp.zr-dmb.ld.c && awk -f show.awk S+dmb.sy+swp.zr-dmb.ld.s > S+dmb.sy+swp.zr-dmb.ld.t && /bin/rm S+dmb.sy+swp.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swp.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swp.zr-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+swp.zr-dmb.sy.c && awk -f show.awk S+dmb.sy+swp.zr-dmb.sy.s > S+dmb.sy+swp.zr-dmb.sy.t && /bin/rm S+dmb.sy+swp.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swp.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swp.zr-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+swp.zr-dsb.ld.c && awk -f show.awk S+dmb.sy+swp.zr-dsb.ld.s > S+dmb.sy+swp.zr-dsb.ld.t && /bin/rm S+dmb.sy+swp.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swp.zr-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swp.zr-po.c
$GCC $GCCOPTS -S S+dmb.sy+swp.zr-po.c && awk -f show.awk S+dmb.sy+swp.zr-po.s > S+dmb.sy+swp.zr-po.t && /bin/rm S+dmb.sy+swp.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swp.zr-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swp.zr-popl.c
$GCC $GCCOPTS -S S+dmb.sy+swp.zr-popl.c && awk -f show.awk S+dmb.sy+swp.zr-popl.s > S+dmb.sy+swp.zr-popl.t && /bin/rm S+dmb.sy+swp.zr-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpa.reg-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpa.reg-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+swpa.reg-dmb.ld.c && awk -f show.awk S+dmb.sy+swpa.reg-dmb.ld.s > S+dmb.sy+swpa.reg-dmb.ld.t && /bin/rm S+dmb.sy+swpa.reg-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpa.reg-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpa.reg-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+swpa.reg-dmb.sy.c && awk -f show.awk S+dmb.sy+swpa.reg-dmb.sy.s > S+dmb.sy+swpa.reg-dmb.sy.t && /bin/rm S+dmb.sy+swpa.reg-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpa.reg-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpa.reg-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+swpa.reg-dsb.ld.c && awk -f show.awk S+dmb.sy+swpa.reg-dsb.ld.s > S+dmb.sy+swpa.reg-dsb.ld.t && /bin/rm S+dmb.sy+swpa.reg-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpa.reg-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpa.reg-po.c
$GCC $GCCOPTS -S S+dmb.sy+swpa.reg-po.c && awk -f show.awk S+dmb.sy+swpa.reg-po.s > S+dmb.sy+swpa.reg-po.t && /bin/rm S+dmb.sy+swpa.reg-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpa.reg-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpa.reg-popl.c
$GCC $GCCOPTS -S S+dmb.sy+swpa.reg-popl.c && awk -f show.awk S+dmb.sy+swpa.reg-popl.s > S+dmb.sy+swpa.reg-popl.t && /bin/rm S+dmb.sy+swpa.reg-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpa.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpa.zr-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+swpa.zr-dmb.ld.c && awk -f show.awk S+dmb.sy+swpa.zr-dmb.ld.s > S+dmb.sy+swpa.zr-dmb.ld.t && /bin/rm S+dmb.sy+swpa.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpa.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpa.zr-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+swpa.zr-dmb.sy.c && awk -f show.awk S+dmb.sy+swpa.zr-dmb.sy.s > S+dmb.sy+swpa.zr-dmb.sy.t && /bin/rm S+dmb.sy+swpa.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpa.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpa.zr-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+swpa.zr-dsb.ld.c && awk -f show.awk S+dmb.sy+swpa.zr-dsb.ld.s > S+dmb.sy+swpa.zr-dsb.ld.t && /bin/rm S+dmb.sy+swpa.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpa.zr-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpa.zr-po.c
$GCC $GCCOPTS -S S+dmb.sy+swpa.zr-po.c && awk -f show.awk S+dmb.sy+swpa.zr-po.s > S+dmb.sy+swpa.zr-po.t && /bin/rm S+dmb.sy+swpa.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpa.zr-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpa.zr-popl.c
$GCC $GCCOPTS -S S+dmb.sy+swpa.zr-popl.c && awk -f show.awk S+dmb.sy+swpa.zr-popl.s > S+dmb.sy+swpa.zr-popl.t && /bin/rm S+dmb.sy+swpa.zr-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpal.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpal.zr-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+swpal.zr-dmb.ld.c && awk -f show.awk S+dmb.sy+swpal.zr-dmb.ld.s > S+dmb.sy+swpal.zr-dmb.ld.t && /bin/rm S+dmb.sy+swpal.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpal.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpal.zr-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+swpal.zr-dmb.sy.c && awk -f show.awk S+dmb.sy+swpal.zr-dmb.sy.s > S+dmb.sy+swpal.zr-dmb.sy.t && /bin/rm S+dmb.sy+swpal.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpal.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpal.zr-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+swpal.zr-dsb.ld.c && awk -f show.awk S+dmb.sy+swpal.zr-dsb.ld.s > S+dmb.sy+swpal.zr-dsb.ld.t && /bin/rm S+dmb.sy+swpal.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpal.zr-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpal.zr-po.c
$GCC $GCCOPTS -S S+dmb.sy+swpal.zr-po.c && awk -f show.awk S+dmb.sy+swpal.zr-po.s > S+dmb.sy+swpal.zr-po.t && /bin/rm S+dmb.sy+swpal.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpal.zr-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpal.zr-popl.c
$GCC $GCCOPTS -S S+dmb.sy+swpal.zr-popl.c && awk -f show.awk S+dmb.sy+swpal.zr-popl.s > S+dmb.sy+swpal.zr-popl.t && /bin/rm S+dmb.sy+swpal.zr-popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpl.zr-dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpl.zr-dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+swpl.zr-dmb.ld.c && awk -f show.awk S+dmb.sy+swpl.zr-dmb.ld.s > S+dmb.sy+swpl.zr-dmb.ld.t && /bin/rm S+dmb.sy+swpl.zr-dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpl.zr-dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpl.zr-dmb.sy.c
$GCC $GCCOPTS -S S+dmb.sy+swpl.zr-dmb.sy.c && awk -f show.awk S+dmb.sy+swpl.zr-dmb.sy.s > S+dmb.sy+swpl.zr-dmb.sy.t && /bin/rm S+dmb.sy+swpl.zr-dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpl.zr-dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpl.zr-dsb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+swpl.zr-dsb.ld.c && awk -f show.awk S+dmb.sy+swpl.zr-dsb.ld.s > S+dmb.sy+swpl.zr-dsb.ld.t && /bin/rm S+dmb.sy+swpl.zr-dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpl.zr-po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpl.zr-po.c
$GCC $GCCOPTS -S S+dmb.sy+swpl.zr-po.c && awk -f show.awk S+dmb.sy+swpl.zr-po.s > S+dmb.sy+swpl.zr-po.t && /bin/rm S+dmb.sy+swpl.zr-po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+swpl.zr-popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+swpl.zr-popl.c
$GCC $GCCOPTS -S S+dmb.sy+swpl.zr-popl.c && awk -f show.awk S+dmb.sy+swpl.zr-popl.s > S+dmb.sy+swpl.zr-popl.t && /bin/rm S+dmb.sy+swpl.zr-popl.s
$GCC $GCCOPTS $LINKOPTS -o WRC+amo.stadd-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+amo.stadd-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+amo.stadd-dmb.ld+dmb.sy.c && awk -f show.awk WRC+amo.stadd-dmb.ld+dmb.sy.s > WRC+amo.stadd-dmb.ld+dmb.sy.t && /bin/rm WRC+amo.stadd-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+amo.stadd-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+amo.stadd-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S WRC+amo.stadd-dmb.sy+dmb.sy.c && awk -f show.awk WRC+amo.stadd-dmb.sy+dmb.sy.s > WRC+amo.stadd-dmb.sy+dmb.sy.t && /bin/rm WRC+amo.stadd-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+amo.stclr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+amo.stclr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+amo.stclr-dmb.ld+dmb.sy.c && awk -f show.awk WRC+amo.stclr-dmb.ld+dmb.sy.s > WRC+amo.stclr-dmb.ld+dmb.sy.t && /bin/rm WRC+amo.stclr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+amo.stclr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+amo.stclr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S WRC+amo.stclr-dmb.sy+dmb.sy.c && awk -f show.awk WRC+amo.stclr-dmb.sy+dmb.sy.s > WRC+amo.stclr-dmb.sy+dmb.sy.t && /bin/rm WRC+amo.stclr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+amo.steor-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+amo.steor-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+amo.steor-dmb.ld+dmb.sy.c && awk -f show.awk WRC+amo.steor-dmb.ld+dmb.sy.s > WRC+amo.steor-dmb.ld+dmb.sy.t && /bin/rm WRC+amo.steor-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+amo.steor-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+amo.steor-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S WRC+amo.steor-dmb.sy+dmb.sy.c && awk -f show.awk WRC+amo.steor-dmb.sy+dmb.sy.s > WRC+amo.steor-dmb.sy+dmb.sy.t && /bin/rm WRC+amo.steor-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+amo.stset-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+amo.stset-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+amo.stset-dmb.ld+dmb.sy.c && awk -f show.awk WRC+amo.stset-dmb.ld+dmb.sy.s > WRC+amo.stset-dmb.ld+dmb.sy.t && /bin/rm WRC+amo.stset-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+amo.stset-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+amo.stset-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S WRC+amo.stset-dmb.sy+dmb.sy.c && awk -f show.awk WRC+amo.stset-dmb.sy+dmb.sy.s > WRC+amo.stset-dmb.sy+dmb.sy.t && /bin/rm WRC+amo.stset-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+cas.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+cas.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+cas.zr-dmb.ld+dmb.sy.c && awk -f show.awk WRC+cas.zr-dmb.ld+dmb.sy.s > WRC+cas.zr-dmb.ld+dmb.sy.t && /bin/rm WRC+cas.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+cas.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+cas.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S WRC+cas.zr-dmb.sy+dmb.sy.c && awk -f show.awk WRC+cas.zr-dmb.sy+dmb.sy.s > WRC+cas.zr-dmb.sy+dmb.sy.t && /bin/rm WRC+cas.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+cas.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+cas.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+cas.zr-dsb.ld+dmb.sy.c && awk -f show.awk WRC+cas.zr-dsb.ld+dmb.sy.s > WRC+cas.zr-dsb.ld+dmb.sy.t && /bin/rm WRC+cas.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+cas.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+cas.zr-po+dmb.sy.c
$GCC $GCCOPTS -S WRC+cas.zr-po+dmb.sy.c && awk -f show.awk WRC+cas.zr-po+dmb.sy.s > WRC+cas.zr-po+dmb.sy.t && /bin/rm WRC+cas.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+casa.reg-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+casa.reg-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+casa.reg-dmb.ld+dmb.sy.c && awk -f show.awk WRC+casa.reg-dmb.ld+dmb.sy.s > WRC+casa.reg-dmb.ld+dmb.sy.t && /bin/rm WRC+casa.reg-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+casa.reg-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+casa.reg-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S WRC+casa.reg-dmb.sy+dmb.sy.c && awk -f show.awk WRC+casa.reg-dmb.sy+dmb.sy.s > WRC+casa.reg-dmb.sy+dmb.sy.t && /bin/rm WRC+casa.reg-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+casa.reg-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+casa.reg-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+casa.reg-dsb.ld+dmb.sy.c && awk -f show.awk WRC+casa.reg-dsb.ld+dmb.sy.s > WRC+casa.reg-dsb.ld+dmb.sy.t && /bin/rm WRC+casa.reg-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+casa.reg-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+casa.reg-po+dmb.sy.c
$GCC $GCCOPTS -S WRC+casa.reg-po+dmb.sy.c && awk -f show.awk WRC+casa.reg-po+dmb.sy.s > WRC+casa.reg-po+dmb.sy.t && /bin/rm WRC+casa.reg-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+casa.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+casa.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+casa.zr-dmb.ld+dmb.sy.c && awk -f show.awk WRC+casa.zr-dmb.ld+dmb.sy.s > WRC+casa.zr-dmb.ld+dmb.sy.t && /bin/rm WRC+casa.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+casa.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+casa.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S WRC+casa.zr-dmb.sy+dmb.sy.c && awk -f show.awk WRC+casa.zr-dmb.sy+dmb.sy.s > WRC+casa.zr-dmb.sy+dmb.sy.t && /bin/rm WRC+casa.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+casa.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+casa.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+casa.zr-dsb.ld+dmb.sy.c && awk -f show.awk WRC+casa.zr-dsb.ld+dmb.sy.s > WRC+casa.zr-dsb.ld+dmb.sy.t && /bin/rm WRC+casa.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+casa.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+casa.zr-po+dmb.sy.c
$GCC $GCCOPTS -S WRC+casa.zr-po+dmb.sy.c && awk -f show.awk WRC+casa.zr-po+dmb.sy.s > WRC+casa.zr-po+dmb.sy.t && /bin/rm WRC+casa.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ldadd.reg-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+ldadd.reg-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+ldadd.reg-dmb.ld+dmb.sy.c && awk -f show.awk WRC+ldadd.reg-dmb.ld+dmb.sy.s > WRC+ldadd.reg-dmb.ld+dmb.sy.t && /bin/rm WRC+ldadd.reg-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ldadd.reg-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+ldadd.reg-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S WRC+ldadd.reg-dmb.sy+dmb.sy.c && awk -f show.awk WRC+ldadd.reg-dmb.sy+dmb.sy.s > WRC+ldadd.reg-dmb.sy+dmb.sy.t && /bin/rm WRC+ldadd.reg-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ldadd.reg-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+ldadd.reg-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+ldadd.reg-dsb.ld+dmb.sy.c && awk -f show.awk WRC+ldadd.reg-dsb.ld+dmb.sy.s > WRC+ldadd.reg-dsb.ld+dmb.sy.t && /bin/rm WRC+ldadd.reg-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ldadd.reg-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+ldadd.reg-po+dmb.sy.c
$GCC $GCCOPTS -S WRC+ldadd.reg-po+dmb.sy.c && awk -f show.awk WRC+ldadd.reg-po+dmb.sy.s > WRC+ldadd.reg-po+dmb.sy.t && /bin/rm WRC+ldadd.reg-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ldadd.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+ldadd.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+ldadd.zr-dmb.ld+dmb.sy.c && awk -f show.awk WRC+ldadd.zr-dmb.ld+dmb.sy.s > WRC+ldadd.zr-dmb.ld+dmb.sy.t && /bin/rm WRC+ldadd.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ldadd.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+ldadd.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S WRC+ldadd.zr-dmb.sy+dmb.sy.c && awk -f show.awk WRC+ldadd.zr-dmb.sy+dmb.sy.s > WRC+ldadd.zr-dmb.sy+dmb.sy.t && /bin/rm WRC+ldadd.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ldadd.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+ldadd.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+ldadd.zr-dsb.ld+dmb.sy.c && awk -f show.awk WRC+ldadd.zr-dsb.ld+dmb.sy.s > WRC+ldadd.zr-dsb.ld+dmb.sy.t && /bin/rm WRC+ldadd.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ldadd.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+ldadd.zr-po+dmb.sy.c
$GCC $GCCOPTS -S WRC+ldadd.zr-po+dmb.sy.c && awk -f show.awk WRC+ldadd.zr-po+dmb.sy.s > WRC+ldadd.zr-po+dmb.sy.t && /bin/rm WRC+ldadd.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ldadda.reg-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+ldadda.reg-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+ldadda.reg-dmb.ld+dmb.sy.c && awk -f show.awk WRC+ldadda.reg-dmb.ld+dmb.sy.s > WRC+ldadda.reg-dmb.ld+dmb.sy.t && /bin/rm WRC+ldadda.reg-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ldadda.reg-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+ldadda.reg-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S WRC+ldadda.reg-dmb.sy+dmb.sy.c && awk -f show.awk WRC+ldadda.reg-dmb.sy+dmb.sy.s > WRC+ldadda.reg-dmb.sy+dmb.sy.t && /bin/rm WRC+ldadda.reg-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ldadda.reg-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+ldadda.reg-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+ldadda.reg-dsb.ld+dmb.sy.c && awk -f show.awk WRC+ldadda.reg-dsb.ld+dmb.sy.s > WRC+ldadda.reg-dsb.ld+dmb.sy.t && /bin/rm WRC+ldadda.reg-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ldadda.reg-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+ldadda.reg-po+dmb.sy.c
$GCC $GCCOPTS -S WRC+ldadda.reg-po+dmb.sy.c && awk -f show.awk WRC+ldadda.reg-po+dmb.sy.s > WRC+ldadda.reg-po+dmb.sy.t && /bin/rm WRC+ldadda.reg-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ldadda.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+ldadda.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+ldadda.zr-dmb.ld+dmb.sy.c && awk -f show.awk WRC+ldadda.zr-dmb.ld+dmb.sy.s > WRC+ldadda.zr-dmb.ld+dmb.sy.t && /bin/rm WRC+ldadda.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ldadda.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+ldadda.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S WRC+ldadda.zr-dmb.sy+dmb.sy.c && awk -f show.awk WRC+ldadda.zr-dmb.sy+dmb.sy.s > WRC+ldadda.zr-dmb.sy+dmb.sy.t && /bin/rm WRC+ldadda.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ldadda.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+ldadda.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+ldadda.zr-dsb.ld+dmb.sy.c && awk -f show.awk WRC+ldadda.zr-dsb.ld+dmb.sy.s > WRC+ldadda.zr-dsb.ld+dmb.sy.t && /bin/rm WRC+ldadda.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ldadda.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+ldadda.zr-po+dmb.sy.c
$GCC $GCCOPTS -S WRC+ldadda.zr-po+dmb.sy.c && awk -f show.awk WRC+ldadda.zr-po+dmb.sy.s > WRC+ldadda.zr-po+dmb.sy.t && /bin/rm WRC+ldadda.zr-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+staddl-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+staddl-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+staddl-dmb.ld+dmb.sy.c && awk -f show.awk WRC+staddl-dmb.ld+dmb.sy.s > WRC+staddl-dmb.ld+dmb.sy.t && /bin/rm WRC+staddl-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+staddl-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+staddl-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S WRC+staddl-dmb.sy+dmb.sy.c && awk -f show.awk WRC+staddl-dmb.sy+dmb.sy.s > WRC+staddl-dmb.sy+dmb.sy.t && /bin/rm WRC+staddl-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+staddl-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+staddl-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+staddl-dsb.ld+dmb.sy.c && awk -f show.awk WRC+staddl-dsb.ld+dmb.sy.s > WRC+staddl-dsb.ld+dmb.sy.t && /bin/rm WRC+staddl-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+staddl-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+staddl-po+dmb.sy.c
$GCC $GCCOPTS -S WRC+staddl-po+dmb.sy.c && awk -f show.awk WRC+staddl-po+dmb.sy.s > WRC+staddl-po+dmb.sy.t && /bin/rm WRC+staddl-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+swpa.zr-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+swpa.zr-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+swpa.zr-dmb.ld+dmb.sy.c && awk -f show.awk WRC+swpa.zr-dmb.ld+dmb.sy.s > WRC+swpa.zr-dmb.ld+dmb.sy.t && /bin/rm WRC+swpa.zr-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+swpa.zr-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+swpa.zr-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S WRC+swpa.zr-dmb.sy+dmb.sy.c && awk -f show.awk WRC+swpa.zr-dmb.sy+dmb.sy.s > WRC+swpa.zr-dmb.sy+dmb.sy.t && /bin/rm WRC+swpa.zr-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+swpa.zr-dsb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+swpa.zr-dsb.ld+dmb.sy.c
$GCC $GCCOPTS -S WRC+swpa.zr-dsb.ld+dmb.sy.c && awk -f show.awk WRC+swpa.zr-dsb.ld+dmb.sy.s > WRC+swpa.zr-dsb.ld+dmb.sy.t && /bin/rm WRC+swpa.zr-dsb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+swpa.zr-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+swpa.zr-po+dmb.sy.c
$GCC $GCCOPTS -S WRC+swpa.zr-po+dmb.sy.c && awk -f show.awk WRC+swpa.zr-po+dmb.sy.s > WRC+swpa.zr-po+dmb.sy.t && /bin/rm WRC+swpa.zr-po+dmb.sy.s
