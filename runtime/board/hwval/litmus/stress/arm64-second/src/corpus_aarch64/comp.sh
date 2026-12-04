#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sy+po.c
$GCC $GCCOPTS -S 2+2W+dmb.sy+po.c && awk -f show.awk 2+2W+dmb.sy+po.s > 2+2W+dmb.sy+po.t && /bin/rm 2+2W+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sys.c
$GCC $GCCOPTS -S 2+2W+dmb.sys.c && awk -f show.awk 2+2W+dmb.sys.s > 2+2W+dmb.sys.t && /bin/rm 2+2W+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W.exe affinity.o outs.o utils.o litmus_rand.o 2+2W.c
$GCC $GCCOPTS -S 2+2W.c && awk -f show.awk 2+2W.s > 2+2W.t && /bin/rm 2+2W.s
$GCC $GCCOPTS $LINKOPTS -o CAS+data1.exe affinity.o outs.o utils.o litmus_rand.o CAS+data1.c
$GCC $GCCOPTS -S CAS+data1.c && awk -f show.awk CAS+data1.s > CAS+data1.t && /bin/rm CAS+data1.s
$GCC $GCCOPTS $LINKOPTS -o CAS+data2.exe affinity.o outs.o utils.o litmus_rand.o CAS+data2.c
$GCC $GCCOPTS -S CAS+data2.c && awk -f show.awk CAS+data2.s > CAS+data2.t && /bin/rm CAS+data2.s
$GCC $GCCOPTS $LINKOPTS -o LB+BEQ4.exe affinity.o outs.o utils.o litmus_rand.o LB+BEQ4.c
$GCC $GCCOPTS -S LB+BEQ4.c && awk -f show.awk LB+BEQ4.s > LB+BEQ4.t && /bin/rm LB+BEQ4.s
$GCC $GCCOPTS $LINKOPTS -o LB+CAS-rfi-ctrl+DMBSY.exe affinity.o outs.o utils.o litmus_rand.o LB+CAS-rfi-ctrl+DMBSY.c
$GCC $GCCOPTS -S LB+CAS-rfi-ctrl+DMBSY.c && awk -f show.awk LB+CAS-rfi-ctrl+DMBSY.s > LB+CAS-rfi-ctrl+DMBSY.t && /bin/rm LB+CAS-rfi-ctrl+DMBSY.s
$GCC $GCCOPTS $LINKOPTS -o LB+CSEL4.exe affinity.o outs.o utils.o litmus_rand.o LB+CSEL4.c
$GCC $GCCOPTS -S LB+CSEL4.c && awk -f show.awk LB+CSEL4.s > LB+CSEL4.t && /bin/rm LB+CSEL4.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+data-amo.swp.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+data-amo.swp.c
$GCC $GCCOPTS -S LB+dmb.sy+data-amo.swp.c && awk -f show.awk LB+dmb.sy+data-amo.swp.s > LB+dmb.sy+data-amo.swp.t && /bin/rm LB+dmb.sy+data-amo.swp.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+po.c
$GCC $GCCOPTS -S LB+dmb.sy+po.c && awk -f show.awk LB+dmb.sy+po.s > LB+dmb.sy+po.t && /bin/rm LB+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sys.c
$GCC $GCCOPTS -S LB+dmb.sys.c && awk -f show.awk LB+dmb.sys.s > LB+dmb.sys.t && /bin/rm LB+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o LB+rel+BEQ.exe affinity.o outs.o utils.o litmus_rand.o LB+rel+BEQ.c
$GCC $GCCOPTS -S LB+rel+BEQ.c && awk -f show.awk LB+rel+BEQ.s > LB+rel+BEQ.t && /bin/rm LB+rel+BEQ.s
$GCC $GCCOPTS $LINKOPTS -o LB+rel+BEQ2.exe affinity.o outs.o utils.o litmus_rand.o LB+rel+BEQ2.c
$GCC $GCCOPTS -S LB+rel+BEQ2.c && awk -f show.awk LB+rel+BEQ2.s > LB+rel+BEQ2.t && /bin/rm LB+rel+BEQ2.s
$GCC $GCCOPTS $LINKOPTS -o LB+rel+BEQ3.exe affinity.o outs.o utils.o litmus_rand.o LB+rel+BEQ3.c
$GCC $GCCOPTS -S LB+rel+BEQ3.c && awk -f show.awk LB+rel+BEQ3.s > LB+rel+BEQ3.t && /bin/rm LB+rel+BEQ3.s
$GCC $GCCOPTS $LINKOPTS -o LB+rel+CAS.exe affinity.o outs.o utils.o litmus_rand.o LB+rel+CAS.c
$GCC $GCCOPTS -S LB+rel+CAS.c && awk -f show.awk LB+rel+CAS.s > LB+rel+CAS.t && /bin/rm LB+rel+CAS.s
$GCC $GCCOPTS $LINKOPTS -o LB+rel+CSEL.exe affinity.o outs.o utils.o litmus_rand.o LB+rel+CSEL.c
$GCC $GCCOPTS -S LB+rel+CSEL.c && awk -f show.awk LB+rel+CSEL.s > LB+rel+CSEL.t && /bin/rm LB+rel+CSEL.s
$GCC $GCCOPTS $LINKOPTS -o LB+rel+CSEL2.exe affinity.o outs.o utils.o litmus_rand.o LB+rel+CSEL2.c
$GCC $GCCOPTS -S LB+rel+CSEL2.c && awk -f show.awk LB+rel+CSEL2.s > LB+rel+CSEL2.t && /bin/rm LB+rel+CSEL2.s
$GCC $GCCOPTS $LINKOPTS -o LB+rel+CSEL3.exe affinity.o outs.o utils.o litmus_rand.o LB+rel+CSEL3.c
$GCC $GCCOPTS -S LB+rel+CSEL3.c && awk -f show.awk LB+rel+CSEL3.s > LB+rel+CSEL3.t && /bin/rm LB+rel+CSEL3.s
$GCC $GCCOPTS $LINKOPTS -o LB.exe affinity.o outs.o utils.o litmus_rand.o LB.c
$GCC $GCCOPTS -S LB.c && awk -f show.awk LB.s > LB.t && /bin/rm LB.s
$GCC $GCCOPTS $LINKOPTS -o MP+CAS-rfi-ctrl+acq.exe affinity.o outs.o utils.o litmus_rand.o MP+CAS-rfi-ctrl+acq.c
$GCC $GCCOPTS -S MP+CAS-rfi-ctrl+acq.c && awk -f show.awk MP+CAS-rfi-ctrl+acq.s > MP+CAS-rfi-ctrl+acq.t && /bin/rm MP+CAS-rfi-ctrl+acq.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+po.c
$GCC $GCCOPTS -S MP+dmb.sy+po.c && awk -f show.awk MP+dmb.sy+po.s > MP+dmb.sy+po.t && /bin/rm MP+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sys.c
$GCC $GCCOPTS -S MP+dmb.sys.c && awk -f show.awk MP+dmb.sys.s > MP+dmb.sys.t && /bin/rm MP+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+po+dmb.sy.c
$GCC $GCCOPTS -S MP+po+dmb.sy.c && awk -f show.awk MP+po+dmb.sy.s > MP+po+dmb.sy.t && /bin/rm MP+po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+rel+CAS-addr.exe affinity.o outs.o utils.o litmus_rand.o MP+rel+CAS-addr.c
$GCC $GCCOPTS -S MP+rel+CAS-addr.c && awk -f show.awk MP+rel+CAS-addr.s > MP+rel+CAS-addr.t && /bin/rm MP+rel+CAS-addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+rel+CAS-ok-MRs-addr.exe affinity.o outs.o utils.o litmus_rand.o MP+rel+CAS-ok-MRs-addr.c
$GCC $GCCOPTS -S MP+rel+CAS-ok-MRs-addr.c && awk -f show.awk MP+rel+CAS-ok-MRs-addr.s > MP+rel+CAS-ok-MRs-addr.t && /bin/rm MP+rel+CAS-ok-MRs-addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+rel+CAS-ok-RsRs-addr.exe affinity.o outs.o utils.o litmus_rand.o MP+rel+CAS-ok-RsRs-addr.c
$GCC $GCCOPTS -S MP+rel+CAS-ok-RsRs-addr.c && awk -f show.awk MP+rel+CAS-ok-RsRs-addr.s > MP+rel+CAS-ok-RsRs-addr.t && /bin/rm MP+rel+CAS-ok-RsRs-addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+rel+CAS-ok-bothRs-addr.exe affinity.o outs.o utils.o litmus_rand.o MP+rel+CAS-ok-bothRs-addr.c
$GCC $GCCOPTS -S MP+rel+CAS-ok-bothRs-addr.c && awk -f show.awk MP+rel+CAS-ok-bothRs-addr.s > MP+rel+CAS-ok-bothRs-addr.t && /bin/rm MP+rel+CAS-ok-bothRs-addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+rel+acq.exe affinity.o outs.o utils.o litmus_rand.o MP+rel+acq.c
$GCC $GCCOPTS -S MP+rel+acq.c && awk -f show.awk MP+rel+acq.s > MP+rel+acq.t && /bin/rm MP+rel+acq.s
$GCC $GCCOPTS $LINKOPTS -o MP+rel+addr-lrs-acq.exe affinity.o outs.o utils.o litmus_rand.o MP+rel+addr-lrs-acq.c
$GCC $GCCOPTS -S MP+rel+addr-lrs-acq.c && awk -f show.awk MP+rel+addr-lrs-acq.s > MP+rel+addr-lrs-acq.t && /bin/rm MP+rel+addr-lrs-acq.s
$GCC $GCCOPTS $LINKOPTS -o MP+rel+addr-po-loc-addr.exe affinity.o outs.o utils.o litmus_rand.o MP+rel+addr-po-loc-addr.c
$GCC $GCCOPTS -S MP+rel+addr-po-loc-addr.c && awk -f show.awk MP+rel+addr-po-loc-addr.s > MP+rel+addr-po-loc-addr.t && /bin/rm MP+rel+addr-po-loc-addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+rel+ctrl-lrs-acq.exe affinity.o outs.o utils.o litmus_rand.o MP+rel+ctrl-lrs-acq.c
$GCC $GCCOPTS -S MP+rel+ctrl-lrs-acq.c && awk -f show.awk MP+rel+ctrl-lrs-acq.s > MP+rel+ctrl-lrs-acq.t && /bin/rm MP+rel+ctrl-lrs-acq.s
$GCC $GCCOPTS $LINKOPTS -o MP+rel+data-lrs-acq.exe affinity.o outs.o utils.o litmus_rand.o MP+rel+data-lrs-acq.c
$GCC $GCCOPTS -S MP+rel+data-lrs-acq.c && awk -f show.awk MP+rel+data-lrs-acq.s > MP+rel+data-lrs-acq.t && /bin/rm MP+rel+data-lrs-acq.s
$GCC $GCCOPTS $LINKOPTS -o MP+rel+rmw-lrs-acq.exe affinity.o outs.o utils.o litmus_rand.o MP+rel+rmw-lrs-acq.c
$GCC $GCCOPTS -S MP+rel+rmw-lrs-acq.c && awk -f show.awk MP+rel+rmw-lrs-acq.s > MP+rel+rmw-lrs-acq.t && /bin/rm MP+rel+rmw-lrs-acq.s
$GCC $GCCOPTS $LINKOPTS -o MP+rel+swp-acq.exe affinity.o outs.o utils.o litmus_rand.o MP+rel+swp-acq.c
$GCC $GCCOPTS -S MP+rel+swp-acq.c && awk -f show.awk MP+rel+swp-acq.s > MP+rel+swp-acq.t && /bin/rm MP+rel+swp-acq.s
$GCC $GCCOPTS $LINKOPTS -o MP.exe affinity.o outs.o utils.o litmus_rand.o MP.c
$GCC $GCCOPTS -S MP.c && awk -f show.awk MP.s > MP.t && /bin/rm MP.s
$GCC $GCCOPTS $LINKOPTS -o R+CAS+DMBLD.exe affinity.o outs.o utils.o litmus_rand.o R+CAS+DMBLD.c
$GCC $GCCOPTS -S R+CAS+DMBLD.c && awk -f show.awk R+CAS+DMBLD.s > R+CAS+DMBLD.t && /bin/rm R+CAS+DMBLD.s
$GCC $GCCOPTS $LINKOPTS -o R+CAS-rfi-ctrl+DMBST.exe affinity.o outs.o utils.o litmus_rand.o R+CAS-rfi-ctrl+DMBST.c
$GCC $GCCOPTS -S R+CAS-rfi-ctrl+DMBST.c && awk -f show.awk R+CAS-rfi-ctrl+DMBST.s > R+CAS-rfi-ctrl+DMBST.t && /bin/rm R+CAS-rfi-ctrl+DMBST.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+po.c
$GCC $GCCOPTS -S R+dmb.sy+po.c && awk -f show.awk R+dmb.sy+po.s > R+dmb.sy+po.t && /bin/rm R+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sys.c
$GCC $GCCOPTS -S R+dmb.sys.c && awk -f show.awk R+dmb.sys.s > R+dmb.sys.t && /bin/rm R+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o R+po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+po+dmb.sy.c
$GCC $GCCOPTS -S R+po+dmb.sy.c && awk -f show.awk R+po+dmb.sy.s > R+po+dmb.sy.t && /bin/rm R+po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R.exe affinity.o outs.o utils.o litmus_rand.o R.c
$GCC $GCCOPTS -S R.c && awk -f show.awk R.s > R.t && /bin/rm R.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+po.c
$GCC $GCCOPTS -S S+dmb.sy+po.c && awk -f show.awk S+dmb.sy+po.s > S+dmb.sy+po.t && /bin/rm S+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sys.c
$GCC $GCCOPTS -S S+dmb.sys.c && awk -f show.awk S+dmb.sys.s > S+dmb.sys.t && /bin/rm S+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o S+po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+po+dmb.sy.c
$GCC $GCCOPTS -S S+po+dmb.sy.c && awk -f show.awk S+po+dmb.sy.s > S+po+dmb.sy.t && /bin/rm S+po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S.exe affinity.o outs.o utils.o litmus_rand.o S.c
$GCC $GCCOPTS -S S.c && awk -f show.awk S.s > S.t && /bin/rm S.s
$GCC $GCCOPTS $LINKOPTS -o SB+CAS-rfi-addr+DMBSY.exe affinity.o outs.o utils.o litmus_rand.o SB+CAS-rfi-addr+DMBSY.c
$GCC $GCCOPTS -S SB+CAS-rfi-addr+DMBSY.c && awk -f show.awk SB+CAS-rfi-addr+DMBSY.s > SB+CAS-rfi-addr+DMBSY.t && /bin/rm SB+CAS-rfi-addr+DMBSY.s
$GCC $GCCOPTS $LINKOPTS -o SB+SWP-rfi-addr+DMBSY.exe affinity.o outs.o utils.o litmus_rand.o SB+SWP-rfi-addr+DMBSY.c
$GCC $GCCOPTS -S SB+SWP-rfi-addr+DMBSY.c && awk -f show.awk SB+SWP-rfi-addr+DMBSY.s > SB+SWP-rfi-addr+DMBSY.t && /bin/rm SB+SWP-rfi-addr+DMBSY.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sy+po.c
$GCC $GCCOPTS -S SB+dmb.sy+po.c && awk -f show.awk SB+dmb.sy+po.s > SB+dmb.sy+po.t && /bin/rm SB+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sy+rel-acq.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sy+rel-acq.c
$GCC $GCCOPTS -S SB+dmb.sy+rel-acq.c && awk -f show.awk SB+dmb.sy+rel-acq.s > SB+dmb.sy+rel-acq.t && /bin/rm SB+dmb.sy+rel-acq.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sys.c
$GCC $GCCOPTS -S SB+dmb.sys.c && awk -f show.awk SB+dmb.sys.s > SB+dmb.sys.t && /bin/rm SB+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o SB.exe affinity.o outs.o utils.o litmus_rand.o SB.c
$GCC $GCCOPTS -S SB.c && awk -f show.awk SB.s > SB.t && /bin/rm SB.s
$GCC $GCCOPTS $LINKOPTS -o STABLE.exe affinity.o outs.o utils.o litmus_rand.o STABLE.c
$GCC $GCCOPTS -S STABLE.c && awk -f show.awk STABLE.s > STABLE.t && /bin/rm STABLE.s
