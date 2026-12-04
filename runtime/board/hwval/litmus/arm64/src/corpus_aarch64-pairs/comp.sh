#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o 2+2Wpa+dmb.sy+dmb.syppa.exe affinity.o outs.o utils.o litmus_rand.o 2+2Wpa+dmb.sy+dmb.syppa.c
$GCC $GCCOPTS -S 2+2Wpa+dmb.sy+dmb.syppa.c && awk -f show.awk 2+2Wpa+dmb.sy+dmb.syppa.s > 2+2Wpa+dmb.sy+dmb.syppa.t && /bin/rm 2+2Wpa+dmb.sy+dmb.syppa.s
$GCC $GCCOPTS $LINKOPTS -o 2+2Wpa+dmb.sy+poppa.exe affinity.o outs.o utils.o litmus_rand.o 2+2Wpa+dmb.sy+poppa.c
$GCC $GCCOPTS -S 2+2Wpa+dmb.sy+poppa.c && awk -f show.awk 2+2Wpa+dmb.sy+poppa.s > 2+2Wpa+dmb.sy+poppa.t && /bin/rm 2+2Wpa+dmb.sy+poppa.s
$GCC $GCCOPTS $LINKOPTS -o CAS-fail-wb-co.exe affinity.o outs.o utils.o litmus_rand.o CAS-fail-wb-co.c
$GCC $GCCOPTS -S CAS-fail-wb-co.c && awk -f show.awk CAS-fail-wb-co.s > CAS-fail-wb-co.t && /bin/rm CAS-fail-wb-co.s
$GCC $GCCOPTS $LINKOPTS -o CAS-fail-wb-coWW.exe affinity.o outs.o utils.o litmus_rand.o CAS-fail-wb-coWW.c
$GCC $GCCOPTS -S CAS-fail-wb-coWW.c && awk -f show.awk CAS-fail-wb-coWW.s > CAS-fail-wb-coWW.t && /bin/rm CAS-fail-wb-coWW.s
$GCC $GCCOPTS $LINKOPTS -o CAS-fail-wb-dep.exe affinity.o outs.o utils.o litmus_rand.o CAS-fail-wb-dep.c
$GCC $GCCOPTS -S CAS-fail-wb-dep.c && awk -f show.awk CAS-fail-wb-dep.s > CAS-fail-wb-dep.t && /bin/rm CAS-fail-wb-dep.s
$GCC $GCCOPTS $LINKOPTS -o CAS-fail-wb-mp.exe affinity.o outs.o utils.o litmus_rand.o CAS-fail-wb-mp.c
$GCC $GCCOPTS -S CAS-fail-wb-mp.c && awk -f show.awk CAS-fail-wb-mp.s > CAS-fail-wb-mp.t && /bin/rm CAS-fail-wb-mp.s
$GCC $GCCOPTS $LINKOPTS -o CASL-fail-wb-rel.exe affinity.o outs.o utils.o litmus_rand.o CASL-fail-wb-rel.c
$GCC $GCCOPTS -S CASL-fail-wb-rel.c && awk -f show.awk CASL-fail-wb-rel.s > CASL-fail-wb-rel.t && /bin/rm CASL-fail-wb-rel.s
$GCC $GCCOPTS $LINKOPTS -o CASP-fail-W.exe affinity.o outs.o utils.o litmus_rand.o CASP-fail-W.c
$GCC $GCCOPTS -S CASP-fail-W.c && awk -f show.awk CASP-fail-W.s > CASP-fail-W.t && /bin/rm CASP-fail-W.s
$GCC $GCCOPTS $LINKOPTS -o CASP-fail-wb-co.exe affinity.o outs.o utils.o litmus_rand.o CASP-fail-wb-co.c
$GCC $GCCOPTS -S CASP-fail-wb-co.c && awk -f show.awk CASP-fail-wb-co.s > CASP-fail-wb-co.t && /bin/rm CASP-fail-wb-co.s
$GCC $GCCOPTS $LINKOPTS -o CASP-i128.exe affinity.o outs.o utils.o litmus_rand.o CASP-i128.c
$GCC $GCCOPTS -S CASP-i128.c && awk -f show.awk CASP-i128.s > CASP-i128.t && /bin/rm CASP-i128.s
$GCC $GCCOPTS $LINKOPTS -o CASPAL-SB.exe affinity.o outs.o utils.o litmus_rand.o CASPAL-SB.c
$GCC $GCCOPTS -S CASPAL-SB.c && awk -f show.awk CASPAL-SB.s > CASPAL-SB.t && /bin/rm CASPAL-SB.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-stxr.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-stxr.c
$GCC $GCCOPTS -S LB+addr-stxr.c && awk -f show.awk LB+addr-stxr.s > LB+addr-stxr.t && /bin/rm LB+addr-stxr.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-cas.exe affinity.o outs.o utils.o litmus_rand.o LB+data-cas.c
$GCC $GCCOPTS -S LB+data-cas.c && awk -f show.awk LB+data-cas.s > LB+data-cas.t && /bin/rm LB+data-cas.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-casp.exe affinity.o outs.o utils.o litmus_rand.o LB+data-casp.c
$GCC $GCCOPTS -S LB+data-casp.c && awk -f show.awk LB+data-casp.s > LB+data-casp.t && /bin/rm LB+data-casp.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-stlxr.exe affinity.o outs.o utils.o litmus_rand.o LB+data-stlxr.c
$GCC $GCCOPTS -S LB+data-stlxr.c && awk -f show.awk LB+data-stlxr.s > LB+data-stlxr.t && /bin/rm LB+data-stlxr.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-stp-arr.exe affinity.o outs.o utils.o litmus_rand.o LB+data-stp-arr.c
$GCC $GCCOPTS -S LB+data-stp-arr.c && awk -f show.awk LB+data-stp-arr.s > LB+data-stp-arr.t && /bin/rm LB+data-stp-arr.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-swp.exe affinity.o outs.o utils.o litmus_rand.o LB+data-swp.c
$GCC $GCCOPTS -S LB+data-swp.c && awk -f show.awk LB+data-swp.s > LB+data-swp.t && /bin/rm LB+data-swp.s
$GCC $GCCOPTS $LINKOPTS -o LB+fdata-stp-arr.exe affinity.o outs.o utils.o litmus_rand.o LB+fdata-stp-arr.c
$GCC $GCCOPTS -S LB+fdata-stp-arr.c && awk -f show.awk LB+fdata-stp-arr.s > LB+fdata-stp-arr.t && /bin/rm LB+fdata-stp-arr.s
$GCC $GCCOPTS $LINKOPTS -o LB+fdata-str.exe affinity.o outs.o utils.o litmus_rand.o LB+fdata-str.c
$GCC $GCCOPTS -S LB+fdata-str.c && awk -f show.awk LB+fdata-str.s > LB+fdata-str.t && /bin/rm LB+fdata-str.s
$GCC $GCCOPTS $LINKOPTS -o LB+fdata-stxp-arr.exe affinity.o outs.o utils.o litmus_rand.o LB+fdata-stxp-arr.c
$GCC $GCCOPTS -S LB+fdata-stxp-arr.c && awk -f show.awk LB+fdata-stxp-arr.s > LB+fdata-stxp-arr.t && /bin/rm LB+fdata-stxp-arr.s
$GCC $GCCOPTS $LINKOPTS -o LB+fdata-stxp-i128.exe affinity.o outs.o utils.o litmus_rand.o LB+fdata-stxp-i128.c
$GCC $GCCOPTS -S LB+fdata-stxp-i128.c && awk -f show.awk LB+fdata-stxp-i128.s > LB+fdata-stxp-i128.t && /bin/rm LB+fdata-stxp-i128.s
$GCC $GCCOPTS $LINKOPTS -o LB+fdata-stxr.exe affinity.o outs.o utils.o litmus_rand.o LB+fdata-stxr.c
$GCC $GCCOPTS -S LB+fdata-stxr.c && awk -f show.awk LB+fdata-stxr.s > LB+fdata-stxr.t && /bin/rm LB+fdata-stxr.s
$GCC $GCCOPTS $LINKOPTS -o LB+po-stxp-i128.exe affinity.o outs.o utils.o litmus_rand.o LB+po-stxp-i128.c
$GCC $GCCOPTS -S LB+po-stxp-i128.c && awk -f show.awk LB+po-stxp-i128.s > LB+po-stxp-i128.t && /bin/rm LB+po-stxp-i128.s
$GCC $GCCOPTS $LINKOPTS -o LBpa+dmb.sy+dmb.syppa.exe affinity.o outs.o utils.o litmus_rand.o LBpa+dmb.sy+dmb.syppa.c
$GCC $GCCOPTS -S LBpa+dmb.sy+dmb.syppa.c && awk -f show.awk LBpa+dmb.sy+dmb.syppa.s > LBpa+dmb.sy+dmb.syppa.t && /bin/rm LBpa+dmb.sy+dmb.syppa.s
$GCC $GCCOPTS $LINKOPTS -o LBpa+dmb.sy+poppa.exe affinity.o outs.o utils.o litmus_rand.o LBpa+dmb.sy+poppa.c
$GCC $GCCOPTS -S LBpa+dmb.sy+poppa.c && awk -f show.awk LBpa+dmb.sy+poppa.s > LBpa+dmb.sy+poppa.t && /bin/rm LBpa+dmb.sy+poppa.s
$GCC $GCCOPTS $LINKOPTS -o LBpa+dmb.syppa+po.exe affinity.o outs.o utils.o litmus_rand.o LBpa+dmb.syppa+po.c
$GCC $GCCOPTS -S LBpa+dmb.syppa+po.c && awk -f show.awk LBpa+dmb.syppa+po.s > LBpa+dmb.syppa+po.t && /bin/rm LBpa+dmb.syppa+po.s
$GCC $GCCOPTS $LINKOPTS -o LBpa+po+poppa.exe affinity.o outs.o utils.o litmus_rand.o LBpa+po+poppa.c
$GCC $GCCOPTS -S LBpa+po+poppa.c && awk -f show.awk LBpa+po+poppa.s > LBpa+po+poppa.t && /bin/rm LBpa+po+poppa.s
$GCC $GCCOPTS $LINKOPTS -o LDAXP-STLXP-i128-MP.exe affinity.o outs.o utils.o litmus_rand.o LDAXP-STLXP-i128-MP.c
$GCC $GCCOPTS -S LDAXP-STLXP-i128-MP.c && awk -f show.awk LDAXP-STLXP-i128-MP.s > LDAXP-STLXP-i128-MP.t && /bin/rm LDAXP-STLXP-i128-MP.s
$GCC $GCCOPTS $LINKOPTS -o LDXP-STXP-i128-2thr.exe affinity.o outs.o utils.o litmus_rand.o LDXP-STXP-i128-2thr.c
$GCC $GCCOPTS -S LDXP-STXP-i128-2thr.c && awk -f show.awk LDXP-STXP-i128-2thr.s > LDXP-STXP-i128-2thr.t && /bin/rm LDXP-STXP-i128-2thr.s
$GCC $GCCOPTS $LINKOPTS -o LDXP-W-i64.exe affinity.o outs.o utils.o litmus_rand.o LDXP-W-i64.c
$GCC $GCCOPTS -S LDXP-W-i64.c && awk -f show.awk LDXP-W-i64.s > LDXP-W-i64.t && /bin/rm LDXP-W-i64.s
$GCC $GCCOPTS $LINKOPTS -o MIX-i128-ldxp-str.exe affinity.o outs.o utils.o litmus_rand.o MIX-i128-ldxp-str.c
$GCC $GCCOPTS -S MIX-i128-ldxp-str.c && awk -f show.awk MIX-i128-ldxp-str.s > MIX-i128-ldxp-str.t && /bin/rm MIX-i128-ldxp-str.s
$GCC $GCCOPTS $LINKOPTS -o MIX-i128-stxp-ldr.exe affinity.o outs.o utils.o litmus_rand.o MIX-i128-stxp-ldr.c
$GCC $GCCOPTS -S MIX-i128-stxp-ldr.c && awk -f show.awk MIX-i128-stxp-ldr.s > MIX-i128-stxp-ldr.t && /bin/rm MIX-i128-stxp-ldr.s
$GCC $GCCOPTS $LINKOPTS -o MP+casp+dmb.sy-wr01.exe affinity.o outs.o utils.o litmus_rand.o MP+casp+dmb.sy-wr01.c
$GCC $GCCOPTS -S MP+casp+dmb.sy-wr01.c && awk -f show.awk MP+casp+dmb.sy-wr01.s > MP+casp+dmb.sy-wr01.t && /bin/rm MP+casp+dmb.sy-wr01.s
$GCC $GCCOPTS $LINKOPTS -o MP+casp+dmb.sy-wr10.exe affinity.o outs.o utils.o litmus_rand.o MP+casp+dmb.sy-wr10.c
$GCC $GCCOPTS -S MP+casp+dmb.sy-wr10.c && awk -f show.awk MP+casp+dmb.sy-wr10.s > MP+casp+dmb.sy-wr10.t && /bin/rm MP+casp+dmb.sy-wr10.s
$GCC $GCCOPTS $LINKOPTS -o MP+caspa+dmb.sy-wr01.exe affinity.o outs.o utils.o litmus_rand.o MP+caspa+dmb.sy-wr01.c
$GCC $GCCOPTS -S MP+caspa+dmb.sy-wr01.c && awk -f show.awk MP+caspa+dmb.sy-wr01.s > MP+caspa+dmb.sy-wr01.t && /bin/rm MP+caspa+dmb.sy-wr01.s
$GCC $GCCOPTS $LINKOPTS -o MP+caspa+dmb.sy-wr10.exe affinity.o outs.o utils.o litmus_rand.o MP+caspa+dmb.sy-wr10.c
$GCC $GCCOPTS -S MP+caspa+dmb.sy-wr10.c && awk -f show.awk MP+caspa+dmb.sy-wr10.s > MP+caspa+dmb.sy-wr10.t && /bin/rm MP+caspa+dmb.sy-wr10.s
$GCC $GCCOPTS $LINKOPTS -o MP+caspal+dmb.sy-wr01.exe affinity.o outs.o utils.o litmus_rand.o MP+caspal+dmb.sy-wr01.c
$GCC $GCCOPTS -S MP+caspal+dmb.sy-wr01.c && awk -f show.awk MP+caspal+dmb.sy-wr01.s > MP+caspal+dmb.sy-wr01.t && /bin/rm MP+caspal+dmb.sy-wr01.s
$GCC $GCCOPTS $LINKOPTS -o MP+caspal+dmb.sy-wr10.exe affinity.o outs.o utils.o litmus_rand.o MP+caspal+dmb.sy-wr10.c
$GCC $GCCOPTS -S MP+caspal+dmb.sy-wr10.c && awk -f show.awk MP+caspal+dmb.sy-wr10.s > MP+caspal+dmb.sy-wr10.t && /bin/rm MP+caspal+dmb.sy-wr10.s
$GCC $GCCOPTS $LINKOPTS -o MP+caspl+dmb.sy-wr01.exe affinity.o outs.o utils.o litmus_rand.o MP+caspl+dmb.sy-wr01.c
$GCC $GCCOPTS -S MP+caspl+dmb.sy-wr01.c && awk -f show.awk MP+caspl+dmb.sy-wr01.s > MP+caspl+dmb.sy-wr01.t && /bin/rm MP+caspl+dmb.sy-wr01.s
$GCC $GCCOPTS $LINKOPTS -o MP+caspl+dmb.sy-wr10.exe affinity.o outs.o utils.o litmus_rand.o MP+caspl+dmb.sy-wr10.c
$GCC $GCCOPTS -S MP+caspl+dmb.sy-wr10.c && awk -f show.awk MP+caspl+dmb.sy-wr10.s > MP+caspl+dmb.sy-wr10.t && /bin/rm MP+caspl+dmb.sy-wr10.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casp-rd01.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casp-rd01.c
$GCC $GCCOPTS -S MP+dmb.sy+casp-rd01.c && awk -f show.awk MP+dmb.sy+casp-rd01.s > MP+dmb.sy+casp-rd01.t && /bin/rm MP+dmb.sy+casp-rd01.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+casp-rd10.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+casp-rd10.c
$GCC $GCCOPTS -S MP+dmb.sy+casp-rd10.c && awk -f show.awk MP+dmb.sy+casp-rd10.s > MP+dmb.sy+casp-rd10.t && /bin/rm MP+dmb.sy+casp-rd10.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+caspa-rd01.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+caspa-rd01.c
$GCC $GCCOPTS -S MP+dmb.sy+caspa-rd01.c && awk -f show.awk MP+dmb.sy+caspa-rd01.s > MP+dmb.sy+caspa-rd01.t && /bin/rm MP+dmb.sy+caspa-rd01.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+caspa-rd10.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+caspa-rd10.c
$GCC $GCCOPTS -S MP+dmb.sy+caspa-rd10.c && awk -f show.awk MP+dmb.sy+caspa-rd10.s > MP+dmb.sy+caspa-rd10.t && /bin/rm MP+dmb.sy+caspa-rd10.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+caspal-rd01.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+caspal-rd01.c
$GCC $GCCOPTS -S MP+dmb.sy+caspal-rd01.c && awk -f show.awk MP+dmb.sy+caspal-rd01.s > MP+dmb.sy+caspal-rd01.t && /bin/rm MP+dmb.sy+caspal-rd01.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+caspal-rd10.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+caspal-rd10.c
$GCC $GCCOPTS -S MP+dmb.sy+caspal-rd10.c && awk -f show.awk MP+dmb.sy+caspal-rd10.s > MP+dmb.sy+caspal-rd10.t && /bin/rm MP+dmb.sy+caspal-rd10.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+caspl-rd01.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+caspl-rd01.c
$GCC $GCCOPTS -S MP+dmb.sy+caspl-rd01.c && awk -f show.awk MP+dmb.sy+caspl-rd01.s > MP+dmb.sy+caspl-rd01.t && /bin/rm MP+dmb.sy+caspl-rd01.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+caspl-rd10.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+caspl-rd10.c
$GCC $GCCOPTS -S MP+dmb.sy+caspl-rd10.c && awk -f show.awk MP+dmb.sy+caspl-rd10.s > MP+dmb.sy+caspl-rd10.t && /bin/rm MP+dmb.sy+caspl-rd10.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldaxp-arr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldaxp-arr.c
$GCC $GCCOPTS -S MP+dmb.sy+ldaxp-arr.c && awk -f show.awk MP+dmb.sy+ldaxp-arr.s > MP+dmb.sy+ldaxp-arr.t && /bin/rm MP+dmb.sy+ldaxp-arr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldp-arr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldp-arr.c
$GCC $GCCOPTS -S MP+dmb.sy+ldp-arr.c && awk -f show.awk MP+dmb.sy+ldp-arr.s > MP+dmb.sy+ldp-arr.t && /bin/rm MP+dmb.sy+ldp-arr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ldxp-arr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ldxp-arr.c
$GCC $GCCOPTS -S MP+dmb.sy+ldxp-arr.c && awk -f show.awk MP+dmb.sy+ldxp-arr.s > MP+dmb.sy+ldxp-arr.t && /bin/rm MP+dmb.sy+ldxp-arr.s
$GCC $GCCOPTS $LINKOPTS -o MP+ldxp-i128.exe affinity.o outs.o utils.o litmus_rand.o MP+ldxp-i128.c
$GCC $GCCOPTS -S MP+ldxp-i128.c && awk -f show.awk MP+ldxp-i128.s > MP+ldxp-i128.t && /bin/rm MP+ldxp-i128.s
$GCC $GCCOPTS $LINKOPTS -o MP+stlxp+ldaxp-i128.exe affinity.o outs.o utils.o litmus_rand.o MP+stlxp+ldaxp-i128.c
$GCC $GCCOPTS -S MP+stlxp+ldaxp-i128.c && awk -f show.awk MP+stlxp+ldaxp-i128.s > MP+stlxp+ldaxp-i128.t && /bin/rm MP+stlxp+ldaxp-i128.s
$GCC $GCCOPTS $LINKOPTS -o MP+stlxp-arr+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+stlxp-arr+dmb.sy.c
$GCC $GCCOPTS -S MP+stlxp-arr+dmb.sy.c && awk -f show.awk MP+stlxp-arr+dmb.sy.s > MP+stlxp-arr+dmb.sy.t && /bin/rm MP+stlxp-arr+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+stxp+ldxp-i128.exe affinity.o outs.o utils.o litmus_rand.o MP+stxp+ldxp-i128.c
$GCC $GCCOPTS -S MP+stxp+ldxp-i128.c && awk -f show.awk MP+stxp+ldxp-i128.s > MP+stxp+ldxp-i128.t && /bin/rm MP+stxp+ldxp-i128.s
$GCC $GCCOPTS $LINKOPTS -o MPpa+dmb.stppa+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MPpa+dmb.stppa+dmb.ld.c
$GCC $GCCOPTS -S MPpa+dmb.stppa+dmb.ld.c && awk -f show.awk MPpa+dmb.stppa+dmb.ld.s > MPpa+dmb.stppa+dmb.ld.t && /bin/rm MPpa+dmb.stppa+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MPpa+dmb.stppa+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MPpa+dmb.stppa+dmb.sy.c
$GCC $GCCOPTS -S MPpa+dmb.stppa+dmb.sy.c && awk -f show.awk MPpa+dmb.stppa+dmb.sy.s > MPpa+dmb.stppa+dmb.sy.t && /bin/rm MPpa+dmb.stppa+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MPpa+dmb.stppa+po.exe affinity.o outs.o utils.o litmus_rand.o MPpa+dmb.stppa+po.c
$GCC $GCCOPTS -S MPpa+dmb.stppa+po.c && awk -f show.awk MPpa+dmb.stppa+po.s > MPpa+dmb.stppa+po.t && /bin/rm MPpa+dmb.stppa+po.s
$GCC $GCCOPTS $LINKOPTS -o MPpa+dmb.syppa+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MPpa+dmb.syppa+dmb.ld.c
$GCC $GCCOPTS -S MPpa+dmb.syppa+dmb.ld.c && awk -f show.awk MPpa+dmb.syppa+dmb.ld.s > MPpa+dmb.syppa+dmb.ld.t && /bin/rm MPpa+dmb.syppa+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MPpa+dmb.syppa+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MPpa+dmb.syppa+dmb.sy.c
$GCC $GCCOPTS -S MPpa+dmb.syppa+dmb.sy.c && awk -f show.awk MPpa+dmb.syppa+dmb.sy.s > MPpa+dmb.syppa+dmb.sy.t && /bin/rm MPpa+dmb.syppa+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MPpa+dmb.syppa+po.exe affinity.o outs.o utils.o litmus_rand.o MPpa+dmb.syppa+po.c
$GCC $GCCOPTS -S MPpa+dmb.syppa+po.c && awk -f show.awk MPpa+dmb.syppa+po.s > MPpa+dmb.syppa+po.t && /bin/rm MPpa+dmb.syppa+po.s
$GCC $GCCOPTS $LINKOPTS -o MPpa+poppa+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MPpa+poppa+dmb.ld.c
$GCC $GCCOPTS -S MPpa+poppa+dmb.ld.c && awk -f show.awk MPpa+poppa+dmb.ld.s > MPpa+poppa+dmb.ld.t && /bin/rm MPpa+poppa+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MPpa+poppa+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MPpa+poppa+dmb.sy.c
$GCC $GCCOPTS -S MPpa+poppa+dmb.sy.c && awk -f show.awk MPpa+poppa+dmb.sy.s > MPpa+poppa+dmb.sy.t && /bin/rm MPpa+poppa+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MPpa+poppa+po.exe affinity.o outs.o utils.o litmus_rand.o MPpa+poppa+po.c
$GCC $GCCOPTS -S MPpa+poppa+po.c && awk -f show.awk MPpa+poppa+po.s > MPpa+poppa+po.t && /bin/rm MPpa+poppa+po.s
$GCC $GCCOPTS $LINKOPTS -o MPpb+dmb.sy+dmb.ldppa.exe affinity.o outs.o utils.o litmus_rand.o MPpb+dmb.sy+dmb.ldppa.c
$GCC $GCCOPTS -S MPpb+dmb.sy+dmb.ldppa.c && awk -f show.awk MPpb+dmb.sy+dmb.ldppa.s > MPpb+dmb.sy+dmb.ldppa.t && /bin/rm MPpb+dmb.sy+dmb.ldppa.s
$GCC $GCCOPTS $LINKOPTS -o MPpb+dmb.sy+dmb.syppa.exe affinity.o outs.o utils.o litmus_rand.o MPpb+dmb.sy+dmb.syppa.c
$GCC $GCCOPTS -S MPpb+dmb.sy+dmb.syppa.c && awk -f show.awk MPpb+dmb.sy+dmb.syppa.s > MPpb+dmb.sy+dmb.syppa.t && /bin/rm MPpb+dmb.sy+dmb.syppa.s
$GCC $GCCOPTS $LINKOPTS -o MPpb+dmb.sy+poppa.exe affinity.o outs.o utils.o litmus_rand.o MPpb+dmb.sy+poppa.c
$GCC $GCCOPTS -S MPpb+dmb.sy+poppa.c && awk -f show.awk MPpb+dmb.sy+poppa.s > MPpb+dmb.sy+poppa.t && /bin/rm MPpb+dmb.sy+poppa.s
$GCC $GCCOPTS $LINKOPTS -o Rpa+dmb.syppa+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o Rpa+dmb.syppa+dmb.sy.c
$GCC $GCCOPTS -S Rpa+dmb.syppa+dmb.sy.c && awk -f show.awk Rpa+dmb.syppa+dmb.sy.s > Rpa+dmb.syppa+dmb.sy.t && /bin/rm Rpa+dmb.syppa+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o Rpa+poppa+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o Rpa+poppa+dmb.sy.c
$GCC $GCCOPTS -S Rpa+poppa+dmb.sy.c && awk -f show.awk Rpa+poppa+dmb.sy.s > Rpa+poppa+dmb.sy.t && /bin/rm Rpa+poppa+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SBpa+dmb.sy+dmb.syppa.exe affinity.o outs.o utils.o litmus_rand.o SBpa+dmb.sy+dmb.syppa.c
$GCC $GCCOPTS -S SBpa+dmb.sy+dmb.syppa.c && awk -f show.awk SBpa+dmb.sy+dmb.syppa.s > SBpa+dmb.sy+dmb.syppa.t && /bin/rm SBpa+dmb.sy+dmb.syppa.s
$GCC $GCCOPTS $LINKOPTS -o SBpa+dmb.sy+poppa.exe affinity.o outs.o utils.o litmus_rand.o SBpa+dmb.sy+poppa.c
$GCC $GCCOPTS -S SBpa+dmb.sy+poppa.c && awk -f show.awk SBpa+dmb.sy+poppa.s > SBpa+dmb.sy+poppa.t && /bin/rm SBpa+dmb.sy+poppa.s
$GCC $GCCOPTS $LINKOPTS -o STXP-arr-2thr.exe affinity.o outs.o utils.o litmus_rand.o STXP-arr-2thr.c
$GCC $GCCOPTS -S STXP-arr-2thr.c && awk -f show.awk STXP-arr-2thr.s > STXP-arr-2thr.t && /bin/rm STXP-arr-2thr.s
$GCC $GCCOPTS $LINKOPTS -o Spa+dmb.syppa+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o Spa+dmb.syppa+dmb.sy.c
$GCC $GCCOPTS -S Spa+dmb.syppa+dmb.sy.c && awk -f show.awk Spa+dmb.syppa+dmb.sy.s > Spa+dmb.syppa+dmb.sy.t && /bin/rm Spa+dmb.syppa+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o Spa+dmb.syppa+po.exe affinity.o outs.o utils.o litmus_rand.o Spa+dmb.syppa+po.c
$GCC $GCCOPTS -S Spa+dmb.syppa+po.c && awk -f show.awk Spa+dmb.syppa+po.s > Spa+dmb.syppa+po.t && /bin/rm Spa+dmb.syppa+po.s
$GCC $GCCOPTS $LINKOPTS -o Spa+poppa+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o Spa+poppa+dmb.sy.c
$GCC $GCCOPTS -S Spa+poppa+dmb.sy.c && awk -f show.awk Spa+poppa+dmb.sy.s > Spa+poppa+dmb.sy.t && /bin/rm Spa+poppa+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o Spa+poppa+po.exe affinity.o outs.o utils.o litmus_rand.o Spa+poppa+po.c
$GCC $GCCOPTS -S Spa+poppa+po.c && awk -f show.awk Spa+poppa+po.s > Spa+poppa+po.t && /bin/rm Spa+poppa+po.s
