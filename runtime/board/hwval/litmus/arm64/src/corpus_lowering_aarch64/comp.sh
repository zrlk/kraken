#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.st+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dmb.st+dmb.sy.c && awk -f show.awk 2+2W+dmb.st+dmb.sy.s > 2+2W+dmb.st+dmb.sy.t && /bin/rm 2+2W+dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.st+popl.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.st+popl.c
$GCC $GCCOPTS -S 2+2W+dmb.st+popl.c && awk -f show.awk 2+2W+dmb.st+popl.s > 2+2W+dmb.st+popl.t && /bin/rm 2+2W+dmb.st+popl.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sts.c
$GCC $GCCOPTS -S 2+2W+dmb.sts.c && awk -f show.awk 2+2W+dmb.sts.s > 2+2W+dmb.sts.t && /bin/rm 2+2W+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sy+popl.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sy+popl.c
$GCC $GCCOPTS -S 2+2W+dmb.sy+popl.c && awk -f show.awk 2+2W+dmb.sy+popl.s > 2+2W+dmb.sy+popl.t && /bin/rm 2+2W+dmb.sy+popl.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sys.c
$GCC $GCCOPTS -S 2+2W+dmb.sys.c && awk -f show.awk 2+2W+dmb.sys.s > 2+2W+dmb.sys.t && /bin/rm 2+2W+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+popls.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+popls.c
$GCC $GCCOPTS -S 2+2W+popls.c && awk -f show.awk 2+2W+popls.s > 2+2W+popls.t && /bin/rm 2+2W+popls.s
$GCC $GCCOPTS $LINKOPTS -o CoRR+ldapr+ldapr.exe affinity.o outs.o utils.o litmus_rand.o CoRR+ldapr+ldapr.c
$GCC $GCCOPTS -S CoRR+ldapr+ldapr.c && awk -f show.awk CoRR+ldapr+ldapr.s > CoRR+ldapr+ldapr.t && /bin/rm CoRR+ldapr+ldapr.s
$GCC $GCCOPTS $LINKOPTS -o CoRR+ldapr+ldr.exe affinity.o outs.o utils.o litmus_rand.o CoRR+ldapr+ldr.c
$GCC $GCCOPTS -S CoRR+ldapr+ldr.c && awk -f show.awk CoRR+ldapr+ldr.s > CoRR+ldapr+ldr.t && /bin/rm CoRR+ldapr+ldr.s
$GCC $GCCOPTS $LINKOPTS -o CoRR+ldr+ldapr.exe affinity.o outs.o utils.o litmus_rand.o CoRR+ldr+ldapr.c
$GCC $GCCOPTS -S CoRR+ldr+ldapr.c && awk -f show.awk CoRR+ldr+ldapr.s > CoRR+ldr+ldapr.t && /bin/rm CoRR+ldr+ldapr.s
$GCC $GCCOPTS $LINKOPTS -o CoWR+stlr-ldapr.exe affinity.o outs.o utils.o litmus_rand.o CoWR+stlr-ldapr.c
$GCC $GCCOPTS -S CoWR+stlr-ldapr.c && awk -f show.awk CoWR+stlr-ldapr.s > CoWR+stlr-ldapr.t && /bin/rm CoWR+stlr-ldapr.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o IRIW+dmb.sy+po.c
$GCC $GCCOPTS -S IRIW+dmb.sy+po.c && awk -f show.awk IRIW+dmb.sy+po.s > IRIW+dmb.sy+po.t && /bin/rm IRIW+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+dmb.sy+poap.exe affinity.o outs.o utils.o litmus_rand.o IRIW+dmb.sy+poap.c
$GCC $GCCOPTS -S IRIW+dmb.sy+poap.c && awk -f show.awk IRIW+dmb.sy+poap.s > IRIW+dmb.sy+poap.t && /bin/rm IRIW+dmb.sy+poap.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+dmb.sy+poqp.exe affinity.o outs.o utils.o litmus_rand.o IRIW+dmb.sy+poqp.c
$GCC $GCCOPTS -S IRIW+dmb.sy+poqp.c && awk -f show.awk IRIW+dmb.sy+poqp.s > IRIW+dmb.sy+poqp.t && /bin/rm IRIW+dmb.sy+poqp.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o IRIW+dmb.sys.c
$GCC $GCCOPTS -S IRIW+dmb.sys.c && awk -f show.awk IRIW+dmb.sys.s > IRIW+dmb.sys.t && /bin/rm IRIW+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+po+poap.exe affinity.o outs.o utils.o litmus_rand.o IRIW+po+poap.c
$GCC $GCCOPTS -S IRIW+po+poap.c && awk -f show.awk IRIW+po+poap.s > IRIW+po+poap.t && /bin/rm IRIW+po+poap.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+po+poqp.exe affinity.o outs.o utils.o litmus_rand.o IRIW+po+poqp.c
$GCC $GCCOPTS -S IRIW+po+poqp.c && awk -f show.awk IRIW+po+poqp.s > IRIW+po+poqp.t && /bin/rm IRIW+po+poqp.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+poap+poqp.exe affinity.o outs.o utils.o litmus_rand.o IRIW+poap+poqp.c
$GCC $GCCOPTS -S IRIW+poap+poqp.c && awk -f show.awk IRIW+poap+poqp.s > IRIW+poap+poqp.t && /bin/rm IRIW+poap+poqp.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+poaps.exe affinity.o outs.o utils.o litmus_rand.o IRIW+poaps.c
$GCC $GCCOPTS -S IRIW+poaps.c && awk -f show.awk IRIW+poaps.s > IRIW+poaps.t && /bin/rm IRIW+poaps.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+poqps.exe affinity.o outs.o utils.o litmus_rand.o IRIW+poqps.c
$GCC $GCCOPTS -S IRIW+poqps.c && awk -f show.awk IRIW+poqps.s > IRIW+poqps.t && /bin/rm IRIW+poqps.s
$GCC $GCCOPTS $LINKOPTS -o IRIW.exe affinity.o outs.o utils.o litmus_rand.o IRIW.c
$GCC $GCCOPTS -S IRIW.c && awk -f show.awk IRIW.s > IRIW.t && /bin/rm IRIW.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+poal+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+poal+addr.c
$GCC $GCCOPTS -S ISA2+dmb.st+poal+addr.c && awk -f show.awk ISA2+dmb.st+poal+addr.s > ISA2+dmb.st+poal+addr.t && /bin/rm ISA2+dmb.st+poal+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+poal+poap.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+poal+poap.c
$GCC $GCCOPTS -S ISA2+dmb.st+poal+poap.c && awk -f show.awk ISA2+dmb.st+poal+poap.s > ISA2+dmb.st+poal+poap.t && /bin/rm ISA2+dmb.st+poal+poap.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+poal+poqp.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+poal+poqp.c
$GCC $GCCOPTS -S ISA2+dmb.st+poal+poqp.c && awk -f show.awk ISA2+dmb.st+poal+poqp.s > ISA2+dmb.st+poal+poqp.t && /bin/rm ISA2+dmb.st+poal+poqp.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+poql+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+poql+addr.c
$GCC $GCCOPTS -S ISA2+dmb.st+poql+addr.c && awk -f show.awk ISA2+dmb.st+poql+addr.s > ISA2+dmb.st+poql+addr.t && /bin/rm ISA2+dmb.st+poql+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+poql+poap.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+poql+poap.c
$GCC $GCCOPTS -S ISA2+dmb.st+poql+poap.c && awk -f show.awk ISA2+dmb.st+poql+poap.s > ISA2+dmb.st+poql+poap.t && /bin/rm ISA2+dmb.st+poql+poap.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+poql+poqp.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+poql+poqp.c
$GCC $GCCOPTS -S ISA2+dmb.st+poql+poqp.c && awk -f show.awk ISA2+dmb.st+poql+poqp.s > ISA2+dmb.st+poql+poqp.t && /bin/rm ISA2+dmb.st+poql+poqp.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+popl+poal+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+popl+poal+addr.c
$GCC $GCCOPTS -S ISA2+popl+poal+addr.c && awk -f show.awk ISA2+popl+poal+addr.s > ISA2+popl+poal+addr.t && /bin/rm ISA2+popl+poal+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+popl+poal+poap.exe affinity.o outs.o utils.o litmus_rand.o ISA2+popl+poal+poap.c
$GCC $GCCOPTS -S ISA2+popl+poal+poap.c && awk -f show.awk ISA2+popl+poal+poap.s > ISA2+popl+poal+poap.t && /bin/rm ISA2+popl+poal+poap.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+popl+poal+poqp.exe affinity.o outs.o utils.o litmus_rand.o ISA2+popl+poal+poqp.c
$GCC $GCCOPTS -S ISA2+popl+poal+poqp.c && awk -f show.awk ISA2+popl+poal+poqp.s > ISA2+popl+poal+poqp.t && /bin/rm ISA2+popl+poal+poqp.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+popl+poql+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+popl+poql+addr.c
$GCC $GCCOPTS -S ISA2+popl+poql+addr.c && awk -f show.awk ISA2+popl+poql+addr.s > ISA2+popl+poql+addr.t && /bin/rm ISA2+popl+poql+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+popl+poql+poap.exe affinity.o outs.o utils.o litmus_rand.o ISA2+popl+poql+poap.c
$GCC $GCCOPTS -S ISA2+popl+poql+poap.c && awk -f show.awk ISA2+popl+poql+poap.s > ISA2+popl+poql+poap.t && /bin/rm ISA2+popl+poql+poap.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+popl+poql+poqp.exe affinity.o outs.o utils.o litmus_rand.o ISA2+popl+poql+poqp.c
$GCC $GCCOPTS -S ISA2+popl+poql+poqp.c && awk -f show.awk ISA2+popl+poql+poqp.s > ISA2+popl+poql+poqp.t && /bin/rm ISA2+popl+poql+poqp.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas-fail-po+poap.exe affinity.o outs.o utils.o litmus_rand.o LB+cas-fail-po+poap.c
$GCC $GCCOPTS -S LB+cas-fail-po+poap.c && awk -f show.awk LB+cas-fail-po+poap.s > LB+cas-fail-po+poap.t && /bin/rm LB+cas-fail-po+poap.s
$GCC $GCCOPTS $LINKOPTS -o LB+casa-fail-po+poap.exe affinity.o outs.o utils.o litmus_rand.o LB+casa-fail-po+poap.c
$GCC $GCCOPTS -S LB+casa-fail-po+poap.c && awk -f show.awk LB+casa-fail-po+poap.s > LB+casa-fail-po+poap.t && /bin/rm LB+casa-fail-po+poap.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.st+po.c
$GCC $GCCOPTS -S LB+dmb.st+po.c && awk -f show.awk LB+dmb.st+po.s > LB+dmb.st+po.t && /bin/rm LB+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.st+poap.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.st+poap.c
$GCC $GCCOPTS -S LB+dmb.st+poap.c && awk -f show.awk LB+dmb.st+poap.s > LB+dmb.st+poap.t && /bin/rm LB+dmb.st+poap.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.st+popl.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.st+popl.c
$GCC $GCCOPTS -S LB+dmb.st+popl.c && awk -f show.awk LB+dmb.st+popl.s > LB+dmb.st+popl.t && /bin/rm LB+dmb.st+popl.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.st+poqp.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.st+poqp.c
$GCC $GCCOPTS -S LB+dmb.st+poqp.c && awk -f show.awk LB+dmb.st+poqp.s > LB+dmb.st+poqp.t && /bin/rm LB+dmb.st+poqp.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sts.c
$GCC $GCCOPTS -S LB+dmb.sts.c && awk -f show.awk LB+dmb.sts.s > LB+dmb.sts.t && /bin/rm LB+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o LB+po+poap.exe affinity.o outs.o utils.o litmus_rand.o LB+po+poap.c
$GCC $GCCOPTS -S LB+po+poap.c && awk -f show.awk LB+po+poap.s > LB+po+poap.t && /bin/rm LB+po+poap.s
$GCC $GCCOPTS $LINKOPTS -o LB+po+popl.exe affinity.o outs.o utils.o litmus_rand.o LB+po+popl.c
$GCC $GCCOPTS -S LB+po+popl.c && awk -f show.awk LB+po+popl.s > LB+po+popl.t && /bin/rm LB+po+popl.s
$GCC $GCCOPTS $LINKOPTS -o LB+po+poqp.exe affinity.o outs.o utils.o litmus_rand.o LB+po+poqp.c
$GCC $GCCOPTS -S LB+po+poqp.c && awk -f show.awk LB+po+poqp.s > LB+po+poqp.t && /bin/rm LB+po+poqp.s
$GCC $GCCOPTS $LINKOPTS -o LB+poap+poqp.exe affinity.o outs.o utils.o litmus_rand.o LB+poap+poqp.c
$GCC $GCCOPTS -S LB+poap+poqp.c && awk -f show.awk LB+poap+poqp.s > LB+poap+poqp.t && /bin/rm LB+poap+poqp.s
$GCC $GCCOPTS $LINKOPTS -o LB+poaps.exe affinity.o outs.o utils.o litmus_rand.o LB+poaps.c
$GCC $GCCOPTS -S LB+poaps.c && awk -f show.awk LB+poaps.s > LB+poaps.t && /bin/rm LB+poaps.s
$GCC $GCCOPTS $LINKOPTS -o LB+popl+poap.exe affinity.o outs.o utils.o litmus_rand.o LB+popl+poap.c
$GCC $GCCOPTS -S LB+popl+poap.c && awk -f show.awk LB+popl+poap.s > LB+popl+poap.t && /bin/rm LB+popl+poap.s
$GCC $GCCOPTS $LINKOPTS -o LB+popl+poqp.exe affinity.o outs.o utils.o litmus_rand.o LB+popl+poqp.c
$GCC $GCCOPTS -S LB+popl+poqp.c && awk -f show.awk LB+popl+poqp.s > LB+popl+poqp.t && /bin/rm LB+popl+poqp.s
$GCC $GCCOPTS $LINKOPTS -o LB+popls.exe affinity.o outs.o utils.o litmus_rand.o LB+popls.c
$GCC $GCCOPTS -S LB+popls.c && awk -f show.awk LB+popls.s > LB+popls.t && /bin/rm LB+popls.s
$GCC $GCCOPTS $LINKOPTS -o LB+poqps.exe affinity.o outs.o utils.o litmus_rand.o LB+poqps.c
$GCC $GCCOPTS -S LB+poqps.c && awk -f show.awk LB+poqps.s > LB+poqps.t && /bin/rm LB+poqps.s
$GCC $GCCOPTS $LINKOPTS -o LB.exe affinity.o outs.o utils.o litmus_rand.o LB.c
$GCC $GCCOPTS -S LB.c && awk -f show.awk LB.s > LB.t && /bin/rm LB.s
$GCC $GCCOPTS $LINKOPTS -o MP+casal-fail+ldar.exe affinity.o outs.o utils.o litmus_rand.o MP+casal-fail+ldar.c
$GCC $GCCOPTS -S MP+casal-fail+ldar.c && awk -f show.awk MP+casal-fail+ldar.s > MP+casal-fail+ldar.t && /bin/rm MP+casal-fail+ldar.s
$GCC $GCCOPTS $LINKOPTS -o MP+casl-fail+ldar.exe affinity.o outs.o utils.o litmus_rand.o MP+casl-fail+ldar.c
$GCC $GCCOPTS -S MP+casl-fail+ldar.c && awk -f show.awk MP+casl-fail+ldar.s > MP+casl-fail+ldar.t && /bin/rm MP+casl-fail+ldar.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+addr.c
$GCC $GCCOPTS -S MP+dmb.st+addr.c && awk -f show.awk MP+dmb.st+addr.s > MP+dmb.st+addr.t && /bin/rm MP+dmb.st+addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+po.c
$GCC $GCCOPTS -S MP+dmb.st+po.c && awk -f show.awk MP+dmb.st+po.s > MP+dmb.st+po.t && /bin/rm MP+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+poap.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+poap.c
$GCC $GCCOPTS -S MP+dmb.st+poap.c && awk -f show.awk MP+dmb.st+poap.s > MP+dmb.st+poap.t && /bin/rm MP+dmb.st+poap.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+poqp.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+poqp.c
$GCC $GCCOPTS -S MP+dmb.st+poqp.c && awk -f show.awk MP+dmb.st+poqp.s > MP+dmb.st+poqp.t && /bin/rm MP+dmb.st+poqp.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+addr.c
$GCC $GCCOPTS -S MP+dmb.sy+addr.c && awk -f show.awk MP+dmb.sy+addr.s > MP+dmb.sy+addr.t && /bin/rm MP+dmb.sy+addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+po.c
$GCC $GCCOPTS -S MP+dmb.sy+po.c && awk -f show.awk MP+dmb.sy+po.s > MP+dmb.sy+po.t && /bin/rm MP+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+poap.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+poap.c
$GCC $GCCOPTS -S MP+dmb.sy+poap.c && awk -f show.awk MP+dmb.sy+poap.s > MP+dmb.sy+poap.t && /bin/rm MP+dmb.sy+poap.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+poqp.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+poqp.c
$GCC $GCCOPTS -S MP+dmb.sy+poqp.c && awk -f show.awk MP+dmb.sy+poqp.s > MP+dmb.sy+poqp.t && /bin/rm MP+dmb.sy+poqp.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+addr.exe affinity.o outs.o utils.o litmus_rand.o MP+po+addr.c
$GCC $GCCOPTS -S MP+po+addr.c && awk -f show.awk MP+po+addr.s > MP+po+addr.t && /bin/rm MP+po+addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+poap.exe affinity.o outs.o utils.o litmus_rand.o MP+po+poap.c
$GCC $GCCOPTS -S MP+po+poap.c && awk -f show.awk MP+po+poap.s > MP+po+poap.t && /bin/rm MP+po+poap.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+poqp.exe affinity.o outs.o utils.o litmus_rand.o MP+po+poqp.c
$GCC $GCCOPTS -S MP+po+poqp.c && awk -f show.awk MP+po+poqp.s > MP+po+poqp.t && /bin/rm MP+po+poqp.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+addr.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+addr.c
$GCC $GCCOPTS -S MP+popl+addr.c && awk -f show.awk MP+popl+addr.s > MP+popl+addr.t && /bin/rm MP+popl+addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+cas-fail-po.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+cas-fail-po.c
$GCC $GCCOPTS -S MP+popl+cas-fail-po.c && awk -f show.awk MP+popl+cas-fail-po.s > MP+popl+cas-fail-po.t && /bin/rm MP+popl+cas-fail-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+casa-fail-po.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+casa-fail-po.c
$GCC $GCCOPTS -S MP+popl+casa-fail-po.c && awk -f show.awk MP+popl+casa-fail-po.s > MP+popl+casa-fail-po.t && /bin/rm MP+popl+casa-fail-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+casal-fail-po.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+casal-fail-po.c
$GCC $GCCOPTS -S MP+popl+casal-fail-po.c && awk -f show.awk MP+popl+casal-fail-po.s > MP+popl+casal-fail-po.t && /bin/rm MP+popl+casal-fail-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+casl-fail-po.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+casl-fail-po.c
$GCC $GCCOPTS -S MP+popl+casl-fail-po.c && awk -f show.awk MP+popl+casl-fail-po.s > MP+popl+casl-fail-po.t && /bin/rm MP+popl+casl-fail-po.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+po.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+po.c
$GCC $GCCOPTS -S MP+popl+po.c && awk -f show.awk MP+popl+po.s > MP+popl+po.t && /bin/rm MP+popl+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+poap.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+poap.c
$GCC $GCCOPTS -S MP+popl+poap.c && awk -f show.awk MP+popl+poap.s > MP+popl+poap.t && /bin/rm MP+popl+poap.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+poqp.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+poqp.c
$GCC $GCCOPTS -S MP+popl+poqp.c && awk -f show.awk MP+popl+poqp.s > MP+popl+poqp.t && /bin/rm MP+popl+poqp.s
$GCC $GCCOPTS $LINKOPTS -o MP.exe affinity.o outs.o utils.o litmus_rand.o MP.c
$GCC $GCCOPTS -S MP.c && awk -f show.awk MP.s > MP.t && /bin/rm MP.s
$GCC $GCCOPTS $LINKOPTS -o MPcr+dmb.st+amo.cas-po.exe affinity.o outs.o utils.o litmus_rand.o MPcr+dmb.st+amo.cas-po.c
$GCC $GCCOPTS -S MPcr+dmb.st+amo.cas-po.c && awk -f show.awk MPcr+dmb.st+amo.cas-po.s > MPcr+dmb.st+amo.cas-po.t && /bin/rm MPcr+dmb.st+amo.cas-po.s
$GCC $GCCOPTS $LINKOPTS -o MPcr+dmb.st+amo.casal-polp.exe affinity.o outs.o utils.o litmus_rand.o MPcr+dmb.st+amo.casal-polp.c
$GCC $GCCOPTS -S MPcr+dmb.st+amo.casal-polp.c && awk -f show.awk MPcr+dmb.st+amo.casal-polp.s > MPcr+dmb.st+amo.casal-polp.t && /bin/rm MPcr+dmb.st+amo.casal-polp.s
$GCC $GCCOPTS $LINKOPTS -o MPcr+dmb.st+amo.casap-po.exe affinity.o outs.o utils.o litmus_rand.o MPcr+dmb.st+amo.casap-po.c
$GCC $GCCOPTS -S MPcr+dmb.st+amo.casap-po.c && awk -f show.awk MPcr+dmb.st+amo.casap-po.s > MPcr+dmb.st+amo.casap-po.t && /bin/rm MPcr+dmb.st+amo.casap-po.s
$GCC $GCCOPTS $LINKOPTS -o MPcr+popl+amo.cas-po.exe affinity.o outs.o utils.o litmus_rand.o MPcr+popl+amo.cas-po.c
$GCC $GCCOPTS -S MPcr+popl+amo.cas-po.c && awk -f show.awk MPcr+popl+amo.cas-po.s > MPcr+popl+amo.cas-po.t && /bin/rm MPcr+popl+amo.cas-po.s
$GCC $GCCOPTS $LINKOPTS -o MPcr+popl+amo.casal-polp.exe affinity.o outs.o utils.o litmus_rand.o MPcr+popl+amo.casal-polp.c
$GCC $GCCOPTS -S MPcr+popl+amo.casal-polp.c && awk -f show.awk MPcr+popl+amo.casal-polp.s > MPcr+popl+amo.casal-polp.t && /bin/rm MPcr+popl+amo.casal-polp.s
$GCC $GCCOPTS $LINKOPTS -o MPcr+popl+amo.casap-po.exe affinity.o outs.o utils.o litmus_rand.o MPcr+popl+amo.casap-po.c
$GCC $GCCOPTS -S MPcr+popl+amo.casap-po.c && awk -f show.awk MPcr+popl+amo.casap-po.s > MPcr+popl+amo.casap-po.t && /bin/rm MPcr+popl+amo.casap-po.s
$GCC $GCCOPTS $LINKOPTS -o MPcw+po-amo.cas+addr.exe affinity.o outs.o utils.o litmus_rand.o MPcw+po-amo.cas+addr.c
$GCC $GCCOPTS -S MPcw+po-amo.cas+addr.c && awk -f show.awk MPcw+po-amo.cas+addr.s > MPcw+po-amo.cas+addr.t && /bin/rm MPcw+po-amo.cas+addr.s
$GCC $GCCOPTS $LINKOPTS -o MPcw+po-amo.cas+po.exe affinity.o outs.o utils.o litmus_rand.o MPcw+po-amo.cas+po.c
$GCC $GCCOPTS -S MPcw+po-amo.cas+po.c && awk -f show.awk MPcw+po-amo.cas+po.s > MPcw+po-amo.cas+po.t && /bin/rm MPcw+po-amo.cas+po.s
$GCC $GCCOPTS $LINKOPTS -o MPcw+po-amo.cas+poap.exe affinity.o outs.o utils.o litmus_rand.o MPcw+po-amo.cas+poap.c
$GCC $GCCOPTS -S MPcw+po-amo.cas+poap.c && awk -f show.awk MPcw+po-amo.cas+poap.s > MPcw+po-amo.cas+poap.t && /bin/rm MPcw+po-amo.cas+poap.s
$GCC $GCCOPTS $LINKOPTS -o MPcw+po-amo.cas+poqp.exe affinity.o outs.o utils.o litmus_rand.o MPcw+po-amo.cas+poqp.c
$GCC $GCCOPTS -S MPcw+po-amo.cas+poqp.c && awk -f show.awk MPcw+po-amo.cas+poqp.s > MPcw+po-amo.cas+poqp.t && /bin/rm MPcw+po-amo.cas+poqp.s
$GCC $GCCOPTS $LINKOPTS -o MPcw+po-amo.caspl+addr.exe affinity.o outs.o utils.o litmus_rand.o MPcw+po-amo.caspl+addr.c
$GCC $GCCOPTS -S MPcw+po-amo.caspl+addr.c && awk -f show.awk MPcw+po-amo.caspl+addr.s > MPcw+po-amo.caspl+addr.t && /bin/rm MPcw+po-amo.caspl+addr.s
$GCC $GCCOPTS $LINKOPTS -o MPcw+po-amo.caspl+po.exe affinity.o outs.o utils.o litmus_rand.o MPcw+po-amo.caspl+po.c
$GCC $GCCOPTS -S MPcw+po-amo.caspl+po.c && awk -f show.awk MPcw+po-amo.caspl+po.s > MPcw+po-amo.caspl+po.t && /bin/rm MPcw+po-amo.caspl+po.s
$GCC $GCCOPTS $LINKOPTS -o MPcw+po-amo.caspl+poap.exe affinity.o outs.o utils.o litmus_rand.o MPcw+po-amo.caspl+poap.c
$GCC $GCCOPTS -S MPcw+po-amo.caspl+poap.c && awk -f show.awk MPcw+po-amo.caspl+poap.s > MPcw+po-amo.caspl+poap.t && /bin/rm MPcw+po-amo.caspl+poap.s
$GCC $GCCOPTS $LINKOPTS -o MPcw+po-amo.caspl+poqp.exe affinity.o outs.o utils.o litmus_rand.o MPcw+po-amo.caspl+poqp.c
$GCC $GCCOPTS -S MPcw+po-amo.caspl+poqp.c && awk -f show.awk MPcw+po-amo.caspl+poqp.s > MPcw+po-amo.caspl+poqp.t && /bin/rm MPcw+po-amo.caspl+poqp.s
$GCC $GCCOPTS $LINKOPTS -o MPcw+popa-amo.casal+addr.exe affinity.o outs.o utils.o litmus_rand.o MPcw+popa-amo.casal+addr.c
$GCC $GCCOPTS -S MPcw+popa-amo.casal+addr.c && awk -f show.awk MPcw+popa-amo.casal+addr.s > MPcw+popa-amo.casal+addr.t && /bin/rm MPcw+popa-amo.casal+addr.s
$GCC $GCCOPTS $LINKOPTS -o MPcw+popa-amo.casal+po.exe affinity.o outs.o utils.o litmus_rand.o MPcw+popa-amo.casal+po.c
$GCC $GCCOPTS -S MPcw+popa-amo.casal+po.c && awk -f show.awk MPcw+popa-amo.casal+po.s > MPcw+popa-amo.casal+po.t && /bin/rm MPcw+popa-amo.casal+po.s
$GCC $GCCOPTS $LINKOPTS -o MPcw+popa-amo.casal+poap.exe affinity.o outs.o utils.o litmus_rand.o MPcw+popa-amo.casal+poap.c
$GCC $GCCOPTS -S MPcw+popa-amo.casal+poap.c && awk -f show.awk MPcw+popa-amo.casal+poap.s > MPcw+popa-amo.casal+poap.t && /bin/rm MPcw+popa-amo.casal+poap.s
$GCC $GCCOPTS $LINKOPTS -o MPcw+popa-amo.casal+poqp.exe affinity.o outs.o utils.o litmus_rand.o MPcw+popa-amo.casal+poqp.c
$GCC $GCCOPTS -S MPcw+popa-amo.casal+poqp.c && awk -f show.awk MPcw+popa-amo.casal+poqp.s > MPcw+popa-amo.casal+poqp.t && /bin/rm MPcw+popa-amo.casal+poqp.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+dmb.sy.c
$GCC $GCCOPTS -S R+dmb.st+dmb.sy.c && awk -f show.awk R+dmb.st+dmb.sy.s > R+dmb.st+dmb.sy.t && /bin/rm R+dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+pola.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+pola.c
$GCC $GCCOPTS -S R+dmb.st+pola.c && awk -f show.awk R+dmb.st+pola.s > R+dmb.st+pola.t && /bin/rm R+dmb.st+pola.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+polq.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+polq.c
$GCC $GCCOPTS -S R+dmb.st+polq.c && awk -f show.awk R+dmb.st+polq.s > R+dmb.st+polq.t && /bin/rm R+dmb.st+polq.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sts.c
$GCC $GCCOPTS -S R+dmb.sts.c && awk -f show.awk R+dmb.sts.s > R+dmb.sts.t && /bin/rm R+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.st.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.st.c && awk -f show.awk R+dmb.sy+dmb.st.s > R+dmb.sy+dmb.st.t && /bin/rm R+dmb.sy+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+pola.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+pola.c
$GCC $GCCOPTS -S R+dmb.sy+pola.c && awk -f show.awk R+dmb.sy+pola.s > R+dmb.sy+pola.t && /bin/rm R+dmb.sy+pola.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+polq.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+polq.c
$GCC $GCCOPTS -S R+dmb.sy+polq.c && awk -f show.awk R+dmb.sy+polq.s > R+dmb.sy+polq.t && /bin/rm R+dmb.sy+polq.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sys.c
$GCC $GCCOPTS -S R+dmb.sys.c && awk -f show.awk R+dmb.sys.s > R+dmb.sys.t && /bin/rm R+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o R+popl+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o R+popl+dmb.st.c
$GCC $GCCOPTS -S R+popl+dmb.st.c && awk -f show.awk R+popl+dmb.st.s > R+popl+dmb.st.t && /bin/rm R+popl+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o R+popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+popl+dmb.sy.c
$GCC $GCCOPTS -S R+popl+dmb.sy.c && awk -f show.awk R+popl+dmb.sy.s > R+popl+dmb.sy.t && /bin/rm R+popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+popl+pola.exe affinity.o outs.o utils.o litmus_rand.o R+popl+pola.c
$GCC $GCCOPTS -S R+popl+pola.c && awk -f show.awk R+popl+pola.s > R+popl+pola.t && /bin/rm R+popl+pola.s
$GCC $GCCOPTS $LINKOPTS -o R+popl+polq.exe affinity.o outs.o utils.o litmus_rand.o R+popl+polq.c
$GCC $GCCOPTS -S R+popl+polq.c && awk -f show.awk R+popl+polq.s > R+popl+polq.t && /bin/rm R+popl+polq.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+data.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+data.c
$GCC $GCCOPTS -S S+dmb.st+data.c && awk -f show.awk S+dmb.st+data.s > S+dmb.st+data.t && /bin/rm S+dmb.st+data.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+po.c
$GCC $GCCOPTS -S S+dmb.st+po.c && awk -f show.awk S+dmb.st+po.s > S+dmb.st+po.t && /bin/rm S+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+poap.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+poap.c
$GCC $GCCOPTS -S S+dmb.st+poap.c && awk -f show.awk S+dmb.st+poap.s > S+dmb.st+poap.t && /bin/rm S+dmb.st+poap.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+poqp.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+poqp.c
$GCC $GCCOPTS -S S+dmb.st+poqp.c && awk -f show.awk S+dmb.st+poqp.s > S+dmb.st+poqp.t && /bin/rm S+dmb.st+poqp.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+data.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+data.c
$GCC $GCCOPTS -S S+dmb.sy+data.c && awk -f show.awk S+dmb.sy+data.s > S+dmb.sy+data.t && /bin/rm S+dmb.sy+data.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+po.c
$GCC $GCCOPTS -S S+dmb.sy+po.c && awk -f show.awk S+dmb.sy+po.s > S+dmb.sy+po.t && /bin/rm S+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+poap.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+poap.c
$GCC $GCCOPTS -S S+dmb.sy+poap.c && awk -f show.awk S+dmb.sy+poap.s > S+dmb.sy+poap.t && /bin/rm S+dmb.sy+poap.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+poqp.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+poqp.c
$GCC $GCCOPTS -S S+dmb.sy+poqp.c && awk -f show.awk S+dmb.sy+poqp.s > S+dmb.sy+poqp.t && /bin/rm S+dmb.sy+poqp.s
$GCC $GCCOPTS $LINKOPTS -o S+popl+data.exe affinity.o outs.o utils.o litmus_rand.o S+popl+data.c
$GCC $GCCOPTS -S S+popl+data.c && awk -f show.awk S+popl+data.s > S+popl+data.t && /bin/rm S+popl+data.s
$GCC $GCCOPTS $LINKOPTS -o S+popl+po.exe affinity.o outs.o utils.o litmus_rand.o S+popl+po.c
$GCC $GCCOPTS -S S+popl+po.c && awk -f show.awk S+popl+po.s > S+popl+po.t && /bin/rm S+popl+po.s
$GCC $GCCOPTS $LINKOPTS -o S+popl+poap.exe affinity.o outs.o utils.o litmus_rand.o S+popl+poap.c
$GCC $GCCOPTS -S S+popl+poap.c && awk -f show.awk S+popl+poap.s > S+popl+poap.t && /bin/rm S+popl+poap.s
$GCC $GCCOPTS $LINKOPTS -o S+popl+poqp.exe affinity.o outs.o utils.o litmus_rand.o S+popl+poqp.c
$GCC $GCCOPTS -S S+popl+poqp.c && awk -f show.awk S+popl+poqp.s > S+popl+poqp.t && /bin/rm S+popl+poqp.s
$GCC $GCCOPTS $LINKOPTS -o SB+casal+polq.exe affinity.o outs.o utils.o litmus_rand.o SB+casal+polq.c
$GCC $GCCOPTS -S SB+casal+polq.c && awk -f show.awk SB+casal+polq.s > SB+casal+polq.t && /bin/rm SB+casal+polq.s
$GCC $GCCOPTS $LINKOPTS -o SB+casal-fail+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+casal-fail+dmb.sy.c
$GCC $GCCOPTS -S SB+casal-fail+dmb.sy.c && awk -f show.awk SB+casal-fail+dmb.sy.s > SB+casal-fail+dmb.sy.t && /bin/rm SB+casal-fail+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+casals.exe affinity.o outs.o utils.o litmus_rand.o SB+casals.c
$GCC $GCCOPTS -S SB+casals.c && awk -f show.awk SB+casals.s > SB+casals.t && /bin/rm SB+casals.s
$GCC $GCCOPTS $LINKOPTS -o SB+casas.exe affinity.o outs.o utils.o litmus_rand.o SB+casas.c
$GCC $GCCOPTS -S SB+casas.c && awk -f show.awk SB+casas.s > SB+casas.t && /bin/rm SB+casas.s
$GCC $GCCOPTS $LINKOPTS -o SB+casls.exe affinity.o outs.o utils.o litmus_rand.o SB+casls.c
$GCC $GCCOPTS -S SB+casls.c && awk -f show.awk SB+casls.s > SB+casls.t && /bin/rm SB+casls.s
$GCC $GCCOPTS $LINKOPTS -o SB+cass.exe affinity.o outs.o utils.o litmus_rand.o SB+cass.c
$GCC $GCCOPTS -S SB+cass.c && awk -f show.awk SB+cass.s > SB+cass.t && /bin/rm SB+cass.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.st+dmb.sy.c
$GCC $GCCOPTS -S SB+dmb.st+dmb.sy.c && awk -f show.awk SB+dmb.st+dmb.sy.s > SB+dmb.st+dmb.sy.t && /bin/rm SB+dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.st+po.c
$GCC $GCCOPTS -S SB+dmb.st+po.c && awk -f show.awk SB+dmb.st+po.s > SB+dmb.st+po.t && /bin/rm SB+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.st+pola.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.st+pola.c
$GCC $GCCOPTS -S SB+dmb.st+pola.c && awk -f show.awk SB+dmb.st+pola.s > SB+dmb.st+pola.t && /bin/rm SB+dmb.st+pola.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.st+polq.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.st+polq.c
$GCC $GCCOPTS -S SB+dmb.st+polq.c && awk -f show.awk SB+dmb.st+polq.s > SB+dmb.st+polq.t && /bin/rm SB+dmb.st+polq.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sts.c
$GCC $GCCOPTS -S SB+dmb.sts.c && awk -f show.awk SB+dmb.sts.s > SB+dmb.sts.t && /bin/rm SB+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sy+po.c
$GCC $GCCOPTS -S SB+dmb.sy+po.c && awk -f show.awk SB+dmb.sy+po.s > SB+dmb.sy+po.t && /bin/rm SB+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sy+pola.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sy+pola.c
$GCC $GCCOPTS -S SB+dmb.sy+pola.c && awk -f show.awk SB+dmb.sy+pola.s > SB+dmb.sy+pola.t && /bin/rm SB+dmb.sy+pola.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sy+polq.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sy+polq.c
$GCC $GCCOPTS -S SB+dmb.sy+polq.c && awk -f show.awk SB+dmb.sy+polq.s > SB+dmb.sy+polq.t && /bin/rm SB+dmb.sy+polq.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sys.c
$GCC $GCCOPTS -S SB+dmb.sys.c && awk -f show.awk SB+dmb.sys.s > SB+dmb.sys.t && /bin/rm SB+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o SB+po+pola.exe affinity.o outs.o utils.o litmus_rand.o SB+po+pola.c
$GCC $GCCOPTS -S SB+po+pola.c && awk -f show.awk SB+po+pola.s > SB+po+pola.t && /bin/rm SB+po+pola.s
$GCC $GCCOPTS $LINKOPTS -o SB+po+polq.exe affinity.o outs.o utils.o litmus_rand.o SB+po+polq.c
$GCC $GCCOPTS -S SB+po+polq.c && awk -f show.awk SB+po+polq.s > SB+po+polq.t && /bin/rm SB+po+polq.s
$GCC $GCCOPTS $LINKOPTS -o SB+pola+polq.exe affinity.o outs.o utils.o litmus_rand.o SB+pola+polq.c
$GCC $GCCOPTS -S SB+pola+polq.c && awk -f show.awk SB+pola+polq.s > SB+pola+polq.t && /bin/rm SB+pola+polq.s
$GCC $GCCOPTS $LINKOPTS -o SB+polas.exe affinity.o outs.o utils.o litmus_rand.o SB+polas.c
$GCC $GCCOPTS -S SB+polas.c && awk -f show.awk SB+polas.s > SB+polas.t && /bin/rm SB+polas.s
$GCC $GCCOPTS $LINKOPTS -o SB+polqs.exe affinity.o outs.o utils.o litmus_rand.o SB+polqs.c
$GCC $GCCOPTS -S SB+polqs.c && awk -f show.awk SB+polqs.s > SB+polqs.t && /bin/rm SB+polqs.s
$GCC $GCCOPTS $LINKOPTS -o SB.exe affinity.o outs.o utils.o litmus_rand.o SB.c
$GCC $GCCOPTS -S SB.c && awk -f show.awk SB.s > SB.t && /bin/rm SB.s
$GCC $GCCOPTS $LINKOPTS -o Treiber+cas+ldapr-po.exe affinity.o outs.o utils.o litmus_rand.o Treiber+cas+ldapr-po.c
$GCC $GCCOPTS -S Treiber+cas+ldapr-po.c && awk -f show.awk Treiber+cas+ldapr-po.s > Treiber+cas+ldapr-po.t && /bin/rm Treiber+cas+ldapr-po.s
$GCC $GCCOPTS $LINKOPTS -o Treiber+cas+ldar-addr.exe affinity.o outs.o utils.o litmus_rand.o Treiber+cas+ldar-addr.c
$GCC $GCCOPTS -S Treiber+cas+ldar-addr.c && awk -f show.awk Treiber+cas+ldar-addr.s > Treiber+cas+ldar-addr.t && /bin/rm Treiber+cas+ldar-addr.s
$GCC $GCCOPTS $LINKOPTS -o Treiber+casal+ldapr-addr.exe affinity.o outs.o utils.o litmus_rand.o Treiber+casal+ldapr-addr.c
$GCC $GCCOPTS -S Treiber+casal+ldapr-addr.c && awk -f show.awk Treiber+casal+ldapr-addr.s > Treiber+casal+ldapr-addr.t && /bin/rm Treiber+casal+ldapr-addr.s
$GCC $GCCOPTS $LINKOPTS -o Treiber+casal+ldapr-po.exe affinity.o outs.o utils.o litmus_rand.o Treiber+casal+ldapr-po.c
$GCC $GCCOPTS -S Treiber+casal+ldapr-po.c && awk -f show.awk Treiber+casal+ldapr-po.s > Treiber+casal+ldapr-po.t && /bin/rm Treiber+casal+ldapr-po.s
$GCC $GCCOPTS $LINKOPTS -o Treiber+casl+ldapr-addr.exe affinity.o outs.o utils.o litmus_rand.o Treiber+casl+ldapr-addr.c
$GCC $GCCOPTS -S Treiber+casl+ldapr-addr.c && awk -f show.awk Treiber+casl+ldapr-addr.s > Treiber+casl+ldapr-addr.t && /bin/rm Treiber+casl+ldapr-addr.s
$GCC $GCCOPTS $LINKOPTS -o Treiber+casl+ldapr-po.exe affinity.o outs.o utils.o litmus_rand.o Treiber+casl+ldapr-po.c
$GCC $GCCOPTS -S Treiber+casl+ldapr-po.c && awk -f show.awk Treiber+casl+ldapr-po.s > Treiber+casl+ldapr-po.t && /bin/rm Treiber+casl+ldapr-po.s
$GCC $GCCOPTS $LINKOPTS -o Treiber+casl+ldar-addr.exe affinity.o outs.o utils.o litmus_rand.o Treiber+casl+ldar-addr.c
$GCC $GCCOPTS -S Treiber+casl+ldar-addr.c && awk -f show.awk Treiber+casl+ldar-addr.s > Treiber+casl+ldar-addr.t && /bin/rm Treiber+casl+ldar-addr.s
$GCC $GCCOPTS $LINKOPTS -o Treiber+casl+ldar-po.exe affinity.o outs.o utils.o litmus_rand.o Treiber+casl+ldar-po.c
$GCC $GCCOPTS -S Treiber+casl+ldar-po.c && awk -f show.awk Treiber+casl+ldar-po.s > Treiber+casl+ldar-po.t && /bin/rm Treiber+casl+ldar-po.s
$GCC $GCCOPTS $LINKOPTS -o Treiber+casl+ldr-addr.exe affinity.o outs.o utils.o litmus_rand.o Treiber+casl+ldr-addr.c
$GCC $GCCOPTS -S Treiber+casl+ldr-addr.c && awk -f show.awk Treiber+casl+ldr-addr.s > Treiber+casl+ldr-addr.t && /bin/rm Treiber+casl+ldr-addr.s
$GCC $GCCOPTS $LINKOPTS -o Treiber+casl+ldr-po.exe affinity.o outs.o utils.o litmus_rand.o Treiber+casl+ldr-po.c
$GCC $GCCOPTS -S Treiber+casl+ldr-po.c && awk -f show.awk Treiber+casl+ldr-po.s > Treiber+casl+ldr-po.t && /bin/rm Treiber+casl+ldr-po.s
$GCC $GCCOPTS $LINKOPTS -o Treiber+dmb.st-cas+ldapr-po.exe affinity.o outs.o utils.o litmus_rand.o Treiber+dmb.st-cas+ldapr-po.c
$GCC $GCCOPTS -S Treiber+dmb.st-cas+ldapr-po.c && awk -f show.awk Treiber+dmb.st-cas+ldapr-po.s > Treiber+dmb.st-cas+ldapr-po.t && /bin/rm Treiber+dmb.st-cas+ldapr-po.s
$GCC $GCCOPTS $LINKOPTS -o Treiber+dmb.st-cas+ldr-addr.exe affinity.o outs.o utils.o litmus_rand.o Treiber+dmb.st-cas+ldr-addr.c
$GCC $GCCOPTS -S Treiber+dmb.st-cas+ldr-addr.c && awk -f show.awk Treiber+dmb.st-cas+ldr-addr.s > Treiber+dmb.st-cas+ldr-addr.t && /bin/rm Treiber+dmb.st-cas+ldr-addr.s
$GCC $GCCOPTS $LINKOPTS -o Treiber+stlr-cas+ldar-addr.exe affinity.o outs.o utils.o litmus_rand.o Treiber+stlr-cas+ldar-addr.c
$GCC $GCCOPTS -S Treiber+stlr-cas+ldar-addr.c && awk -f show.awk Treiber+stlr-cas+ldar-addr.s > Treiber+stlr-cas+ldar-addr.t && /bin/rm Treiber+stlr-cas+ldar-addr.s
$GCC $GCCOPTS $LINKOPTS -o TreiberPop+casl+ldapr-addr-casal.exe affinity.o outs.o utils.o litmus_rand.o TreiberPop+casl+ldapr-addr-casal.c
$GCC $GCCOPTS -S TreiberPop+casl+ldapr-addr-casal.c && awk -f show.awk TreiberPop+casl+ldapr-addr-casal.s > TreiberPop+casl+ldapr-addr-casal.t && /bin/rm TreiberPop+casl+ldapr-addr-casal.s
$GCC $GCCOPTS $LINKOPTS -o TreiberPop+casl+ldar-addr-casal.exe affinity.o outs.o utils.o litmus_rand.o TreiberPop+casl+ldar-addr-casal.c
$GCC $GCCOPTS -S TreiberPop+casl+ldar-addr-casal.c && awk -f show.awk TreiberPop+casl+ldar-addr-casal.s > TreiberPop+casl+ldar-addr-casal.t && /bin/rm TreiberPop+casl+ldar-addr-casal.s
$GCC $GCCOPTS $LINKOPTS -o TreiberPop+casl+ldr-addr-casal.exe affinity.o outs.o utils.o litmus_rand.o TreiberPop+casl+ldr-addr-casal.c
$GCC $GCCOPTS -S TreiberPop+casl+ldr-addr-casal.c && awk -f show.awk TreiberPop+casl+ldr-addr-casal.s > TreiberPop+casl+ldr-addr-casal.t && /bin/rm TreiberPop+casl+ldr-addr-casal.s
$GCC $GCCOPTS $LINKOPTS -o WRC+data+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+data+addr.c
$GCC $GCCOPTS -S WRC+data+addr.c && awk -f show.awk WRC+data+addr.s > WRC+data+addr.t && /bin/rm WRC+data+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+data+poap.exe affinity.o outs.o utils.o litmus_rand.o WRC+data+poap.c
$GCC $GCCOPTS -S WRC+data+poap.c && awk -f show.awk WRC+data+poap.s > WRC+data+poap.t && /bin/rm WRC+data+poap.s
$GCC $GCCOPTS $LINKOPTS -o WRC+data+poqp.exe affinity.o outs.o utils.o litmus_rand.o WRC+data+poqp.c
$GCC $GCCOPTS -S WRC+data+poqp.c && awk -f show.awk WRC+data+poqp.s > WRC+data+poqp.t && /bin/rm WRC+data+poqp.s
$GCC $GCCOPTS $LINKOPTS -o WRC+popl+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+popl+addr.c
$GCC $GCCOPTS -S WRC+popl+addr.c && awk -f show.awk WRC+popl+addr.s > WRC+popl+addr.t && /bin/rm WRC+popl+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+popl+poap.exe affinity.o outs.o utils.o litmus_rand.o WRC+popl+poap.c
$GCC $GCCOPTS -S WRC+popl+poap.c && awk -f show.awk WRC+popl+poap.s > WRC+popl+poap.t && /bin/rm WRC+popl+poap.s
$GCC $GCCOPTS $LINKOPTS -o WRC+popl+poqp.exe affinity.o outs.o utils.o litmus_rand.o WRC+popl+poqp.c
$GCC $GCCOPTS -S WRC+popl+poqp.c && awk -f show.awk WRC+popl+poqp.s > WRC+popl+poqp.t && /bin/rm WRC+popl+poqp.s
$GCC $GCCOPTS $LINKOPTS -o WRC+poqp+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+poqp+addr.c
$GCC $GCCOPTS -S WRC+poqp+addr.c && awk -f show.awk WRC+poqp+addr.s > WRC+poqp+addr.t && /bin/rm WRC+poqp+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+poqp+poap.exe affinity.o outs.o utils.o litmus_rand.o WRC+poqp+poap.c
$GCC $GCCOPTS -S WRC+poqp+poap.c && awk -f show.awk WRC+poqp+poap.s > WRC+poqp+poap.t && /bin/rm WRC+poqp+poap.s
$GCC $GCCOPTS $LINKOPTS -o WRC+poqps.exe affinity.o outs.o utils.o litmus_rand.o WRC+poqps.c
$GCC $GCCOPTS -S WRC+poqps.c && awk -f show.awk WRC+poqps.s > WRC+poqps.t && /bin/rm WRC+poqps.s
