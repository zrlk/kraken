#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.ld+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.ld+dmb.st.c
$GCC $GCCOPTS -S 2+2W+dmb.ld+dmb.st.c && awk -f show.awk 2+2W+dmb.ld+dmb.st.s > 2+2W+dmb.ld+dmb.st.t && /bin/rm 2+2W+dmb.ld+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dmb.ld+dmb.sy.c && awk -f show.awk 2+2W+dmb.ld+dmb.sy.s > 2+2W+dmb.ld+dmb.sy.t && /bin/rm 2+2W+dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.ld+po.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.ld+po.c
$GCC $GCCOPTS -S 2+2W+dmb.ld+po.c && awk -f show.awk 2+2W+dmb.ld+po.s > 2+2W+dmb.ld+po.t && /bin/rm 2+2W+dmb.ld+po.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.ld+popl.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.ld+popl.c
$GCC $GCCOPTS -S 2+2W+dmb.ld+popl.c && awk -f show.awk 2+2W+dmb.ld+popl.s > 2+2W+dmb.ld+popl.t && /bin/rm 2+2W+dmb.ld+popl.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.lds.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.lds.c
$GCC $GCCOPTS -S 2+2W+dmb.lds.c && awk -f show.awk 2+2W+dmb.lds.s > 2+2W+dmb.lds.t && /bin/rm 2+2W+dmb.lds.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.st+dmb.sy.c
$GCC $GCCOPTS -S 2+2W+dmb.st+dmb.sy.c && awk -f show.awk 2+2W+dmb.st+dmb.sy.s > 2+2W+dmb.st+dmb.sy.t && /bin/rm 2+2W+dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.st+po.c
$GCC $GCCOPTS -S 2+2W+dmb.st+po.c && awk -f show.awk 2+2W+dmb.st+po.s > 2+2W+dmb.st+po.t && /bin/rm 2+2W+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.st+popl.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.st+popl.c
$GCC $GCCOPTS -S 2+2W+dmb.st+popl.c && awk -f show.awk 2+2W+dmb.st+popl.s > 2+2W+dmb.st+popl.t && /bin/rm 2+2W+dmb.st+popl.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sts.c
$GCC $GCCOPTS -S 2+2W+dmb.sts.c && awk -f show.awk 2+2W+dmb.sts.s > 2+2W+dmb.sts.t && /bin/rm 2+2W+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sy+po.c
$GCC $GCCOPTS -S 2+2W+dmb.sy+po.c && awk -f show.awk 2+2W+dmb.sy+po.s > 2+2W+dmb.sy+po.t && /bin/rm 2+2W+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sy+popl.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sy+popl.c
$GCC $GCCOPTS -S 2+2W+dmb.sy+popl.c && awk -f show.awk 2+2W+dmb.sy+popl.s > 2+2W+dmb.sy+popl.t && /bin/rm 2+2W+dmb.sy+popl.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sys.c
$GCC $GCCOPTS -S 2+2W+dmb.sys.c && awk -f show.awk 2+2W+dmb.sys.s > 2+2W+dmb.sys.t && /bin/rm 2+2W+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+po+popl.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+po+popl.c
$GCC $GCCOPTS -S 2+2W+po+popl.c && awk -f show.awk 2+2W+po+popl.s > 2+2W+po+popl.t && /bin/rm 2+2W+po+popl.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+popls.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+popls.c
$GCC $GCCOPTS -S 2+2W+popls.c && awk -f show.awk 2+2W+popls.s > 2+2W+popls.t && /bin/rm 2+2W+popls.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W.exe affinity.o outs.o utils.o litmus_rand.o 2+2W.c
$GCC $GCCOPTS -S 2+2W.c && awk -f show.awk 2+2W.s > 2+2W.t && /bin/rm 2+2W.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+addr+po.exe affinity.o outs.o utils.o litmus_rand.o IRIW+addr+po.c
$GCC $GCCOPTS -S IRIW+addr+po.c && awk -f show.awk IRIW+addr+po.s > IRIW+addr+po.t && /bin/rm IRIW+addr+po.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+addr+poap.exe affinity.o outs.o utils.o litmus_rand.o IRIW+addr+poap.c
$GCC $GCCOPTS -S IRIW+addr+poap.c && awk -f show.awk IRIW+addr+poap.s > IRIW+addr+poap.t && /bin/rm IRIW+addr+poap.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+addrs.exe affinity.o outs.o utils.o litmus_rand.o IRIW+addrs.c
$GCC $GCCOPTS -S IRIW+addrs.c && awk -f show.awk IRIW+addrs.s > IRIW+addrs.t && /bin/rm IRIW+addrs.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+dmb.sy+addr.exe affinity.o outs.o utils.o litmus_rand.o IRIW+dmb.sy+addr.c
$GCC $GCCOPTS -S IRIW+dmb.sy+addr.c && awk -f show.awk IRIW+dmb.sy+addr.s > IRIW+dmb.sy+addr.t && /bin/rm IRIW+dmb.sy+addr.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o IRIW+dmb.sy+po.c
$GCC $GCCOPTS -S IRIW+dmb.sy+po.c && awk -f show.awk IRIW+dmb.sy+po.s > IRIW+dmb.sy+po.t && /bin/rm IRIW+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+dmb.sy+poap.exe affinity.o outs.o utils.o litmus_rand.o IRIW+dmb.sy+poap.c
$GCC $GCCOPTS -S IRIW+dmb.sy+poap.c && awk -f show.awk IRIW+dmb.sy+poap.s > IRIW+dmb.sy+poap.t && /bin/rm IRIW+dmb.sy+poap.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o IRIW+dmb.sys.c
$GCC $GCCOPTS -S IRIW+dmb.sys.c && awk -f show.awk IRIW+dmb.sys.s > IRIW+dmb.sys.t && /bin/rm IRIW+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+po+poap.exe affinity.o outs.o utils.o litmus_rand.o IRIW+po+poap.c
$GCC $GCCOPTS -S IRIW+po+poap.c && awk -f show.awk IRIW+po+poap.s > IRIW+po+poap.t && /bin/rm IRIW+po+poap.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+poaps.exe affinity.o outs.o utils.o litmus_rand.o IRIW+poaps.c
$GCC $GCCOPTS -S IRIW+poaps.c && awk -f show.awk IRIW+poaps.s > IRIW+poaps.t && /bin/rm IRIW+poaps.s
$GCC $GCCOPTS $LINKOPTS -o IRIW.exe affinity.o outs.o utils.o litmus_rand.o IRIW.c
$GCC $GCCOPTS -S IRIW.c && awk -f show.awk IRIW.s > IRIW.t && /bin/rm IRIW.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.sy+data+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.sy+data+addr.c
$GCC $GCCOPTS -S ISA2+dmb.sy+data+addr.c && awk -f show.awk ISA2+dmb.sy+data+addr.s > ISA2+dmb.sy+data+addr.t && /bin/rm ISA2+dmb.sy+data+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.sy+data+po.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.sy+data+po.c
$GCC $GCCOPTS -S ISA2+dmb.sy+data+po.c && awk -f show.awk ISA2+dmb.sy+data+po.s > ISA2+dmb.sy+data+po.t && /bin/rm ISA2+dmb.sy+data+po.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.sy+data+poap.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.sy+data+poap.c
$GCC $GCCOPTS -S ISA2+dmb.sy+data+poap.c && awk -f show.awk ISA2+dmb.sy+data+poap.s > ISA2+dmb.sy+data+poap.t && /bin/rm ISA2+dmb.sy+data+poap.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.sy+po+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.sy+po+addr.c
$GCC $GCCOPTS -S ISA2+dmb.sy+po+addr.c && awk -f show.awk ISA2+dmb.sy+po+addr.s > ISA2+dmb.sy+po+addr.t && /bin/rm ISA2+dmb.sy+po+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.sy+po+po.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.sy+po+po.c
$GCC $GCCOPTS -S ISA2+dmb.sy+po+po.c && awk -f show.awk ISA2+dmb.sy+po+po.s > ISA2+dmb.sy+po+po.t && /bin/rm ISA2+dmb.sy+po+po.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.sy+po+poap.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.sy+po+poap.c
$GCC $GCCOPTS -S ISA2+dmb.sy+po+poap.c && awk -f show.awk ISA2+dmb.sy+po+poap.s > ISA2+dmb.sy+po+poap.t && /bin/rm ISA2+dmb.sy+po+poap.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.sy+poap+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.sy+poap+addr.c
$GCC $GCCOPTS -S ISA2+dmb.sy+poap+addr.c && awk -f show.awk ISA2+dmb.sy+poap+addr.s > ISA2+dmb.sy+poap+addr.t && /bin/rm ISA2+dmb.sy+poap+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.sy+poap+po.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.sy+poap+po.c
$GCC $GCCOPTS -S ISA2+dmb.sy+poap+po.c && awk -f show.awk ISA2+dmb.sy+poap+po.s > ISA2+dmb.sy+poap+po.t && /bin/rm ISA2+dmb.sy+poap+po.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.sy+poap+poap.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.sy+poap+poap.c
$GCC $GCCOPTS -S ISA2+dmb.sy+poap+poap.c && awk -f show.awk ISA2+dmb.sy+poap+poap.s > ISA2+dmb.sy+poap+poap.t && /bin/rm ISA2+dmb.sy+poap+poap.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+data+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+data+addr.c
$GCC $GCCOPTS -S ISA2+po+data+addr.c && awk -f show.awk ISA2+po+data+addr.s > ISA2+po+data+addr.t && /bin/rm ISA2+po+data+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+data+po.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+data+po.c
$GCC $GCCOPTS -S ISA2+po+data+po.c && awk -f show.awk ISA2+po+data+po.s > ISA2+po+data+po.t && /bin/rm ISA2+po+data+po.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+data+poap.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+data+poap.c
$GCC $GCCOPTS -S ISA2+po+data+poap.c && awk -f show.awk ISA2+po+data+poap.s > ISA2+po+data+poap.t && /bin/rm ISA2+po+data+poap.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+po+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+po+addr.c
$GCC $GCCOPTS -S ISA2+po+po+addr.c && awk -f show.awk ISA2+po+po+addr.s > ISA2+po+po+addr.t && /bin/rm ISA2+po+po+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+po+poap.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+po+poap.c
$GCC $GCCOPTS -S ISA2+po+po+poap.c && awk -f show.awk ISA2+po+po+poap.s > ISA2+po+po+poap.t && /bin/rm ISA2+po+po+poap.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+poap+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+poap+addr.c
$GCC $GCCOPTS -S ISA2+po+poap+addr.c && awk -f show.awk ISA2+po+poap+addr.s > ISA2+po+poap+addr.t && /bin/rm ISA2+po+poap+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+poap+po.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+poap+po.c
$GCC $GCCOPTS -S ISA2+po+poap+po.c && awk -f show.awk ISA2+po+poap+po.s > ISA2+po+poap+po.t && /bin/rm ISA2+po+poap+po.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+poap+poap.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+poap+poap.c
$GCC $GCCOPTS -S ISA2+po+poap+poap.c && awk -f show.awk ISA2+po+poap+poap.s > ISA2+po+poap+poap.t && /bin/rm ISA2+po+poap+poap.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+popl+data+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+popl+data+addr.c
$GCC $GCCOPTS -S ISA2+popl+data+addr.c && awk -f show.awk ISA2+popl+data+addr.s > ISA2+popl+data+addr.t && /bin/rm ISA2+popl+data+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+popl+data+po.exe affinity.o outs.o utils.o litmus_rand.o ISA2+popl+data+po.c
$GCC $GCCOPTS -S ISA2+popl+data+po.c && awk -f show.awk ISA2+popl+data+po.s > ISA2+popl+data+po.t && /bin/rm ISA2+popl+data+po.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+popl+data+poap.exe affinity.o outs.o utils.o litmus_rand.o ISA2+popl+data+poap.c
$GCC $GCCOPTS -S ISA2+popl+data+poap.c && awk -f show.awk ISA2+popl+data+poap.s > ISA2+popl+data+poap.t && /bin/rm ISA2+popl+data+poap.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+popl+po+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+popl+po+addr.c
$GCC $GCCOPTS -S ISA2+popl+po+addr.c && awk -f show.awk ISA2+popl+po+addr.s > ISA2+popl+po+addr.t && /bin/rm ISA2+popl+po+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+popl+po+po.exe affinity.o outs.o utils.o litmus_rand.o ISA2+popl+po+po.c
$GCC $GCCOPTS -S ISA2+popl+po+po.c && awk -f show.awk ISA2+popl+po+po.s > ISA2+popl+po+po.t && /bin/rm ISA2+popl+po+po.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+popl+po+poap.exe affinity.o outs.o utils.o litmus_rand.o ISA2+popl+po+poap.c
$GCC $GCCOPTS -S ISA2+popl+po+poap.c && awk -f show.awk ISA2+popl+po+poap.s > ISA2+popl+po+poap.t && /bin/rm ISA2+popl+po+poap.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+popl+poap+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+popl+poap+addr.c
$GCC $GCCOPTS -S ISA2+popl+poap+addr.c && awk -f show.awk ISA2+popl+poap+addr.s > ISA2+popl+poap+addr.t && /bin/rm ISA2+popl+poap+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+popl+poap+po.exe affinity.o outs.o utils.o litmus_rand.o ISA2+popl+poap+po.c
$GCC $GCCOPTS -S ISA2+popl+poap+po.c && awk -f show.awk ISA2+popl+poap+po.s > ISA2+popl+poap+po.t && /bin/rm ISA2+popl+poap+po.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+popl+poap+poap.exe affinity.o outs.o utils.o litmus_rand.o ISA2+popl+poap+poap.c
$GCC $GCCOPTS -S ISA2+popl+poap+poap.c && awk -f show.awk ISA2+popl+poap+poap.s > ISA2+popl+poap+poap.t && /bin/rm ISA2+popl+poap+poap.s
$GCC $GCCOPTS $LINKOPTS -o ISA2.exe affinity.o outs.o utils.o litmus_rand.o ISA2.c
$GCC $GCCOPTS -S ISA2.c && awk -f show.awk ISA2.s > ISA2.t && /bin/rm ISA2.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr+ctrl.exe affinity.o outs.o utils.o litmus_rand.o LB+addr+ctrl.c
$GCC $GCCOPTS -S LB+addr+ctrl.c && awk -f show.awk LB+addr+ctrl.s > LB+addr+ctrl.t && /bin/rm LB+addr+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr+data.exe affinity.o outs.o utils.o litmus_rand.o LB+addr+data.c
$GCC $GCCOPTS -S LB+addr+data.c && awk -f show.awk LB+addr+data.s > LB+addr+data.t && /bin/rm LB+addr+data.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr+po.exe affinity.o outs.o utils.o litmus_rand.o LB+addr+po.c
$GCC $GCCOPTS -S LB+addr+po.c && awk -f show.awk LB+addr+po.s > LB+addr+po.t && /bin/rm LB+addr+po.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr+poal.exe affinity.o outs.o utils.o litmus_rand.o LB+addr+poal.c
$GCC $GCCOPTS -S LB+addr+poal.c && awk -f show.awk LB+addr+poal.s > LB+addr+poal.t && /bin/rm LB+addr+poal.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr+poap.exe affinity.o outs.o utils.o litmus_rand.o LB+addr+poap.c
$GCC $GCCOPTS -S LB+addr+poap.c && awk -f show.awk LB+addr+poap.s > LB+addr+poap.t && /bin/rm LB+addr+poap.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr+popl.exe affinity.o outs.o utils.o litmus_rand.o LB+addr+popl.c
$GCC $GCCOPTS -S LB+addr+popl.c && awk -f show.awk LB+addr+popl.s > LB+addr+popl.t && /bin/rm LB+addr+popl.s
$GCC $GCCOPTS $LINKOPTS -o LB+addrs.exe affinity.o outs.o utils.o litmus_rand.o LB+addrs.c
$GCC $GCCOPTS -S LB+addrs.c && awk -f show.awk LB+addrs.s > LB+addrs.t && /bin/rm LB+addrs.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl+po.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl+po.c
$GCC $GCCOPTS -S LB+ctrl+po.c && awk -f show.awk LB+ctrl+po.s > LB+ctrl+po.t && /bin/rm LB+ctrl+po.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl+poal.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl+poal.c
$GCC $GCCOPTS -S LB+ctrl+poal.c && awk -f show.awk LB+ctrl+poal.s > LB+ctrl+poal.t && /bin/rm LB+ctrl+poal.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl+poap.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl+poap.c
$GCC $GCCOPTS -S LB+ctrl+poap.c && awk -f show.awk LB+ctrl+poap.s > LB+ctrl+poap.t && /bin/rm LB+ctrl+poap.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl+popl.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl+popl.c
$GCC $GCCOPTS -S LB+ctrl+popl.c && awk -f show.awk LB+ctrl+popl.s > LB+ctrl+popl.t && /bin/rm LB+ctrl+popl.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrls.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrls.c
$GCC $GCCOPTS -S LB+ctrls.c && awk -f show.awk LB+ctrls.s > LB+ctrls.t && /bin/rm LB+ctrls.s
$GCC $GCCOPTS $LINKOPTS -o LB+data+ctrl.exe affinity.o outs.o utils.o litmus_rand.o LB+data+ctrl.c
$GCC $GCCOPTS -S LB+data+ctrl.c && awk -f show.awk LB+data+ctrl.s > LB+data+ctrl.t && /bin/rm LB+data+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o LB+data+po.exe affinity.o outs.o utils.o litmus_rand.o LB+data+po.c
$GCC $GCCOPTS -S LB+data+po.c && awk -f show.awk LB+data+po.s > LB+data+po.t && /bin/rm LB+data+po.s
$GCC $GCCOPTS $LINKOPTS -o LB+data+poal.exe affinity.o outs.o utils.o litmus_rand.o LB+data+poal.c
$GCC $GCCOPTS -S LB+data+poal.c && awk -f show.awk LB+data+poal.s > LB+data+poal.t && /bin/rm LB+data+poal.s
$GCC $GCCOPTS $LINKOPTS -o LB+data+poap.exe affinity.o outs.o utils.o litmus_rand.o LB+data+poap.c
$GCC $GCCOPTS -S LB+data+poap.c && awk -f show.awk LB+data+poap.s > LB+data+poap.t && /bin/rm LB+data+poap.s
$GCC $GCCOPTS $LINKOPTS -o LB+data+popl.exe affinity.o outs.o utils.o litmus_rand.o LB+data+popl.c
$GCC $GCCOPTS -S LB+data+popl.c && awk -f show.awk LB+data+popl.s > LB+data+popl.t && /bin/rm LB+data+popl.s
$GCC $GCCOPTS $LINKOPTS -o LB+datas.exe affinity.o outs.o utils.o litmus_rand.o LB+datas.c
$GCC $GCCOPTS -S LB+datas.c && awk -f show.awk LB+datas.s > LB+datas.t && /bin/rm LB+datas.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.ld+addr.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.ld+addr.c
$GCC $GCCOPTS -S LB+dmb.ld+addr.c && awk -f show.awk LB+dmb.ld+addr.s > LB+dmb.ld+addr.t && /bin/rm LB+dmb.ld+addr.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.ld+ctrl.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.ld+ctrl.c
$GCC $GCCOPTS -S LB+dmb.ld+ctrl.c && awk -f show.awk LB+dmb.ld+ctrl.s > LB+dmb.ld+ctrl.t && /bin/rm LB+dmb.ld+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.ld+data.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.ld+data.c
$GCC $GCCOPTS -S LB+dmb.ld+data.c && awk -f show.awk LB+dmb.ld+data.s > LB+dmb.ld+data.t && /bin/rm LB+dmb.ld+data.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+dmb.ld+dmb.sy.c && awk -f show.awk LB+dmb.ld+dmb.sy.s > LB+dmb.ld+dmb.sy.t && /bin/rm LB+dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.ld+po.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.ld+po.c
$GCC $GCCOPTS -S LB+dmb.ld+po.c && awk -f show.awk LB+dmb.ld+po.s > LB+dmb.ld+po.t && /bin/rm LB+dmb.ld+po.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.ld+poal.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.ld+poal.c
$GCC $GCCOPTS -S LB+dmb.ld+poal.c && awk -f show.awk LB+dmb.ld+poal.s > LB+dmb.ld+poal.t && /bin/rm LB+dmb.ld+poal.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.ld+poap.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.ld+poap.c
$GCC $GCCOPTS -S LB+dmb.ld+poap.c && awk -f show.awk LB+dmb.ld+poap.s > LB+dmb.ld+poap.t && /bin/rm LB+dmb.ld+poap.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.ld+popl.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.ld+popl.c
$GCC $GCCOPTS -S LB+dmb.ld+popl.c && awk -f show.awk LB+dmb.ld+popl.s > LB+dmb.ld+popl.t && /bin/rm LB+dmb.ld+popl.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.lds.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.lds.c
$GCC $GCCOPTS -S LB+dmb.lds.c && awk -f show.awk LB+dmb.lds.s > LB+dmb.lds.t && /bin/rm LB+dmb.lds.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+addr.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+addr.c
$GCC $GCCOPTS -S LB+dmb.sy+addr.c && awk -f show.awk LB+dmb.sy+addr.s > LB+dmb.sy+addr.t && /bin/rm LB+dmb.sy+addr.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+ctrl.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+ctrl.c
$GCC $GCCOPTS -S LB+dmb.sy+ctrl.c && awk -f show.awk LB+dmb.sy+ctrl.s > LB+dmb.sy+ctrl.t && /bin/rm LB+dmb.sy+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+data.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+data.c
$GCC $GCCOPTS -S LB+dmb.sy+data.c && awk -f show.awk LB+dmb.sy+data.s > LB+dmb.sy+data.t && /bin/rm LB+dmb.sy+data.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+po.c
$GCC $GCCOPTS -S LB+dmb.sy+po.c && awk -f show.awk LB+dmb.sy+po.s > LB+dmb.sy+po.t && /bin/rm LB+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+poal.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+poal.c
$GCC $GCCOPTS -S LB+dmb.sy+poal.c && awk -f show.awk LB+dmb.sy+poal.s > LB+dmb.sy+poal.t && /bin/rm LB+dmb.sy+poal.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+poap.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+poap.c
$GCC $GCCOPTS -S LB+dmb.sy+poap.c && awk -f show.awk LB+dmb.sy+poap.s > LB+dmb.sy+poap.t && /bin/rm LB+dmb.sy+poap.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+popl.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+popl.c
$GCC $GCCOPTS -S LB+dmb.sy+popl.c && awk -f show.awk LB+dmb.sy+popl.s > LB+dmb.sy+popl.t && /bin/rm LB+dmb.sy+popl.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sys.c
$GCC $GCCOPTS -S LB+dmb.sys.c && awk -f show.awk LB+dmb.sys.s > LB+dmb.sys.t && /bin/rm LB+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o LB+po+poal.exe affinity.o outs.o utils.o litmus_rand.o LB+po+poal.c
$GCC $GCCOPTS -S LB+po+poal.c && awk -f show.awk LB+po+poal.s > LB+po+poal.t && /bin/rm LB+po+poal.s
$GCC $GCCOPTS $LINKOPTS -o LB+po+poap.exe affinity.o outs.o utils.o litmus_rand.o LB+po+poap.c
$GCC $GCCOPTS -S LB+po+poap.c && awk -f show.awk LB+po+poap.s > LB+po+poap.t && /bin/rm LB+po+poap.s
$GCC $GCCOPTS $LINKOPTS -o LB+po+popl.exe affinity.o outs.o utils.o litmus_rand.o LB+po+popl.c
$GCC $GCCOPTS -S LB+po+popl.c && awk -f show.awk LB+po+popl.s > LB+po+popl.t && /bin/rm LB+po+popl.s
$GCC $GCCOPTS $LINKOPTS -o LB+poals.exe affinity.o outs.o utils.o litmus_rand.o LB+poals.c
$GCC $GCCOPTS -S LB+poals.c && awk -f show.awk LB+poals.s > LB+poals.t && /bin/rm LB+poals.s
$GCC $GCCOPTS $LINKOPTS -o LB+poap+poal.exe affinity.o outs.o utils.o litmus_rand.o LB+poap+poal.c
$GCC $GCCOPTS -S LB+poap+poal.c && awk -f show.awk LB+poap+poal.s > LB+poap+poal.t && /bin/rm LB+poap+poal.s
$GCC $GCCOPTS $LINKOPTS -o LB+poaps.exe affinity.o outs.o utils.o litmus_rand.o LB+poaps.c
$GCC $GCCOPTS -S LB+poaps.c && awk -f show.awk LB+poaps.s > LB+poaps.t && /bin/rm LB+poaps.s
$GCC $GCCOPTS $LINKOPTS -o LB+popl+poal.exe affinity.o outs.o utils.o litmus_rand.o LB+popl+poal.c
$GCC $GCCOPTS -S LB+popl+poal.c && awk -f show.awk LB+popl+poal.s > LB+popl+poal.t && /bin/rm LB+popl+poal.s
$GCC $GCCOPTS $LINKOPTS -o LB+popl+poap.exe affinity.o outs.o utils.o litmus_rand.o LB+popl+poap.c
$GCC $GCCOPTS -S LB+popl+poap.c && awk -f show.awk LB+popl+poap.s > LB+popl+poap.t && /bin/rm LB+popl+poap.s
$GCC $GCCOPTS $LINKOPTS -o LB+popls.exe affinity.o outs.o utils.o litmus_rand.o LB+popls.c
$GCC $GCCOPTS -S LB+popls.c && awk -f show.awk LB+popls.s > LB+popls.t && /bin/rm LB+popls.s
$GCC $GCCOPTS $LINKOPTS -o LB+rel+ctrl+ctrl+popl.exe affinity.o outs.o utils.o litmus_rand.o LB+rel+ctrl+ctrl+popl.c
$GCC $GCCOPTS -S LB+rel+ctrl+ctrl+popl.c && awk -f show.awk LB+rel+ctrl+ctrl+popl.s > LB+rel+ctrl+ctrl+popl.t && /bin/rm LB+rel+ctrl+ctrl+popl.s
$GCC $GCCOPTS $LINKOPTS -o LB+rel+ctrl+ctrls.exe affinity.o outs.o utils.o litmus_rand.o LB+rel+ctrl+ctrls.c
$GCC $GCCOPTS -S LB+rel+ctrl+ctrls.c && awk -f show.awk LB+rel+ctrl+ctrls.s > LB+rel+ctrl+ctrls.t && /bin/rm LB+rel+ctrl+ctrls.s
$GCC $GCCOPTS $LINKOPTS -o LB+rel+ctrl+popls.exe affinity.o outs.o utils.o litmus_rand.o LB+rel+ctrl+popls.c
$GCC $GCCOPTS -S LB+rel+ctrl+popls.c && awk -f show.awk LB+rel+ctrl+popls.s > LB+rel+ctrl+popls.t && /bin/rm LB+rel+ctrl+popls.s
$GCC $GCCOPTS $LINKOPTS -o LB.exe affinity.o outs.o utils.o litmus_rand.o LB.c
$GCC $GCCOPTS -S LB.c && awk -f show.awk LB.s > LB.t && /bin/rm LB.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.ld+addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.ld+addr.c
$GCC $GCCOPTS -S MP+dmb.ld+addr.c && awk -f show.awk MP+dmb.ld+addr.s > MP+dmb.ld+addr.t && /bin/rm MP+dmb.ld+addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.ld+ctrl.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.ld+ctrl.c
$GCC $GCCOPTS -S MP+dmb.ld+ctrl.c && awk -f show.awk MP+dmb.ld+ctrl.s > MP+dmb.ld+ctrl.t && /bin/rm MP+dmb.ld+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.ld+ctrlisb.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.ld+ctrlisb.c
$GCC $GCCOPTS -S MP+dmb.ld+ctrlisb.c && awk -f show.awk MP+dmb.ld+ctrlisb.s > MP+dmb.ld+ctrlisb.t && /bin/rm MP+dmb.ld+ctrlisb.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.ld+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.ld+dmb.st.c
$GCC $GCCOPTS -S MP+dmb.ld+dmb.st.c && awk -f show.awk MP+dmb.ld+dmb.st.s > MP+dmb.ld+dmb.st.t && /bin/rm MP+dmb.ld+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.ld+dmb.sy.c && awk -f show.awk MP+dmb.ld+dmb.sy.s > MP+dmb.ld+dmb.sy.t && /bin/rm MP+dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.ld+po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.ld+po.c
$GCC $GCCOPTS -S MP+dmb.ld+po.c && awk -f show.awk MP+dmb.ld+po.s > MP+dmb.ld+po.t && /bin/rm MP+dmb.ld+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.ld+poap.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.ld+poap.c
$GCC $GCCOPTS -S MP+dmb.ld+poap.c && awk -f show.awk MP+dmb.ld+poap.s > MP+dmb.ld+poap.t && /bin/rm MP+dmb.ld+poap.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.ld+poqp.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.ld+poqp.c
$GCC $GCCOPTS -S MP+dmb.ld+poqp.c && awk -f show.awk MP+dmb.ld+poqp.s > MP+dmb.ld+poqp.t && /bin/rm MP+dmb.ld+poqp.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.lds.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.lds.c
$GCC $GCCOPTS -S MP+dmb.lds.c && awk -f show.awk MP+dmb.lds.s > MP+dmb.lds.t && /bin/rm MP+dmb.lds.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+addr.c
$GCC $GCCOPTS -S MP+dmb.st+addr.c && awk -f show.awk MP+dmb.st+addr.s > MP+dmb.st+addr.t && /bin/rm MP+dmb.st+addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+ctrl.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+ctrl.c
$GCC $GCCOPTS -S MP+dmb.st+ctrl.c && awk -f show.awk MP+dmb.st+ctrl.s > MP+dmb.st+ctrl.t && /bin/rm MP+dmb.st+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+ctrlisb.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+ctrlisb.c
$GCC $GCCOPTS -S MP+dmb.st+ctrlisb.c && awk -f show.awk MP+dmb.st+ctrlisb.s > MP+dmb.st+ctrlisb.t && /bin/rm MP+dmb.st+ctrlisb.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.st+dmb.ld.c && awk -f show.awk MP+dmb.st+dmb.ld.s > MP+dmb.st+dmb.ld.t && /bin/rm MP+dmb.st+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+dmb.sy.c
$GCC $GCCOPTS -S MP+dmb.st+dmb.sy.c && awk -f show.awk MP+dmb.st+dmb.sy.s > MP+dmb.st+dmb.sy.t && /bin/rm MP+dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+po.c
$GCC $GCCOPTS -S MP+dmb.st+po.c && awk -f show.awk MP+dmb.st+po.s > MP+dmb.st+po.t && /bin/rm MP+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+poap.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+poap.c
$GCC $GCCOPTS -S MP+dmb.st+poap.c && awk -f show.awk MP+dmb.st+poap.s > MP+dmb.st+poap.t && /bin/rm MP+dmb.st+poap.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+poqp.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+poqp.c
$GCC $GCCOPTS -S MP+dmb.st+poqp.c && awk -f show.awk MP+dmb.st+poqp.s > MP+dmb.st+poqp.t && /bin/rm MP+dmb.st+poqp.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sts.c
$GCC $GCCOPTS -S MP+dmb.sts.c && awk -f show.awk MP+dmb.sts.s > MP+dmb.sts.t && /bin/rm MP+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+addr.c
$GCC $GCCOPTS -S MP+dmb.sy+addr.c && awk -f show.awk MP+dmb.sy+addr.s > MP+dmb.sy+addr.t && /bin/rm MP+dmb.sy+addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ctrl.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ctrl.c
$GCC $GCCOPTS -S MP+dmb.sy+ctrl.c && awk -f show.awk MP+dmb.sy+ctrl.s > MP+dmb.sy+ctrl.t && /bin/rm MP+dmb.sy+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ctrlisb.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ctrlisb.c
$GCC $GCCOPTS -S MP+dmb.sy+ctrlisb.c && awk -f show.awk MP+dmb.sy+ctrlisb.s > MP+dmb.sy+ctrlisb.t && /bin/rm MP+dmb.sy+ctrlisb.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+dmb.ld.c && awk -f show.awk MP+dmb.sy+dmb.ld.s > MP+dmb.sy+dmb.ld.t && /bin/rm MP+dmb.sy+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dmb.st.c
$GCC $GCCOPTS -S MP+dmb.sy+dmb.st.c && awk -f show.awk MP+dmb.sy+dmb.st.s > MP+dmb.sy+dmb.st.t && /bin/rm MP+dmb.sy+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+po.c
$GCC $GCCOPTS -S MP+dmb.sy+po.c && awk -f show.awk MP+dmb.sy+po.s > MP+dmb.sy+po.t && /bin/rm MP+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+poap.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+poap.c
$GCC $GCCOPTS -S MP+dmb.sy+poap.c && awk -f show.awk MP+dmb.sy+poap.s > MP+dmb.sy+poap.t && /bin/rm MP+dmb.sy+poap.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+poqp.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+poqp.c
$GCC $GCCOPTS -S MP+dmb.sy+poqp.c && awk -f show.awk MP+dmb.sy+poqp.s > MP+dmb.sy+poqp.t && /bin/rm MP+dmb.sy+poqp.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sys.c
$GCC $GCCOPTS -S MP+dmb.sys.c && awk -f show.awk MP+dmb.sys.s > MP+dmb.sys.t && /bin/rm MP+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+addr.exe affinity.o outs.o utils.o litmus_rand.o MP+po+addr.c
$GCC $GCCOPTS -S MP+po+addr.c && awk -f show.awk MP+po+addr.s > MP+po+addr.t && /bin/rm MP+po+addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+ctrl.exe affinity.o outs.o utils.o litmus_rand.o MP+po+ctrl.c
$GCC $GCCOPTS -S MP+po+ctrl.c && awk -f show.awk MP+po+ctrl.s > MP+po+ctrl.t && /bin/rm MP+po+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+ctrlisb.exe affinity.o outs.o utils.o litmus_rand.o MP+po+ctrlisb.c
$GCC $GCCOPTS -S MP+po+ctrlisb.c && awk -f show.awk MP+po+ctrlisb.s > MP+po+ctrlisb.t && /bin/rm MP+po+ctrlisb.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+po+dmb.ld.c
$GCC $GCCOPTS -S MP+po+dmb.ld.c && awk -f show.awk MP+po+dmb.ld.s > MP+po+dmb.ld.t && /bin/rm MP+po+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o MP+po+dmb.st.c
$GCC $GCCOPTS -S MP+po+dmb.st.c && awk -f show.awk MP+po+dmb.st.s > MP+po+dmb.st.t && /bin/rm MP+po+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+po+dmb.sy.c
$GCC $GCCOPTS -S MP+po+dmb.sy.c && awk -f show.awk MP+po+dmb.sy.s > MP+po+dmb.sy.t && /bin/rm MP+po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+poap.exe affinity.o outs.o utils.o litmus_rand.o MP+po+poap.c
$GCC $GCCOPTS -S MP+po+poap.c && awk -f show.awk MP+po+poap.s > MP+po+poap.t && /bin/rm MP+po+poap.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+poqp.exe affinity.o outs.o utils.o litmus_rand.o MP+po+poqp.c
$GCC $GCCOPTS -S MP+po+poqp.c && awk -f show.awk MP+po+poqp.s > MP+po+poqp.t && /bin/rm MP+po+poqp.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+addr.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+addr.c
$GCC $GCCOPTS -S MP+popl+addr.c && awk -f show.awk MP+popl+addr.s > MP+popl+addr.t && /bin/rm MP+popl+addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+ctrl.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+ctrl.c
$GCC $GCCOPTS -S MP+popl+ctrl.c && awk -f show.awk MP+popl+ctrl.s > MP+popl+ctrl.t && /bin/rm MP+popl+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+ctrlisb.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+ctrlisb.c
$GCC $GCCOPTS -S MP+popl+ctrlisb.c && awk -f show.awk MP+popl+ctrlisb.s > MP+popl+ctrlisb.t && /bin/rm MP+popl+ctrlisb.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+dmb.ld.c
$GCC $GCCOPTS -S MP+popl+dmb.ld.c && awk -f show.awk MP+popl+dmb.ld.s > MP+popl+dmb.ld.t && /bin/rm MP+popl+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+dmb.st.c
$GCC $GCCOPTS -S MP+popl+dmb.st.c && awk -f show.awk MP+popl+dmb.st.s > MP+popl+dmb.st.t && /bin/rm MP+popl+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+dmb.sy.c
$GCC $GCCOPTS -S MP+popl+dmb.sy.c && awk -f show.awk MP+popl+dmb.sy.s > MP+popl+dmb.sy.t && /bin/rm MP+popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+po.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+po.c
$GCC $GCCOPTS -S MP+popl+po.c && awk -f show.awk MP+popl+po.s > MP+popl+po.t && /bin/rm MP+popl+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+poap.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+poap.c
$GCC $GCCOPTS -S MP+popl+poap.c && awk -f show.awk MP+popl+poap.s > MP+popl+poap.t && /bin/rm MP+popl+poap.s
$GCC $GCCOPTS $LINKOPTS -o MP+popl+poqp.exe affinity.o outs.o utils.o litmus_rand.o MP+popl+poqp.c
$GCC $GCCOPTS -S MP+popl+poqp.c && awk -f show.awk MP+popl+poqp.s > MP+popl+poqp.t && /bin/rm MP+popl+poqp.s
$GCC $GCCOPTS $LINKOPTS -o MP.exe affinity.o outs.o utils.o litmus_rand.o MP.c
$GCC $GCCOPTS -S MP.c && awk -f show.awk MP.s > MP.t && /bin/rm MP.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.ld+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.ld+dmb.st.c
$GCC $GCCOPTS -S R+dmb.ld+dmb.st.c && awk -f show.awk R+dmb.ld+dmb.st.s > R+dmb.ld+dmb.st.t && /bin/rm R+dmb.ld+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S R+dmb.ld+dmb.sy.c && awk -f show.awk R+dmb.ld+dmb.sy.s > R+dmb.ld+dmb.sy.t && /bin/rm R+dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.ld+po.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.ld+po.c
$GCC $GCCOPTS -S R+dmb.ld+po.c && awk -f show.awk R+dmb.ld+po.s > R+dmb.ld+po.t && /bin/rm R+dmb.ld+po.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.ld+pola.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.ld+pola.c
$GCC $GCCOPTS -S R+dmb.ld+pola.c && awk -f show.awk R+dmb.ld+pola.s > R+dmb.ld+pola.t && /bin/rm R+dmb.ld+pola.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.ld+polp.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.ld+polp.c
$GCC $GCCOPTS -S R+dmb.ld+polp.c && awk -f show.awk R+dmb.ld+polp.s > R+dmb.ld+polp.t && /bin/rm R+dmb.ld+polp.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.ld+polq.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.ld+polq.c
$GCC $GCCOPTS -S R+dmb.ld+polq.c && awk -f show.awk R+dmb.ld+polq.s > R+dmb.ld+polq.t && /bin/rm R+dmb.ld+polq.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.ld+popa.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.ld+popa.c
$GCC $GCCOPTS -S R+dmb.ld+popa.c && awk -f show.awk R+dmb.ld+popa.s > R+dmb.ld+popa.t && /bin/rm R+dmb.ld+popa.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.lds.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.lds.c
$GCC $GCCOPTS -S R+dmb.lds.c && awk -f show.awk R+dmb.lds.s > R+dmb.lds.t && /bin/rm R+dmb.lds.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+dmb.ld.c
$GCC $GCCOPTS -S R+dmb.st+dmb.ld.c && awk -f show.awk R+dmb.st+dmb.ld.s > R+dmb.st+dmb.ld.t && /bin/rm R+dmb.st+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+dmb.sy.c
$GCC $GCCOPTS -S R+dmb.st+dmb.sy.c && awk -f show.awk R+dmb.st+dmb.sy.s > R+dmb.st+dmb.sy.t && /bin/rm R+dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+po.c
$GCC $GCCOPTS -S R+dmb.st+po.c && awk -f show.awk R+dmb.st+po.s > R+dmb.st+po.t && /bin/rm R+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+pola.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+pola.c
$GCC $GCCOPTS -S R+dmb.st+pola.c && awk -f show.awk R+dmb.st+pola.s > R+dmb.st+pola.t && /bin/rm R+dmb.st+pola.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+polp.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+polp.c
$GCC $GCCOPTS -S R+dmb.st+polp.c && awk -f show.awk R+dmb.st+polp.s > R+dmb.st+polp.t && /bin/rm R+dmb.st+polp.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+polq.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+polq.c
$GCC $GCCOPTS -S R+dmb.st+polq.c && awk -f show.awk R+dmb.st+polq.s > R+dmb.st+polq.t && /bin/rm R+dmb.st+polq.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+popa.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+popa.c
$GCC $GCCOPTS -S R+dmb.st+popa.c && awk -f show.awk R+dmb.st+popa.s > R+dmb.st+popa.t && /bin/rm R+dmb.st+popa.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sts.c
$GCC $GCCOPTS -S R+dmb.sts.c && awk -f show.awk R+dmb.sts.s > R+dmb.sts.t && /bin/rm R+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.ld.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.ld.c && awk -f show.awk R+dmb.sy+dmb.ld.s > R+dmb.sy+dmb.ld.t && /bin/rm R+dmb.sy+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+dmb.st.c
$GCC $GCCOPTS -S R+dmb.sy+dmb.st.c && awk -f show.awk R+dmb.sy+dmb.st.s > R+dmb.sy+dmb.st.t && /bin/rm R+dmb.sy+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+po.c
$GCC $GCCOPTS -S R+dmb.sy+po.c && awk -f show.awk R+dmb.sy+po.s > R+dmb.sy+po.t && /bin/rm R+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+pola.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+pola.c
$GCC $GCCOPTS -S R+dmb.sy+pola.c && awk -f show.awk R+dmb.sy+pola.s > R+dmb.sy+pola.t && /bin/rm R+dmb.sy+pola.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+polp.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+polp.c
$GCC $GCCOPTS -S R+dmb.sy+polp.c && awk -f show.awk R+dmb.sy+polp.s > R+dmb.sy+polp.t && /bin/rm R+dmb.sy+polp.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+polq.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+polq.c
$GCC $GCCOPTS -S R+dmb.sy+polq.c && awk -f show.awk R+dmb.sy+polq.s > R+dmb.sy+polq.t && /bin/rm R+dmb.sy+polq.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+popa.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+popa.c
$GCC $GCCOPTS -S R+dmb.sy+popa.c && awk -f show.awk R+dmb.sy+popa.s > R+dmb.sy+popa.t && /bin/rm R+dmb.sy+popa.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sys.c
$GCC $GCCOPTS -S R+dmb.sys.c && awk -f show.awk R+dmb.sys.s > R+dmb.sys.t && /bin/rm R+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o R+po+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o R+po+dmb.ld.c
$GCC $GCCOPTS -S R+po+dmb.ld.c && awk -f show.awk R+po+dmb.ld.s > R+po+dmb.ld.t && /bin/rm R+po+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o R+po+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o R+po+dmb.st.c
$GCC $GCCOPTS -S R+po+dmb.st.c && awk -f show.awk R+po+dmb.st.s > R+po+dmb.st.t && /bin/rm R+po+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o R+po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+po+dmb.sy.c
$GCC $GCCOPTS -S R+po+dmb.sy.c && awk -f show.awk R+po+dmb.sy.s > R+po+dmb.sy.t && /bin/rm R+po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+po+pola.exe affinity.o outs.o utils.o litmus_rand.o R+po+pola.c
$GCC $GCCOPTS -S R+po+pola.c && awk -f show.awk R+po+pola.s > R+po+pola.t && /bin/rm R+po+pola.s
$GCC $GCCOPTS $LINKOPTS -o R+po+polp.exe affinity.o outs.o utils.o litmus_rand.o R+po+polp.c
$GCC $GCCOPTS -S R+po+polp.c && awk -f show.awk R+po+polp.s > R+po+polp.t && /bin/rm R+po+polp.s
$GCC $GCCOPTS $LINKOPTS -o R+po+polq.exe affinity.o outs.o utils.o litmus_rand.o R+po+polq.c
$GCC $GCCOPTS -S R+po+polq.c && awk -f show.awk R+po+polq.s > R+po+polq.t && /bin/rm R+po+polq.s
$GCC $GCCOPTS $LINKOPTS -o R+po+popa.exe affinity.o outs.o utils.o litmus_rand.o R+po+popa.c
$GCC $GCCOPTS -S R+po+popa.c && awk -f show.awk R+po+popa.s > R+po+popa.t && /bin/rm R+po+popa.s
$GCC $GCCOPTS $LINKOPTS -o R+popl+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o R+popl+dmb.ld.c
$GCC $GCCOPTS -S R+popl+dmb.ld.c && awk -f show.awk R+popl+dmb.ld.s > R+popl+dmb.ld.t && /bin/rm R+popl+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o R+popl+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o R+popl+dmb.st.c
$GCC $GCCOPTS -S R+popl+dmb.st.c && awk -f show.awk R+popl+dmb.st.s > R+popl+dmb.st.t && /bin/rm R+popl+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o R+popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+popl+dmb.sy.c
$GCC $GCCOPTS -S R+popl+dmb.sy.c && awk -f show.awk R+popl+dmb.sy.s > R+popl+dmb.sy.t && /bin/rm R+popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+popl+po.exe affinity.o outs.o utils.o litmus_rand.o R+popl+po.c
$GCC $GCCOPTS -S R+popl+po.c && awk -f show.awk R+popl+po.s > R+popl+po.t && /bin/rm R+popl+po.s
$GCC $GCCOPTS $LINKOPTS -o R+popl+pola.exe affinity.o outs.o utils.o litmus_rand.o R+popl+pola.c
$GCC $GCCOPTS -S R+popl+pola.c && awk -f show.awk R+popl+pola.s > R+popl+pola.t && /bin/rm R+popl+pola.s
$GCC $GCCOPTS $LINKOPTS -o R+popl+polp.exe affinity.o outs.o utils.o litmus_rand.o R+popl+polp.c
$GCC $GCCOPTS -S R+popl+polp.c && awk -f show.awk R+popl+polp.s > R+popl+polp.t && /bin/rm R+popl+polp.s
$GCC $GCCOPTS $LINKOPTS -o R+popl+polq.exe affinity.o outs.o utils.o litmus_rand.o R+popl+polq.c
$GCC $GCCOPTS -S R+popl+polq.c && awk -f show.awk R+popl+polq.s > R+popl+polq.t && /bin/rm R+popl+polq.s
$GCC $GCCOPTS $LINKOPTS -o R+popl+popa.exe affinity.o outs.o utils.o litmus_rand.o R+popl+popa.c
$GCC $GCCOPTS -S R+popl+popa.c && awk -f show.awk R+popl+popa.s > R+popl+popa.t && /bin/rm R+popl+popa.s
$GCC $GCCOPTS $LINKOPTS -o R.exe affinity.o outs.o utils.o litmus_rand.o R.c
$GCC $GCCOPTS -S R.c && awk -f show.awk R.s > R.t && /bin/rm R.s
$GCC $GCCOPTS $LINKOPTS -o RWC+addr+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o RWC+addr+dmb.sy.c
$GCC $GCCOPTS -S RWC+addr+dmb.sy.c && awk -f show.awk RWC+addr+dmb.sy.s > RWC+addr+dmb.sy.t && /bin/rm RWC+addr+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o RWC+addr+po.exe affinity.o outs.o utils.o litmus_rand.o RWC+addr+po.c
$GCC $GCCOPTS -S RWC+addr+po.c && awk -f show.awk RWC+addr+po.s > RWC+addr+po.t && /bin/rm RWC+addr+po.s
$GCC $GCCOPTS $LINKOPTS -o RWC+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o RWC+dmb.sy+po.c
$GCC $GCCOPTS -S RWC+dmb.sy+po.c && awk -f show.awk RWC+dmb.sy+po.s > RWC+dmb.sy+po.t && /bin/rm RWC+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o RWC+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o RWC+dmb.sys.c
$GCC $GCCOPTS -S RWC+dmb.sys.c && awk -f show.awk RWC+dmb.sys.s > RWC+dmb.sys.t && /bin/rm RWC+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o RWC+po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o RWC+po+dmb.sy.c
$GCC $GCCOPTS -S RWC+po+dmb.sy.c && awk -f show.awk RWC+po+dmb.sy.s > RWC+po+dmb.sy.t && /bin/rm RWC+po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o RWC.exe affinity.o outs.o utils.o litmus_rand.o RWC.c
$GCC $GCCOPTS -S RWC.c && awk -f show.awk RWC.s > RWC.t && /bin/rm RWC.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.ld+addr.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.ld+addr.c
$GCC $GCCOPTS -S S+dmb.ld+addr.c && awk -f show.awk S+dmb.ld+addr.s > S+dmb.ld+addr.t && /bin/rm S+dmb.ld+addr.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.ld+ctrl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.ld+ctrl.c
$GCC $GCCOPTS -S S+dmb.ld+ctrl.c && awk -f show.awk S+dmb.ld+ctrl.s > S+dmb.ld+ctrl.t && /bin/rm S+dmb.ld+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.ld+data.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.ld+data.c
$GCC $GCCOPTS -S S+dmb.ld+data.c && awk -f show.awk S+dmb.ld+data.s > S+dmb.ld+data.t && /bin/rm S+dmb.ld+data.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S S+dmb.ld+dmb.sy.c && awk -f show.awk S+dmb.ld+dmb.sy.s > S+dmb.ld+dmb.sy.t && /bin/rm S+dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.ld+po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.ld+po.c
$GCC $GCCOPTS -S S+dmb.ld+po.c && awk -f show.awk S+dmb.ld+po.s > S+dmb.ld+po.t && /bin/rm S+dmb.ld+po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.ld+poal.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.ld+poal.c
$GCC $GCCOPTS -S S+dmb.ld+poal.c && awk -f show.awk S+dmb.ld+poal.s > S+dmb.ld+poal.t && /bin/rm S+dmb.ld+poal.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.ld+poap.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.ld+poap.c
$GCC $GCCOPTS -S S+dmb.ld+poap.c && awk -f show.awk S+dmb.ld+poap.s > S+dmb.ld+poap.t && /bin/rm S+dmb.ld+poap.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.ld+popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.ld+popl.c
$GCC $GCCOPTS -S S+dmb.ld+popl.c && awk -f show.awk S+dmb.ld+popl.s > S+dmb.ld+popl.t && /bin/rm S+dmb.ld+popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.lds.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.lds.c
$GCC $GCCOPTS -S S+dmb.lds.c && awk -f show.awk S+dmb.lds.s > S+dmb.lds.t && /bin/rm S+dmb.lds.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+addr.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+addr.c
$GCC $GCCOPTS -S S+dmb.st+addr.c && awk -f show.awk S+dmb.st+addr.s > S+dmb.st+addr.t && /bin/rm S+dmb.st+addr.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+ctrl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+ctrl.c
$GCC $GCCOPTS -S S+dmb.st+ctrl.c && awk -f show.awk S+dmb.st+ctrl.s > S+dmb.st+ctrl.t && /bin/rm S+dmb.st+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+data.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+data.c
$GCC $GCCOPTS -S S+dmb.st+data.c && awk -f show.awk S+dmb.st+data.s > S+dmb.st+data.t && /bin/rm S+dmb.st+data.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+dmb.ld.c
$GCC $GCCOPTS -S S+dmb.st+dmb.ld.c && awk -f show.awk S+dmb.st+dmb.ld.s > S+dmb.st+dmb.ld.t && /bin/rm S+dmb.st+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+dmb.sy.c
$GCC $GCCOPTS -S S+dmb.st+dmb.sy.c && awk -f show.awk S+dmb.st+dmb.sy.s > S+dmb.st+dmb.sy.t && /bin/rm S+dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+po.c
$GCC $GCCOPTS -S S+dmb.st+po.c && awk -f show.awk S+dmb.st+po.s > S+dmb.st+po.t && /bin/rm S+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+poal.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+poal.c
$GCC $GCCOPTS -S S+dmb.st+poal.c && awk -f show.awk S+dmb.st+poal.s > S+dmb.st+poal.t && /bin/rm S+dmb.st+poal.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+poap.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+poap.c
$GCC $GCCOPTS -S S+dmb.st+poap.c && awk -f show.awk S+dmb.st+poap.s > S+dmb.st+poap.t && /bin/rm S+dmb.st+poap.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+popl.c
$GCC $GCCOPTS -S S+dmb.st+popl.c && awk -f show.awk S+dmb.st+popl.s > S+dmb.st+popl.t && /bin/rm S+dmb.st+popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+addr.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+addr.c
$GCC $GCCOPTS -S S+dmb.sy+addr.c && awk -f show.awk S+dmb.sy+addr.s > S+dmb.sy+addr.t && /bin/rm S+dmb.sy+addr.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+ctrl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+ctrl.c
$GCC $GCCOPTS -S S+dmb.sy+ctrl.c && awk -f show.awk S+dmb.sy+ctrl.s > S+dmb.sy+ctrl.t && /bin/rm S+dmb.sy+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+data.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+data.c
$GCC $GCCOPTS -S S+dmb.sy+data.c && awk -f show.awk S+dmb.sy+data.s > S+dmb.sy+data.t && /bin/rm S+dmb.sy+data.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+dmb.ld.c
$GCC $GCCOPTS -S S+dmb.sy+dmb.ld.c && awk -f show.awk S+dmb.sy+dmb.ld.s > S+dmb.sy+dmb.ld.t && /bin/rm S+dmb.sy+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+po.c
$GCC $GCCOPTS -S S+dmb.sy+po.c && awk -f show.awk S+dmb.sy+po.s > S+dmb.sy+po.t && /bin/rm S+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+poal.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+poal.c
$GCC $GCCOPTS -S S+dmb.sy+poal.c && awk -f show.awk S+dmb.sy+poal.s > S+dmb.sy+poal.t && /bin/rm S+dmb.sy+poal.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+poap.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+poap.c
$GCC $GCCOPTS -S S+dmb.sy+poap.c && awk -f show.awk S+dmb.sy+poap.s > S+dmb.sy+poap.t && /bin/rm S+dmb.sy+poap.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+popl.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+popl.c
$GCC $GCCOPTS -S S+dmb.sy+popl.c && awk -f show.awk S+dmb.sy+popl.s > S+dmb.sy+popl.t && /bin/rm S+dmb.sy+popl.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sys.c
$GCC $GCCOPTS -S S+dmb.sys.c && awk -f show.awk S+dmb.sys.s > S+dmb.sys.t && /bin/rm S+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o S+po+addr.exe affinity.o outs.o utils.o litmus_rand.o S+po+addr.c
$GCC $GCCOPTS -S S+po+addr.c && awk -f show.awk S+po+addr.s > S+po+addr.t && /bin/rm S+po+addr.s
$GCC $GCCOPTS $LINKOPTS -o S+po+ctrl.exe affinity.o outs.o utils.o litmus_rand.o S+po+ctrl.c
$GCC $GCCOPTS -S S+po+ctrl.c && awk -f show.awk S+po+ctrl.s > S+po+ctrl.t && /bin/rm S+po+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o S+po+data.exe affinity.o outs.o utils.o litmus_rand.o S+po+data.c
$GCC $GCCOPTS -S S+po+data.c && awk -f show.awk S+po+data.s > S+po+data.t && /bin/rm S+po+data.s
$GCC $GCCOPTS $LINKOPTS -o S+po+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+po+dmb.ld.c
$GCC $GCCOPTS -S S+po+dmb.ld.c && awk -f show.awk S+po+dmb.ld.s > S+po+dmb.ld.t && /bin/rm S+po+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+po+dmb.sy.c
$GCC $GCCOPTS -S S+po+dmb.sy.c && awk -f show.awk S+po+dmb.sy.s > S+po+dmb.sy.t && /bin/rm S+po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+po+poal.exe affinity.o outs.o utils.o litmus_rand.o S+po+poal.c
$GCC $GCCOPTS -S S+po+poal.c && awk -f show.awk S+po+poal.s > S+po+poal.t && /bin/rm S+po+poal.s
$GCC $GCCOPTS $LINKOPTS -o S+po+poap.exe affinity.o outs.o utils.o litmus_rand.o S+po+poap.c
$GCC $GCCOPTS -S S+po+poap.c && awk -f show.awk S+po+poap.s > S+po+poap.t && /bin/rm S+po+poap.s
$GCC $GCCOPTS $LINKOPTS -o S+po+popl.exe affinity.o outs.o utils.o litmus_rand.o S+po+popl.c
$GCC $GCCOPTS -S S+po+popl.c && awk -f show.awk S+po+popl.s > S+po+popl.t && /bin/rm S+po+popl.s
$GCC $GCCOPTS $LINKOPTS -o S+popl+addr.exe affinity.o outs.o utils.o litmus_rand.o S+popl+addr.c
$GCC $GCCOPTS -S S+popl+addr.c && awk -f show.awk S+popl+addr.s > S+popl+addr.t && /bin/rm S+popl+addr.s
$GCC $GCCOPTS $LINKOPTS -o S+popl+ctrl.exe affinity.o outs.o utils.o litmus_rand.o S+popl+ctrl.c
$GCC $GCCOPTS -S S+popl+ctrl.c && awk -f show.awk S+popl+ctrl.s > S+popl+ctrl.t && /bin/rm S+popl+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o S+popl+data.exe affinity.o outs.o utils.o litmus_rand.o S+popl+data.c
$GCC $GCCOPTS -S S+popl+data.c && awk -f show.awk S+popl+data.s > S+popl+data.t && /bin/rm S+popl+data.s
$GCC $GCCOPTS $LINKOPTS -o S+popl+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o S+popl+dmb.ld.c
$GCC $GCCOPTS -S S+popl+dmb.ld.c && awk -f show.awk S+popl+dmb.ld.s > S+popl+dmb.ld.t && /bin/rm S+popl+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o S+popl+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+popl+dmb.sy.c
$GCC $GCCOPTS -S S+popl+dmb.sy.c && awk -f show.awk S+popl+dmb.sy.s > S+popl+dmb.sy.t && /bin/rm S+popl+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+popl+po.exe affinity.o outs.o utils.o litmus_rand.o S+popl+po.c
$GCC $GCCOPTS -S S+popl+po.c && awk -f show.awk S+popl+po.s > S+popl+po.t && /bin/rm S+popl+po.s
$GCC $GCCOPTS $LINKOPTS -o S+popl+poal.exe affinity.o outs.o utils.o litmus_rand.o S+popl+poal.c
$GCC $GCCOPTS -S S+popl+poal.c && awk -f show.awk S+popl+poal.s > S+popl+poal.t && /bin/rm S+popl+poal.s
$GCC $GCCOPTS $LINKOPTS -o S+popl+poap.exe affinity.o outs.o utils.o litmus_rand.o S+popl+poap.c
$GCC $GCCOPTS -S S+popl+poap.c && awk -f show.awk S+popl+poap.s > S+popl+poap.t && /bin/rm S+popl+poap.s
$GCC $GCCOPTS $LINKOPTS -o S+popls.exe affinity.o outs.o utils.o litmus_rand.o S+popls.c
$GCC $GCCOPTS -S S+popls.c && awk -f show.awk S+popls.s > S+popls.t && /bin/rm S+popls.s
$GCC $GCCOPTS $LINKOPTS -o S.exe affinity.o outs.o utils.o litmus_rand.o S.c
$GCC $GCCOPTS -S S.c && awk -f show.awk S.s > S.t && /bin/rm S.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.ld+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.ld+dmb.st.c
$GCC $GCCOPTS -S SB+dmb.ld+dmb.st.c && awk -f show.awk SB+dmb.ld+dmb.st.s > SB+dmb.ld+dmb.st.t && /bin/rm SB+dmb.ld+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S SB+dmb.ld+dmb.sy.c && awk -f show.awk SB+dmb.ld+dmb.sy.s > SB+dmb.ld+dmb.sy.t && /bin/rm SB+dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.ld+po.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.ld+po.c
$GCC $GCCOPTS -S SB+dmb.ld+po.c && awk -f show.awk SB+dmb.ld+po.s > SB+dmb.ld+po.t && /bin/rm SB+dmb.ld+po.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.ld+pola.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.ld+pola.c
$GCC $GCCOPTS -S SB+dmb.ld+pola.c && awk -f show.awk SB+dmb.ld+pola.s > SB+dmb.ld+pola.t && /bin/rm SB+dmb.ld+pola.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.ld+polp.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.ld+polp.c
$GCC $GCCOPTS -S SB+dmb.ld+polp.c && awk -f show.awk SB+dmb.ld+polp.s > SB+dmb.ld+polp.t && /bin/rm SB+dmb.ld+polp.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.ld+polq.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.ld+polq.c
$GCC $GCCOPTS -S SB+dmb.ld+polq.c && awk -f show.awk SB+dmb.ld+polq.s > SB+dmb.ld+polq.t && /bin/rm SB+dmb.ld+polq.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.ld+popa.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.ld+popa.c
$GCC $GCCOPTS -S SB+dmb.ld+popa.c && awk -f show.awk SB+dmb.ld+popa.s > SB+dmb.ld+popa.t && /bin/rm SB+dmb.ld+popa.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.lds.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.lds.c
$GCC $GCCOPTS -S SB+dmb.lds.c && awk -f show.awk SB+dmb.lds.s > SB+dmb.lds.t && /bin/rm SB+dmb.lds.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.st+dmb.sy.c
$GCC $GCCOPTS -S SB+dmb.st+dmb.sy.c && awk -f show.awk SB+dmb.st+dmb.sy.s > SB+dmb.st+dmb.sy.t && /bin/rm SB+dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.st+po.c
$GCC $GCCOPTS -S SB+dmb.st+po.c && awk -f show.awk SB+dmb.st+po.s > SB+dmb.st+po.t && /bin/rm SB+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.st+pola.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.st+pola.c
$GCC $GCCOPTS -S SB+dmb.st+pola.c && awk -f show.awk SB+dmb.st+pola.s > SB+dmb.st+pola.t && /bin/rm SB+dmb.st+pola.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.st+polp.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.st+polp.c
$GCC $GCCOPTS -S SB+dmb.st+polp.c && awk -f show.awk SB+dmb.st+polp.s > SB+dmb.st+polp.t && /bin/rm SB+dmb.st+polp.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.st+polq.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.st+polq.c
$GCC $GCCOPTS -S SB+dmb.st+polq.c && awk -f show.awk SB+dmb.st+polq.s > SB+dmb.st+polq.t && /bin/rm SB+dmb.st+polq.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.st+popa.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.st+popa.c
$GCC $GCCOPTS -S SB+dmb.st+popa.c && awk -f show.awk SB+dmb.st+popa.s > SB+dmb.st+popa.t && /bin/rm SB+dmb.st+popa.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sts.c
$GCC $GCCOPTS -S SB+dmb.sts.c && awk -f show.awk SB+dmb.sts.s > SB+dmb.sts.t && /bin/rm SB+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sy+po.c
$GCC $GCCOPTS -S SB+dmb.sy+po.c && awk -f show.awk SB+dmb.sy+po.s > SB+dmb.sy+po.t && /bin/rm SB+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sy+pola.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sy+pola.c
$GCC $GCCOPTS -S SB+dmb.sy+pola.c && awk -f show.awk SB+dmb.sy+pola.s > SB+dmb.sy+pola.t && /bin/rm SB+dmb.sy+pola.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sy+polp.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sy+polp.c
$GCC $GCCOPTS -S SB+dmb.sy+polp.c && awk -f show.awk SB+dmb.sy+polp.s > SB+dmb.sy+polp.t && /bin/rm SB+dmb.sy+polp.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sy+polq.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sy+polq.c
$GCC $GCCOPTS -S SB+dmb.sy+polq.c && awk -f show.awk SB+dmb.sy+polq.s > SB+dmb.sy+polq.t && /bin/rm SB+dmb.sy+polq.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sy+popa.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sy+popa.c
$GCC $GCCOPTS -S SB+dmb.sy+popa.c && awk -f show.awk SB+dmb.sy+popa.s > SB+dmb.sy+popa.t && /bin/rm SB+dmb.sy+popa.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sys.c
$GCC $GCCOPTS -S SB+dmb.sys.c && awk -f show.awk SB+dmb.sys.s > SB+dmb.sys.t && /bin/rm SB+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o SB+po+pola.exe affinity.o outs.o utils.o litmus_rand.o SB+po+pola.c
$GCC $GCCOPTS -S SB+po+pola.c && awk -f show.awk SB+po+pola.s > SB+po+pola.t && /bin/rm SB+po+pola.s
$GCC $GCCOPTS $LINKOPTS -o SB+po+polp.exe affinity.o outs.o utils.o litmus_rand.o SB+po+polp.c
$GCC $GCCOPTS -S SB+po+polp.c && awk -f show.awk SB+po+polp.s > SB+po+polp.t && /bin/rm SB+po+polp.s
$GCC $GCCOPTS $LINKOPTS -o SB+po+polq.exe affinity.o outs.o utils.o litmus_rand.o SB+po+polq.c
$GCC $GCCOPTS -S SB+po+polq.c && awk -f show.awk SB+po+polq.s > SB+po+polq.t && /bin/rm SB+po+polq.s
$GCC $GCCOPTS $LINKOPTS -o SB+po+popa.exe affinity.o outs.o utils.o litmus_rand.o SB+po+popa.c
$GCC $GCCOPTS -S SB+po+popa.c && awk -f show.awk SB+po+popa.s > SB+po+popa.t && /bin/rm SB+po+popa.s
$GCC $GCCOPTS $LINKOPTS -o SB+pola+polq.exe affinity.o outs.o utils.o litmus_rand.o SB+pola+polq.c
$GCC $GCCOPTS -S SB+pola+polq.c && awk -f show.awk SB+pola+polq.s > SB+pola+polq.t && /bin/rm SB+pola+polq.s
$GCC $GCCOPTS $LINKOPTS -o SB+polas.exe affinity.o outs.o utils.o litmus_rand.o SB+polas.c
$GCC $GCCOPTS -S SB+polas.c && awk -f show.awk SB+polas.s > SB+polas.t && /bin/rm SB+polas.s
$GCC $GCCOPTS $LINKOPTS -o SB+polp+pola.exe affinity.o outs.o utils.o litmus_rand.o SB+polp+pola.c
$GCC $GCCOPTS -S SB+polp+pola.c && awk -f show.awk SB+polp+pola.s > SB+polp+pola.t && /bin/rm SB+polp+pola.s
$GCC $GCCOPTS $LINKOPTS -o SB+polp+polq.exe affinity.o outs.o utils.o litmus_rand.o SB+polp+polq.c
$GCC $GCCOPTS -S SB+polp+polq.c && awk -f show.awk SB+polp+polq.s > SB+polp+polq.t && /bin/rm SB+polp+polq.s
$GCC $GCCOPTS $LINKOPTS -o SB+polps.exe affinity.o outs.o utils.o litmus_rand.o SB+polps.c
$GCC $GCCOPTS -S SB+polps.c && awk -f show.awk SB+polps.s > SB+polps.t && /bin/rm SB+polps.s
$GCC $GCCOPTS $LINKOPTS -o SB+polqs.exe affinity.o outs.o utils.o litmus_rand.o SB+polqs.c
$GCC $GCCOPTS -S SB+polqs.c && awk -f show.awk SB+polqs.s > SB+polqs.t && /bin/rm SB+polqs.s
$GCC $GCCOPTS $LINKOPTS -o SB+popa+pola.exe affinity.o outs.o utils.o litmus_rand.o SB+popa+pola.c
$GCC $GCCOPTS -S SB+popa+pola.c && awk -f show.awk SB+popa+pola.s > SB+popa+pola.t && /bin/rm SB+popa+pola.s
$GCC $GCCOPTS $LINKOPTS -o SB+popa+polp.exe affinity.o outs.o utils.o litmus_rand.o SB+popa+polp.c
$GCC $GCCOPTS -S SB+popa+polp.c && awk -f show.awk SB+popa+polp.s > SB+popa+polp.t && /bin/rm SB+popa+polp.s
$GCC $GCCOPTS $LINKOPTS -o SB+popa+polq.exe affinity.o outs.o utils.o litmus_rand.o SB+popa+polq.c
$GCC $GCCOPTS -S SB+popa+polq.c && awk -f show.awk SB+popa+polq.s > SB+popa+polq.t && /bin/rm SB+popa+polq.s
$GCC $GCCOPTS $LINKOPTS -o SB+popas.exe affinity.o outs.o utils.o litmus_rand.o SB+popas.c
$GCC $GCCOPTS -S SB+popas.c && awk -f show.awk SB+popas.s > SB+popas.t && /bin/rm SB+popas.s
$GCC $GCCOPTS $LINKOPTS -o SB+rfi+rfi-addr+rfi-po.exe affinity.o outs.o utils.o litmus_rand.o SB+rfi+rfi-addr+rfi-po.c
$GCC $GCCOPTS -S SB+rfi+rfi-addr+rfi-po.c && awk -f show.awk SB+rfi+rfi-addr+rfi-po.s > SB+rfi+rfi-addr+rfi-po.t && /bin/rm SB+rfi+rfi-addr+rfi-po.s
$GCC $GCCOPTS $LINKOPTS -o SB+rfi+rfi-addrs.exe affinity.o outs.o utils.o litmus_rand.o SB+rfi+rfi-addrs.c
$GCC $GCCOPTS -S SB+rfi+rfi-addrs.c && awk -f show.awk SB+rfi+rfi-addrs.s > SB+rfi+rfi-addrs.t && /bin/rm SB+rfi+rfi-addrs.s
$GCC $GCCOPTS $LINKOPTS -o SB+rfi+rfi-dmb.sy+rfi-addr.exe affinity.o outs.o utils.o litmus_rand.o SB+rfi+rfi-dmb.sy+rfi-addr.c
$GCC $GCCOPTS -S SB+rfi+rfi-dmb.sy+rfi-addr.c && awk -f show.awk SB+rfi+rfi-dmb.sy+rfi-addr.s > SB+rfi+rfi-dmb.sy+rfi-addr.t && /bin/rm SB+rfi+rfi-dmb.sy+rfi-addr.s
$GCC $GCCOPTS $LINKOPTS -o SB+rfi+rfi-dmb.sy+rfi-po.exe affinity.o outs.o utils.o litmus_rand.o SB+rfi+rfi-dmb.sy+rfi-po.c
$GCC $GCCOPTS -S SB+rfi+rfi-dmb.sy+rfi-po.c && awk -f show.awk SB+rfi+rfi-dmb.sy+rfi-po.s > SB+rfi+rfi-dmb.sy+rfi-po.t && /bin/rm SB+rfi+rfi-dmb.sy+rfi-po.s
$GCC $GCCOPTS $LINKOPTS -o SB+rfi+rfi-dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o SB+rfi+rfi-dmb.sys.c
$GCC $GCCOPTS -S SB+rfi+rfi-dmb.sys.c && awk -f show.awk SB+rfi+rfi-dmb.sys.s > SB+rfi+rfi-dmb.sys.t && /bin/rm SB+rfi+rfi-dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o SB+rfi+rfi-pos.exe affinity.o outs.o utils.o litmus_rand.o SB+rfi+rfi-pos.c
$GCC $GCCOPTS -S SB+rfi+rfi-pos.c && awk -f show.awk SB+rfi+rfi-pos.s > SB+rfi+rfi-pos.t && /bin/rm SB+rfi+rfi-pos.s
$GCC $GCCOPTS $LINKOPTS -o SB.exe affinity.o outs.o utils.o litmus_rand.o SB.c
$GCC $GCCOPTS -S SB.c && awk -f show.awk SB.s > SB.t && /bin/rm SB.s
$GCC $GCCOPTS $LINKOPTS -o WRC+addr+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+addr+dmb.sy.c
$GCC $GCCOPTS -S WRC+addr+dmb.sy.c && awk -f show.awk WRC+addr+dmb.sy.s > WRC+addr+dmb.sy.t && /bin/rm WRC+addr+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+addr+po.exe affinity.o outs.o utils.o litmus_rand.o WRC+addr+po.c
$GCC $GCCOPTS -S WRC+addr+po.c && awk -f show.awk WRC+addr+po.s > WRC+addr+po.t && /bin/rm WRC+addr+po.s
$GCC $GCCOPTS $LINKOPTS -o WRC+addr+poap.exe affinity.o outs.o utils.o litmus_rand.o WRC+addr+poap.c
$GCC $GCCOPTS -S WRC+addr+poap.c && awk -f show.awk WRC+addr+poap.s > WRC+addr+poap.t && /bin/rm WRC+addr+poap.s
$GCC $GCCOPTS $LINKOPTS -o WRC+addrs.exe affinity.o outs.o utils.o litmus_rand.o WRC+addrs.c
$GCC $GCCOPTS -S WRC+addrs.c && awk -f show.awk WRC+addrs.s > WRC+addrs.t && /bin/rm WRC+addrs.s
$GCC $GCCOPTS $LINKOPTS -o WRC+data+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+data+addr.c
$GCC $GCCOPTS -S WRC+data+addr.c && awk -f show.awk WRC+data+addr.s > WRC+data+addr.t && /bin/rm WRC+data+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+data+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+data+dmb.sy.c
$GCC $GCCOPTS -S WRC+data+dmb.sy.c && awk -f show.awk WRC+data+dmb.sy.s > WRC+data+dmb.sy.t && /bin/rm WRC+data+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+data+po.exe affinity.o outs.o utils.o litmus_rand.o WRC+data+po.c
$GCC $GCCOPTS -S WRC+data+po.c && awk -f show.awk WRC+data+po.s > WRC+data+po.t && /bin/rm WRC+data+po.s
$GCC $GCCOPTS $LINKOPTS -o WRC+data+poap.exe affinity.o outs.o utils.o litmus_rand.o WRC+data+poap.c
$GCC $GCCOPTS -S WRC+data+poap.c && awk -f show.awk WRC+data+poap.s > WRC+data+poap.t && /bin/rm WRC+data+poap.s
$GCC $GCCOPTS $LINKOPTS -o WRC+dmb.sy+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+dmb.sy+addr.c
$GCC $GCCOPTS -S WRC+dmb.sy+addr.c && awk -f show.awk WRC+dmb.sy+addr.s > WRC+dmb.sy+addr.t && /bin/rm WRC+dmb.sy+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o WRC+dmb.sy+po.c
$GCC $GCCOPTS -S WRC+dmb.sy+po.c && awk -f show.awk WRC+dmb.sy+po.s > WRC+dmb.sy+po.t && /bin/rm WRC+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o WRC+dmb.sy+poap.exe affinity.o outs.o utils.o litmus_rand.o WRC+dmb.sy+poap.c
$GCC $GCCOPTS -S WRC+dmb.sy+poap.c && awk -f show.awk WRC+dmb.sy+poap.s > WRC+dmb.sy+poap.t && /bin/rm WRC+dmb.sy+poap.s
$GCC $GCCOPTS $LINKOPTS -o WRC+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o WRC+dmb.sys.c
$GCC $GCCOPTS -S WRC+dmb.sys.c && awk -f show.awk WRC+dmb.sys.s > WRC+dmb.sys.t && /bin/rm WRC+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o WRC+po+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+po+addr.c
$GCC $GCCOPTS -S WRC+po+addr.c && awk -f show.awk WRC+po+addr.s > WRC+po+addr.t && /bin/rm WRC+po+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+po+dmb.sy.c
$GCC $GCCOPTS -S WRC+po+dmb.sy.c && awk -f show.awk WRC+po+dmb.sy.s > WRC+po+dmb.sy.t && /bin/rm WRC+po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+po+poap.exe affinity.o outs.o utils.o litmus_rand.o WRC+po+poap.c
$GCC $GCCOPTS -S WRC+po+poap.c && awk -f show.awk WRC+po+poap.s > WRC+po+poap.t && /bin/rm WRC+po+poap.s
$GCC $GCCOPTS $LINKOPTS -o WRC+poap+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+poap+addr.c
$GCC $GCCOPTS -S WRC+poap+addr.c && awk -f show.awk WRC+poap+addr.s > WRC+poap+addr.t && /bin/rm WRC+poap+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+poap+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WRC+poap+dmb.sy.c
$GCC $GCCOPTS -S WRC+poap+dmb.sy.c && awk -f show.awk WRC+poap+dmb.sy.s > WRC+poap+dmb.sy.t && /bin/rm WRC+poap+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WRC+poap+po.exe affinity.o outs.o utils.o litmus_rand.o WRC+poap+po.c
$GCC $GCCOPTS -S WRC+poap+po.c && awk -f show.awk WRC+poap+po.s > WRC+poap+po.t && /bin/rm WRC+poap+po.s
$GCC $GCCOPTS $LINKOPTS -o WRC+poaps.exe affinity.o outs.o utils.o litmus_rand.o WRC+poaps.c
$GCC $GCCOPTS -S WRC+poaps.c && awk -f show.awk WRC+poaps.s > WRC+poaps.t && /bin/rm WRC+poaps.s
$GCC $GCCOPTS $LINKOPTS -o WRC.exe affinity.o outs.o utils.o litmus_rand.o WRC.c
$GCC $GCCOPTS -S WRC.c && awk -f show.awk WRC.s > WRC.t && /bin/rm WRC.s
$GCC $GCCOPTS $LINKOPTS -o WWC+data+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WWC+data+dmb.sy.c
$GCC $GCCOPTS -S WWC+data+dmb.sy.c && awk -f show.awk WWC+data+dmb.sy.s > WWC+data+dmb.sy.t && /bin/rm WWC+data+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WWC+data+po.exe affinity.o outs.o utils.o litmus_rand.o WWC+data+po.c
$GCC $GCCOPTS -S WWC+data+po.c && awk -f show.awk WWC+data+po.s > WWC+data+po.t && /bin/rm WWC+data+po.s
$GCC $GCCOPTS $LINKOPTS -o WWC+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o WWC+dmb.sy+po.c
$GCC $GCCOPTS -S WWC+dmb.sy+po.c && awk -f show.awk WWC+dmb.sy+po.s > WWC+dmb.sy+po.t && /bin/rm WWC+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o WWC+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o WWC+dmb.sys.c
$GCC $GCCOPTS -S WWC+dmb.sys.c && awk -f show.awk WWC+dmb.sys.s > WWC+dmb.sys.t && /bin/rm WWC+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o WWC+po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o WWC+po+dmb.sy.c
$GCC $GCCOPTS -S WWC+po+dmb.sy.c && awk -f show.awk WWC+po+dmb.sy.s > WWC+po+dmb.sy.t && /bin/rm WWC+po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o WWC.exe affinity.o outs.o utils.o litmus_rand.o WWC.c
$GCC $GCCOPTS -S WWC.c && awk -f show.awk WWC.s > WWC.t && /bin/rm WWC.s
