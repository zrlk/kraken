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
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.st+po.c
$GCC $GCCOPTS -S 2+2W+dmb.st+po.c && awk -f show.awk 2+2W+dmb.st+po.s > 2+2W+dmb.st+po.t && /bin/rm 2+2W+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sts.c
$GCC $GCCOPTS -S 2+2W+dmb.sts.c && awk -f show.awk 2+2W+dmb.sts.s > 2+2W+dmb.sts.t && /bin/rm 2+2W+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sy+po.c
$GCC $GCCOPTS -S 2+2W+dmb.sy+po.c && awk -f show.awk 2+2W+dmb.sy+po.s > 2+2W+dmb.sy+po.t && /bin/rm 2+2W+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sys.c
$GCC $GCCOPTS -S 2+2W+dmb.sys.c && awk -f show.awk 2+2W+dmb.sys.s > 2+2W+dmb.sys.t && /bin/rm 2+2W+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W.exe affinity.o outs.o utils.o litmus_rand.o 2+2W.c
$GCC $GCCOPTS -S 2+2W.c && awk -f show.awk 2+2W.s > 2+2W.t && /bin/rm 2+2W.s
$GCC $GCCOPTS $LINKOPTS -o Cas+amo.cas-dmb.sy+amo.cas-po.exe affinity.o outs.o utils.o litmus_rand.o Cas+amo.cas-dmb.sy+amo.cas-po.c
$GCC $GCCOPTS -S Cas+amo.cas-dmb.sy+amo.cas-po.c && awk -f show.awk Cas+amo.cas-dmb.sy+amo.cas-po.s > Cas+amo.cas-dmb.sy+amo.cas-po.t && /bin/rm Cas+amo.cas-dmb.sy+amo.cas-po.s
$GCC $GCCOPTS $LINKOPTS -o Cas+amo.cas-dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o Cas+amo.cas-dmb.sys.c
$GCC $GCCOPTS -S Cas+amo.cas-dmb.sys.c && awk -f show.awk Cas+amo.cas-dmb.sys.s > Cas+amo.cas-dmb.sys.t && /bin/rm Cas+amo.cas-dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o Cas+amo.cas-pos.exe affinity.o outs.o utils.o litmus_rand.o Cas+amo.cas-pos.c
$GCC $GCCOPTS -S Cas+amo.cas-pos.c && awk -f show.awk Cas+amo.cas-pos.s > Cas+amo.cas-pos.t && /bin/rm Cas+amo.cas-pos.s
$GCC $GCCOPTS $LINKOPTS -o CasMP+amo.cas-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o CasMP+amo.cas-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S CasMP+amo.cas-dmb.sy+dmb.sy.c && awk -f show.awk CasMP+amo.cas-dmb.sy+dmb.sy.s > CasMP+amo.cas-dmb.sy+dmb.sy.t && /bin/rm CasMP+amo.cas-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o CasMP+amo.cas-dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o CasMP+amo.cas-dmb.sy+po.c
$GCC $GCCOPTS -S CasMP+amo.cas-dmb.sy+po.c && awk -f show.awk CasMP+amo.cas-dmb.sy+po.s > CasMP+amo.cas-dmb.sy+po.t && /bin/rm CasMP+amo.cas-dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o CasMP+amo.cas-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o CasMP+amo.cas-po+dmb.sy.c
$GCC $GCCOPTS -S CasMP+amo.cas-po+dmb.sy.c && awk -f show.awk CasMP+amo.cas-po+dmb.sy.s > CasMP+amo.cas-po+dmb.sy.t && /bin/rm CasMP+amo.cas-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o CasMP+amo.cas-po+po.exe affinity.o outs.o utils.o litmus_rand.o CasMP+amo.cas-po+po.c
$GCC $GCCOPTS -S CasMP+amo.cas-po+po.c && awk -f show.awk CasMP+amo.cas-po+po.s > CasMP+amo.cas-po+po.t && /bin/rm CasMP+amo.cas-po+po.s
$GCC $GCCOPTS $LINKOPTS -o CoRR+addrs.exe affinity.o outs.o utils.o litmus_rand.o CoRR+addrs.c
$GCC $GCCOPTS -S CoRR+addrs.c && awk -f show.awk CoRR+addrs.s > CoRR+addrs.t && /bin/rm CoRR+addrs.s
$GCC $GCCOPTS $LINKOPTS -o CoRR+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o CoRR+dmb.sys.c
$GCC $GCCOPTS -S CoRR+dmb.sys.c && awk -f show.awk CoRR+dmb.sys.s > CoRR+dmb.sys.t && /bin/rm CoRR+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o CoRR.exe affinity.o outs.o utils.o litmus_rand.o CoRR.c
$GCC $GCCOPTS -S CoRR.c && awk -f show.awk CoRR.s > CoRR.t && /bin/rm CoRR.s
$GCC $GCCOPTS $LINKOPTS -o CoRW1+addrs.exe affinity.o outs.o utils.o litmus_rand.o CoRW1+addrs.c
$GCC $GCCOPTS -S CoRW1+addrs.c && awk -f show.awk CoRW1+addrs.s > CoRW1+addrs.t && /bin/rm CoRW1+addrs.s
$GCC $GCCOPTS $LINKOPTS -o CoRW1+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o CoRW1+dmb.sys.c
$GCC $GCCOPTS -S CoRW1+dmb.sys.c && awk -f show.awk CoRW1+dmb.sys.s > CoRW1+dmb.sys.t && /bin/rm CoRW1+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o CoRW1.exe affinity.o outs.o utils.o litmus_rand.o CoRW1.c
$GCC $GCCOPTS -S CoRW1.c && awk -f show.awk CoRW1.s > CoRW1.t && /bin/rm CoRW1.s
$GCC $GCCOPTS $LINKOPTS -o CoRW2+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o CoRW2+dmb.sys.c
$GCC $GCCOPTS -S CoRW2+dmb.sys.c && awk -f show.awk CoRW2+dmb.sys.s > CoRW2+dmb.sys.t && /bin/rm CoRW2+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o CoRW2.exe affinity.o outs.o utils.o litmus_rand.o CoRW2.c
$GCC $GCCOPTS -S CoRW2.c && awk -f show.awk CoRW2.s > CoRW2.t && /bin/rm CoRW2.s
$GCC $GCCOPTS $LINKOPTS -o CoWR+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o CoWR+dmb.sys.c
$GCC $GCCOPTS -S CoWR+dmb.sys.c && awk -f show.awk CoWR+dmb.sys.s > CoWR+dmb.sys.t && /bin/rm CoWR+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o CoWR.exe affinity.o outs.o utils.o litmus_rand.o CoWR.c
$GCC $GCCOPTS -S CoWR.c && awk -f show.awk CoWR.s > CoWR.t && /bin/rm CoWR.s
$GCC $GCCOPTS $LINKOPTS -o CoWW+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o CoWW+dmb.sys.c
$GCC $GCCOPTS -S CoWW+dmb.sys.c && awk -f show.awk CoWW+dmb.sys.s > CoWW+dmb.sys.t && /bin/rm CoWW+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o CoWW.exe affinity.o outs.o utils.o litmus_rand.o CoWW.c
$GCC $GCCOPTS -S CoWW.c && awk -f show.awk CoWW.s > CoWW.t && /bin/rm CoWW.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+addr+po.exe affinity.o outs.o utils.o litmus_rand.o IRIW+addr+po.c
$GCC $GCCOPTS -S IRIW+addr+po.c && awk -f show.awk IRIW+addr+po.s > IRIW+addr+po.t && /bin/rm IRIW+addr+po.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+addrs.exe affinity.o outs.o utils.o litmus_rand.o IRIW+addrs.c
$GCC $GCCOPTS -S IRIW+addrs.c && awk -f show.awk IRIW+addrs.s > IRIW+addrs.t && /bin/rm IRIW+addrs.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+dmb.sy+addr.exe affinity.o outs.o utils.o litmus_rand.o IRIW+dmb.sy+addr.c
$GCC $GCCOPTS -S IRIW+dmb.sy+addr.c && awk -f show.awk IRIW+dmb.sy+addr.s > IRIW+dmb.sy+addr.t && /bin/rm IRIW+dmb.sy+addr.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o IRIW+dmb.sy+po.c
$GCC $GCCOPTS -S IRIW+dmb.sy+po.c && awk -f show.awk IRIW+dmb.sy+po.s > IRIW+dmb.sy+po.t && /bin/rm IRIW+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o IRIW+dmb.sys.c
$GCC $GCCOPTS -S IRIW+dmb.sys.c && awk -f show.awk IRIW+dmb.sys.s > IRIW+dmb.sys.t && /bin/rm IRIW+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o IRIW.exe affinity.o outs.o utils.o litmus_rand.o IRIW.c
$GCC $GCCOPTS -S IRIW.c && awk -f show.awk IRIW.s > IRIW.t && /bin/rm IRIW.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+data+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+data+addr.c
$GCC $GCCOPTS -S ISA2+dmb.st+data+addr.c && awk -f show.awk ISA2+dmb.st+data+addr.s > ISA2+dmb.st+data+addr.t && /bin/rm ISA2+dmb.st+data+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+data+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+data+dmb.ld.c
$GCC $GCCOPTS -S ISA2+dmb.st+data+dmb.ld.c && awk -f show.awk ISA2+dmb.st+data+dmb.ld.s > ISA2+dmb.st+data+dmb.ld.t && /bin/rm ISA2+dmb.st+data+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+data+po.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+data+po.c
$GCC $GCCOPTS -S ISA2+dmb.st+data+po.c && awk -f show.awk ISA2+dmb.st+data+po.s > ISA2+dmb.st+data+po.t && /bin/rm ISA2+dmb.st+data+po.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+dmb.sy+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+dmb.sy+addr.c
$GCC $GCCOPTS -S ISA2+dmb.st+dmb.sy+addr.c && awk -f show.awk ISA2+dmb.st+dmb.sy+addr.s > ISA2+dmb.st+dmb.sy+addr.t && /bin/rm ISA2+dmb.st+dmb.sy+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+dmb.sy+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+dmb.sy+dmb.ld.c
$GCC $GCCOPTS -S ISA2+dmb.st+dmb.sy+dmb.ld.c && awk -f show.awk ISA2+dmb.st+dmb.sy+dmb.ld.s > ISA2+dmb.st+dmb.sy+dmb.ld.t && /bin/rm ISA2+dmb.st+dmb.sy+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+dmb.sy+po.c
$GCC $GCCOPTS -S ISA2+dmb.st+dmb.sy+po.c && awk -f show.awk ISA2+dmb.st+dmb.sy+po.s > ISA2+dmb.st+dmb.sy+po.t && /bin/rm ISA2+dmb.st+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+po+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+po+addr.c
$GCC $GCCOPTS -S ISA2+dmb.st+po+addr.c && awk -f show.awk ISA2+dmb.st+po+addr.s > ISA2+dmb.st+po+addr.t && /bin/rm ISA2+dmb.st+po+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+po+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+po+dmb.ld.c
$GCC $GCCOPTS -S ISA2+dmb.st+po+dmb.ld.c && awk -f show.awk ISA2+dmb.st+po+dmb.ld.s > ISA2+dmb.st+po+dmb.ld.t && /bin/rm ISA2+dmb.st+po+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+po+po.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+po+po.c
$GCC $GCCOPTS -S ISA2+dmb.st+po+po.c && awk -f show.awk ISA2+dmb.st+po+po.s > ISA2+dmb.st+po+po.t && /bin/rm ISA2+dmb.st+po+po.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+data+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+data+addr.c
$GCC $GCCOPTS -S ISA2+po+data+addr.c && awk -f show.awk ISA2+po+data+addr.s > ISA2+po+data+addr.t && /bin/rm ISA2+po+data+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+data+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+data+dmb.ld.c
$GCC $GCCOPTS -S ISA2+po+data+dmb.ld.c && awk -f show.awk ISA2+po+data+dmb.ld.s > ISA2+po+data+dmb.ld.t && /bin/rm ISA2+po+data+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+data+po.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+data+po.c
$GCC $GCCOPTS -S ISA2+po+data+po.c && awk -f show.awk ISA2+po+data+po.s > ISA2+po+data+po.t && /bin/rm ISA2+po+data+po.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+dmb.sy+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+dmb.sy+addr.c
$GCC $GCCOPTS -S ISA2+po+dmb.sy+addr.c && awk -f show.awk ISA2+po+dmb.sy+addr.s > ISA2+po+dmb.sy+addr.t && /bin/rm ISA2+po+dmb.sy+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+dmb.sy+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+dmb.sy+dmb.ld.c
$GCC $GCCOPTS -S ISA2+po+dmb.sy+dmb.ld.c && awk -f show.awk ISA2+po+dmb.sy+dmb.ld.s > ISA2+po+dmb.sy+dmb.ld.t && /bin/rm ISA2+po+dmb.sy+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+dmb.sy+po.c
$GCC $GCCOPTS -S ISA2+po+dmb.sy+po.c && awk -f show.awk ISA2+po+dmb.sy+po.s > ISA2+po+dmb.sy+po.t && /bin/rm ISA2+po+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+po+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+po+addr.c
$GCC $GCCOPTS -S ISA2+po+po+addr.c && awk -f show.awk ISA2+po+po+addr.s > ISA2+po+po+addr.t && /bin/rm ISA2+po+po+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+po+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+po+dmb.ld.c
$GCC $GCCOPTS -S ISA2+po+po+dmb.ld.c && awk -f show.awk ISA2+po+po+dmb.ld.s > ISA2+po+po+dmb.ld.t && /bin/rm ISA2+po+po+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o ISA2.exe affinity.o outs.o utils.o litmus_rand.o ISA2.c
$GCC $GCCOPTS -S ISA2.c && awk -f show.awk ISA2.s > ISA2.t && /bin/rm ISA2.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr+ctrl.exe affinity.o outs.o utils.o litmus_rand.o LB+addr+ctrl.c
$GCC $GCCOPTS -S LB+addr+ctrl.c && awk -f show.awk LB+addr+ctrl.s > LB+addr+ctrl.t && /bin/rm LB+addr+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr+data.exe affinity.o outs.o utils.o litmus_rand.o LB+addr+data.c
$GCC $GCCOPTS -S LB+addr+data.c && awk -f show.awk LB+addr+data.s > LB+addr+data.t && /bin/rm LB+addr+data.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr+po.exe affinity.o outs.o utils.o litmus_rand.o LB+addr+po.c
$GCC $GCCOPTS -S LB+addr+po.c && awk -f show.awk LB+addr+po.s > LB+addr+po.t && /bin/rm LB+addr+po.s
$GCC $GCCOPTS $LINKOPTS -o LB+addrs.exe affinity.o outs.o utils.o litmus_rand.o LB+addrs.c
$GCC $GCCOPTS -S LB+addrs.c && awk -f show.awk LB+addrs.s > LB+addrs.t && /bin/rm LB+addrs.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl+po.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl+po.c
$GCC $GCCOPTS -S LB+ctrl+po.c && awk -f show.awk LB+ctrl+po.s > LB+ctrl+po.t && /bin/rm LB+ctrl+po.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrls.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrls.c
$GCC $GCCOPTS -S LB+ctrls.c && awk -f show.awk LB+ctrls.s > LB+ctrls.t && /bin/rm LB+ctrls.s
$GCC $GCCOPTS $LINKOPTS -o LB+data+ctrl.exe affinity.o outs.o utils.o litmus_rand.o LB+data+ctrl.c
$GCC $GCCOPTS -S LB+data+ctrl.c && awk -f show.awk LB+data+ctrl.s > LB+data+ctrl.t && /bin/rm LB+data+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o LB+data+po.exe affinity.o outs.o utils.o litmus_rand.o LB+data+po.c
$GCC $GCCOPTS -S LB+data+po.c && awk -f show.awk LB+data+po.s > LB+data+po.t && /bin/rm LB+data+po.s
$GCC $GCCOPTS $LINKOPTS -o LB+datas.exe affinity.o outs.o utils.o litmus_rand.o LB+datas.c
$GCC $GCCOPTS -S LB+datas.c && awk -f show.awk LB+datas.s > LB+datas.t && /bin/rm LB+datas.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+addr.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+addr.c
$GCC $GCCOPTS -S LB+dmb.sy+addr.c && awk -f show.awk LB+dmb.sy+addr.s > LB+dmb.sy+addr.t && /bin/rm LB+dmb.sy+addr.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+ctrl.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+ctrl.c
$GCC $GCCOPTS -S LB+dmb.sy+ctrl.c && awk -f show.awk LB+dmb.sy+ctrl.s > LB+dmb.sy+ctrl.t && /bin/rm LB+dmb.sy+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+data.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+data.c
$GCC $GCCOPTS -S LB+dmb.sy+data.c && awk -f show.awk LB+dmb.sy+data.s > LB+dmb.sy+data.t && /bin/rm LB+dmb.sy+data.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sy+po.c
$GCC $GCCOPTS -S LB+dmb.sy+po.c && awk -f show.awk LB+dmb.sy+po.s > LB+dmb.sy+po.t && /bin/rm LB+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sys.c
$GCC $GCCOPTS -S LB+dmb.sys.c && awk -f show.awk LB+dmb.sys.s > LB+dmb.sys.t && /bin/rm LB+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o LB.exe affinity.o outs.o utils.o litmus_rand.o LB.c
$GCC $GCCOPTS -S LB.c && awk -f show.awk LB.s > LB.t && /bin/rm LB.s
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
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+addr.c
$GCC $GCCOPTS -S MP+dmb.sy+addr.c && awk -f show.awk MP+dmb.sy+addr.s > MP+dmb.sy+addr.t && /bin/rm MP+dmb.sy+addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ctrl.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ctrl.c
$GCC $GCCOPTS -S MP+dmb.sy+ctrl.c && awk -f show.awk MP+dmb.sy+ctrl.s > MP+dmb.sy+ctrl.t && /bin/rm MP+dmb.sy+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+ctrlisb.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+ctrlisb.c
$GCC $GCCOPTS -S MP+dmb.sy+ctrlisb.c && awk -f show.awk MP+dmb.sy+ctrlisb.s > MP+dmb.sy+ctrlisb.t && /bin/rm MP+dmb.sy+ctrlisb.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.sy+dmb.ld.c && awk -f show.awk MP+dmb.sy+dmb.ld.s > MP+dmb.sy+dmb.ld.t && /bin/rm MP+dmb.sy+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sy+po.c
$GCC $GCCOPTS -S MP+dmb.sy+po.c && awk -f show.awk MP+dmb.sy+po.s > MP+dmb.sy+po.t && /bin/rm MP+dmb.sy+po.s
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
$GCC $GCCOPTS $LINKOPTS -o MP+po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o MP+po+dmb.sy.c
$GCC $GCCOPTS -S MP+po+dmb.sy.c && awk -f show.awk MP+po+dmb.sy.s > MP+po+dmb.sy.t && /bin/rm MP+po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP.exe affinity.o outs.o utils.o litmus_rand.o MP.c
$GCC $GCCOPTS -S MP.c && awk -f show.awk MP.s > MP.t && /bin/rm MP.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+dmb.sy.c
$GCC $GCCOPTS -S R+dmb.st+dmb.sy.c && awk -f show.awk R+dmb.st+dmb.sy.s > R+dmb.st+dmb.sy.t && /bin/rm R+dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+po.c
$GCC $GCCOPTS -S R+dmb.st+po.c && awk -f show.awk R+dmb.st+po.s > R+dmb.st+po.t && /bin/rm R+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sy+po.c
$GCC $GCCOPTS -S R+dmb.sy+po.c && awk -f show.awk R+dmb.sy+po.s > R+dmb.sy+po.t && /bin/rm R+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sys.c
$GCC $GCCOPTS -S R+dmb.sys.c && awk -f show.awk R+dmb.sys.s > R+dmb.sys.t && /bin/rm R+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o R+po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+po+dmb.sy.c
$GCC $GCCOPTS -S R+po+dmb.sy.c && awk -f show.awk R+po+dmb.sy.s > R+po+dmb.sy.t && /bin/rm R+po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R.exe affinity.o outs.o utils.o litmus_rand.o R.c
$GCC $GCCOPTS -S R.c && awk -f show.awk R.s > R.t && /bin/rm R.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+addr.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+addr.c
$GCC $GCCOPTS -S S+dmb.st+addr.c && awk -f show.awk S+dmb.st+addr.s > S+dmb.st+addr.t && /bin/rm S+dmb.st+addr.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+data.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+data.c
$GCC $GCCOPTS -S S+dmb.st+data.c && awk -f show.awk S+dmb.st+data.s > S+dmb.st+data.t && /bin/rm S+dmb.st+data.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+dmb.sy.c
$GCC $GCCOPTS -S S+dmb.st+dmb.sy.c && awk -f show.awk S+dmb.st+dmb.sy.s > S+dmb.st+dmb.sy.t && /bin/rm S+dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+po.c
$GCC $GCCOPTS -S S+dmb.st+po.c && awk -f show.awk S+dmb.st+po.s > S+dmb.st+po.t && /bin/rm S+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+addr.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+addr.c
$GCC $GCCOPTS -S S+dmb.sy+addr.c && awk -f show.awk S+dmb.sy+addr.s > S+dmb.sy+addr.t && /bin/rm S+dmb.sy+addr.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+data.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+data.c
$GCC $GCCOPTS -S S+dmb.sy+data.c && awk -f show.awk S+dmb.sy+data.s > S+dmb.sy+data.t && /bin/rm S+dmb.sy+data.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sy+po.c
$GCC $GCCOPTS -S S+dmb.sy+po.c && awk -f show.awk S+dmb.sy+po.s > S+dmb.sy+po.t && /bin/rm S+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sys.c
$GCC $GCCOPTS -S S+dmb.sys.c && awk -f show.awk S+dmb.sys.s > S+dmb.sys.t && /bin/rm S+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o S+po+addr.exe affinity.o outs.o utils.o litmus_rand.o S+po+addr.c
$GCC $GCCOPTS -S S+po+addr.c && awk -f show.awk S+po+addr.s > S+po+addr.t && /bin/rm S+po+addr.s
$GCC $GCCOPTS $LINKOPTS -o S+po+data.exe affinity.o outs.o utils.o litmus_rand.o S+po+data.c
$GCC $GCCOPTS -S S+po+data.c && awk -f show.awk S+po+data.s > S+po+data.t && /bin/rm S+po+data.s
$GCC $GCCOPTS $LINKOPTS -o S+po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o S+po+dmb.sy.c
$GCC $GCCOPTS -S S+po+dmb.sy.c && awk -f show.awk S+po+dmb.sy.s > S+po+dmb.sy.t && /bin/rm S+po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o S.exe affinity.o outs.o utils.o litmus_rand.o S.c
$GCC $GCCOPTS -S S.c && awk -f show.awk S.s > S.t && /bin/rm S.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sy+po.c
$GCC $GCCOPTS -S SB+dmb.sy+po.c && awk -f show.awk SB+dmb.sy+po.s > SB+dmb.sy+po.t && /bin/rm SB+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.sys.c
$GCC $GCCOPTS -S SB+dmb.sys.c && awk -f show.awk SB+dmb.sys.s > SB+dmb.sys.t && /bin/rm SB+dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o SB.exe affinity.o outs.o utils.o litmus_rand.o SB.c
$GCC $GCCOPTS -S SB.c && awk -f show.awk SB.s > SB.t && /bin/rm SB.s
$GCC $GCCOPTS $LINKOPTS -o Swp+amo.swp-dmb.sy+amo.swp-po.exe affinity.o outs.o utils.o litmus_rand.o Swp+amo.swp-dmb.sy+amo.swp-po.c
$GCC $GCCOPTS -S Swp+amo.swp-dmb.sy+amo.swp-po.c && awk -f show.awk Swp+amo.swp-dmb.sy+amo.swp-po.s > Swp+amo.swp-dmb.sy+amo.swp-po.t && /bin/rm Swp+amo.swp-dmb.sy+amo.swp-po.s
$GCC $GCCOPTS $LINKOPTS -o Swp+amo.swp-dmb.sys.exe affinity.o outs.o utils.o litmus_rand.o Swp+amo.swp-dmb.sys.c
$GCC $GCCOPTS -S Swp+amo.swp-dmb.sys.c && awk -f show.awk Swp+amo.swp-dmb.sys.s > Swp+amo.swp-dmb.sys.t && /bin/rm Swp+amo.swp-dmb.sys.s
$GCC $GCCOPTS $LINKOPTS -o Swp+amo.swp-pos.exe affinity.o outs.o utils.o litmus_rand.o Swp+amo.swp-pos.c
$GCC $GCCOPTS -S Swp+amo.swp-pos.c && awk -f show.awk Swp+amo.swp-pos.s > Swp+amo.swp-pos.t && /bin/rm Swp+amo.swp-pos.s
$GCC $GCCOPTS $LINKOPTS -o SwpMP+amo.swp-dmb.sy+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SwpMP+amo.swp-dmb.sy+dmb.sy.c
$GCC $GCCOPTS -S SwpMP+amo.swp-dmb.sy+dmb.sy.c && awk -f show.awk SwpMP+amo.swp-dmb.sy+dmb.sy.s > SwpMP+amo.swp-dmb.sy+dmb.sy.t && /bin/rm SwpMP+amo.swp-dmb.sy+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SwpMP+amo.swp-dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o SwpMP+amo.swp-dmb.sy+po.c
$GCC $GCCOPTS -S SwpMP+amo.swp-dmb.sy+po.c && awk -f show.awk SwpMP+amo.swp-dmb.sy+po.s > SwpMP+amo.swp-dmb.sy+po.t && /bin/rm SwpMP+amo.swp-dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o SwpMP+amo.swp-po+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o SwpMP+amo.swp-po+dmb.sy.c
$GCC $GCCOPTS -S SwpMP+amo.swp-po+dmb.sy.c && awk -f show.awk SwpMP+amo.swp-po+dmb.sy.s > SwpMP+amo.swp-po+dmb.sy.t && /bin/rm SwpMP+amo.swp-po+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SwpMP+amo.swp-po+po.exe affinity.o outs.o utils.o litmus_rand.o SwpMP+amo.swp-po+po.c
$GCC $GCCOPTS -S SwpMP+amo.swp-po+po.c && awk -f show.awk SwpMP+amo.swp-po+po.s > SwpMP+amo.swp-po+po.t && /bin/rm SwpMP+amo.swp-po+po.s
$GCC $GCCOPTS $LINKOPTS -o WRC+addr+ctrlisb.exe affinity.o outs.o utils.o litmus_rand.o WRC+addr+ctrlisb.c
$GCC $GCCOPTS -S WRC+addr+ctrlisb.c && awk -f show.awk WRC+addr+ctrlisb.s > WRC+addr+ctrlisb.t && /bin/rm WRC+addr+ctrlisb.s
$GCC $GCCOPTS $LINKOPTS -o WRC+addr+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o WRC+addr+dmb.ld.c
$GCC $GCCOPTS -S WRC+addr+dmb.ld.c && awk -f show.awk WRC+addr+dmb.ld.s > WRC+addr+dmb.ld.t && /bin/rm WRC+addr+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o WRC+addr+po.exe affinity.o outs.o utils.o litmus_rand.o WRC+addr+po.c
$GCC $GCCOPTS -S WRC+addr+po.c && awk -f show.awk WRC+addr+po.s > WRC+addr+po.t && /bin/rm WRC+addr+po.s
$GCC $GCCOPTS $LINKOPTS -o WRC+addrs.exe affinity.o outs.o utils.o litmus_rand.o WRC+addrs.c
$GCC $GCCOPTS -S WRC+addrs.c && awk -f show.awk WRC+addrs.s > WRC+addrs.t && /bin/rm WRC+addrs.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ctrl+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+ctrl+addr.c
$GCC $GCCOPTS -S WRC+ctrl+addr.c && awk -f show.awk WRC+ctrl+addr.s > WRC+ctrl+addr.t && /bin/rm WRC+ctrl+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ctrl+ctrlisb.exe affinity.o outs.o utils.o litmus_rand.o WRC+ctrl+ctrlisb.c
$GCC $GCCOPTS -S WRC+ctrl+ctrlisb.c && awk -f show.awk WRC+ctrl+ctrlisb.s > WRC+ctrl+ctrlisb.t && /bin/rm WRC+ctrl+ctrlisb.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ctrl+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o WRC+ctrl+dmb.ld.c
$GCC $GCCOPTS -S WRC+ctrl+dmb.ld.c && awk -f show.awk WRC+ctrl+dmb.ld.s > WRC+ctrl+dmb.ld.t && /bin/rm WRC+ctrl+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o WRC+ctrl+po.exe affinity.o outs.o utils.o litmus_rand.o WRC+ctrl+po.c
$GCC $GCCOPTS -S WRC+ctrl+po.c && awk -f show.awk WRC+ctrl+po.s > WRC+ctrl+po.t && /bin/rm WRC+ctrl+po.s
$GCC $GCCOPTS $LINKOPTS -o WRC+data+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+data+addr.c
$GCC $GCCOPTS -S WRC+data+addr.c && awk -f show.awk WRC+data+addr.s > WRC+data+addr.t && /bin/rm WRC+data+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+data+ctrlisb.exe affinity.o outs.o utils.o litmus_rand.o WRC+data+ctrlisb.c
$GCC $GCCOPTS -S WRC+data+ctrlisb.c && awk -f show.awk WRC+data+ctrlisb.s > WRC+data+ctrlisb.t && /bin/rm WRC+data+ctrlisb.s
$GCC $GCCOPTS $LINKOPTS -o WRC+data+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o WRC+data+dmb.ld.c
$GCC $GCCOPTS -S WRC+data+dmb.ld.c && awk -f show.awk WRC+data+dmb.ld.s > WRC+data+dmb.ld.t && /bin/rm WRC+data+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o WRC+data+po.exe affinity.o outs.o utils.o litmus_rand.o WRC+data+po.c
$GCC $GCCOPTS -S WRC+data+po.c && awk -f show.awk WRC+data+po.s > WRC+data+po.t && /bin/rm WRC+data+po.s
$GCC $GCCOPTS $LINKOPTS -o WRC+dmb.sy+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+dmb.sy+addr.c
$GCC $GCCOPTS -S WRC+dmb.sy+addr.c && awk -f show.awk WRC+dmb.sy+addr.s > WRC+dmb.sy+addr.t && /bin/rm WRC+dmb.sy+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+dmb.sy+ctrlisb.exe affinity.o outs.o utils.o litmus_rand.o WRC+dmb.sy+ctrlisb.c
$GCC $GCCOPTS -S WRC+dmb.sy+ctrlisb.c && awk -f show.awk WRC+dmb.sy+ctrlisb.s > WRC+dmb.sy+ctrlisb.t && /bin/rm WRC+dmb.sy+ctrlisb.s
$GCC $GCCOPTS $LINKOPTS -o WRC+dmb.sy+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o WRC+dmb.sy+dmb.ld.c
$GCC $GCCOPTS -S WRC+dmb.sy+dmb.ld.c && awk -f show.awk WRC+dmb.sy+dmb.ld.s > WRC+dmb.sy+dmb.ld.t && /bin/rm WRC+dmb.sy+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o WRC+dmb.sy+po.exe affinity.o outs.o utils.o litmus_rand.o WRC+dmb.sy+po.c
$GCC $GCCOPTS -S WRC+dmb.sy+po.c && awk -f show.awk WRC+dmb.sy+po.s > WRC+dmb.sy+po.t && /bin/rm WRC+dmb.sy+po.s
$GCC $GCCOPTS $LINKOPTS -o WRC+po+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+po+addr.c
$GCC $GCCOPTS -S WRC+po+addr.c && awk -f show.awk WRC+po+addr.s > WRC+po+addr.t && /bin/rm WRC+po+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+po+ctrlisb.exe affinity.o outs.o utils.o litmus_rand.o WRC+po+ctrlisb.c
$GCC $GCCOPTS -S WRC+po+ctrlisb.c && awk -f show.awk WRC+po+ctrlisb.s > WRC+po+ctrlisb.t && /bin/rm WRC+po+ctrlisb.s
$GCC $GCCOPTS $LINKOPTS -o WRC+po+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o WRC+po+dmb.ld.c
$GCC $GCCOPTS -S WRC+po+dmb.ld.c && awk -f show.awk WRC+po+dmb.ld.s > WRC+po+dmb.ld.t && /bin/rm WRC+po+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o WRC.exe affinity.o outs.o utils.o litmus_rand.o WRC.c
$GCC $GCCOPTS -S WRC.c && awk -f show.awk WRC.s > WRC.t && /bin/rm WRC.s
