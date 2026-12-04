#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o CASPAtomic.exe affinity.o outs.o utils.o litmus_rand.o CASPAtomic.c
$GCC $GCCOPTS -S CASPAtomic.c && awk -f show.awk CASPAtomic.s > CASPAtomic.t && /bin/rm CASPAtomic.s
$GCC $GCCOPTS $LINKOPTS -o CASPFulfilSingles.exe affinity.o outs.o utils.o litmus_rand.o CASPFulfilSingles.c
$GCC $GCCOPTS -S CASPFulfilSingles.c && awk -f show.awk CASPFulfilSingles.s > CASPFulfilSingles.t && /bin/rm CASPFulfilSingles.s
$GCC $GCCOPTS $LINKOPTS -o CASPOrderedRead.exe affinity.o outs.o utils.o litmus_rand.o CASPOrderedRead.c
$GCC $GCCOPTS -S CASPOrderedRead.c && awk -f show.awk CASPOrderedRead.s > CASPOrderedRead.t && /bin/rm CASPOrderedRead.s
$GCC $GCCOPTS $LINKOPTS -o CASPOrderedReadSwapped.exe affinity.o outs.o utils.o litmus_rand.o CASPOrderedReadSwapped.c
$GCC $GCCOPTS -S CASPOrderedReadSwapped.c && awk -f show.awk CASPOrderedReadSwapped.s > CASPOrderedReadSwapped.t && /bin/rm CASPOrderedReadSwapped.s
$GCC $GCCOPTS $LINKOPTS -o CASPReadTear.exe affinity.o outs.o utils.o litmus_rand.o CASPReadTear.c
$GCC $GCCOPTS -S CASPReadTear.c && awk -f show.awk CASPReadTear.s > CASPReadTear.t && /bin/rm CASPReadTear.s
$GCC $GCCOPTS $LINKOPTS -o CASPSolo.exe affinity.o outs.o utils.o litmus_rand.o CASPSolo.c
$GCC $GCCOPTS -S CASPSolo.c && awk -f show.awk CASPSolo.s > CASPSolo.t && /bin/rm CASPSolo.s
$GCC $GCCOPTS $LINKOPTS -o CASPWritePartial.exe affinity.o outs.o utils.o litmus_rand.o CASPWritePartial.c
$GCC $GCCOPTS -S CASPWritePartial.c && awk -f show.awk CASPWritePartial.s > CASPWritePartial.t && /bin/rm CASPWritePartial.s
$GCC $GCCOPTS $LINKOPTS -o CASPWriteSolo.exe affinity.o outs.o utils.o litmus_rand.o CASPWriteSolo.c
$GCC $GCCOPTS -S CASPWriteSolo.c && awk -f show.awk CASPWriteSolo.s > CASPWriteSolo.t && /bin/rm CASPWriteSolo.s
$GCC $GCCOPTS $LINKOPTS -o CASPWriteTear.exe affinity.o outs.o utils.o litmus_rand.o CASPWriteTear.c
$GCC $GCCOPTS -S CASPWriteTear.c && awk -f show.awk CASPWriteTear.s > CASPWriteTear.t && /bin/rm CASPWriteTear.s
$GCC $GCCOPTS $LINKOPTS -o LB+casp.exe affinity.o outs.o utils.o litmus_rand.o LB+casp.c
$GCC $GCCOPTS -S LB+casp.c && awk -f show.awk LB+casp.s > LB+casp.t && /bin/rm LB+casp.s
$GCC $GCCOPTS $LINKOPTS -o WRC+caspdata+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+caspdata+addr.c
$GCC $GCCOPTS -S WRC+caspdata+addr.c && awk -f show.awk WRC+caspdata+addr.s > WRC+caspdata+addr.t && /bin/rm WRC+caspdata+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+caspdata+po.exe affinity.o outs.o utils.o litmus_rand.o WRC+caspdata+po.c
$GCC $GCCOPTS -S WRC+caspdata+po.c && awk -f show.awk WRC+caspdata+po.s > WRC+caspdata+po.t && /bin/rm WRC+caspdata+po.s
