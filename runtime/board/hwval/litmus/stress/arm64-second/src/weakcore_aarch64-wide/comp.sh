#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o GOneCaspSingle.exe affinity.o outs.o utils.o litmus_rand.o GOneCaspSingle.c
$GCC $GCCOPTS -S GOneCaspSingle.c && awk -f show.awk GOneCaspSingle.s > GOneCaspSingle.t && /bin/rm GOneCaspSingle.s
$GCC $GCCOPTS $LINKOPTS -o LBdmbldstp.exe affinity.o outs.o utils.o litmus_rand.o LBdmbldstp.c
$GCC $GCCOPTS -S LBdmbldstp.c && awk -f show.awk LBdmbldstp.s > LBdmbldstp.t && /bin/rm LBdmbldstp.s
$GCC $GCCOPTS $LINKOPTS -o LBdmbldstpone.exe affinity.o outs.o utils.o litmus_rand.o LBdmbldstpone.c
$GCC $GCCOPTS -S LBdmbldstpone.c && awk -f show.awk LBdmbldstpone.s > LBdmbldstpone.t && /bin/rm LBdmbldstpone.s
$GCC $GCCOPTS $LINKOPTS -o LBdmbldstpstr.exe affinity.o outs.o utils.o litmus_rand.o LBdmbldstpstr.c
$GCC $GCCOPTS -S LBdmbldstpstr.c && awk -f show.awk LBdmbldstpstr.s > LBdmbldstpstr.t && /bin/rm LBdmbldstpstr.s
$GCC $GCCOPTS $LINKOPTS -o LBldpstp.exe affinity.o outs.o utils.o litmus_rand.o LBldpstp.c
$GCC $GCCOPTS -S LBldpstp.c && awk -f show.awk LBldpstp.s > LBldpstp.t && /bin/rm LBldpstp.s
$GCC $GCCOPTS $LINKOPTS -o LBldrstp.exe affinity.o outs.o utils.o litmus_rand.o LBldrstp.c
$GCC $GCCOPTS -S LBldrstp.c && awk -f show.awk LBldrstp.s > LBldrstp.t && /bin/rm LBldrstp.s
$GCC $GCCOPTS $LINKOPTS -o LBldrstpstr.exe affinity.o outs.o utils.o litmus_rand.o LBldrstpstr.c
$GCC $GCCOPTS -S LBldrstpstr.c && awk -f show.awk LBldrstpstr.s > LBldrstpstr.t && /bin/rm LBldrstpstr.s
$GCC $GCCOPTS $LINKOPTS -o MPcaspdmbldstp.exe affinity.o outs.o utils.o litmus_rand.o MPcaspdmbldstp.c
$GCC $GCCOPTS -S MPcaspdmbldstp.c && awk -f show.awk MPcaspdmbldstp.s > MPcaspdmbldstp.t && /bin/rm MPcaspdmbldstp.s
$GCC $GCCOPTS $LINKOPTS -o MPstrdmbldstp.exe affinity.o outs.o utils.o litmus_rand.o MPstrdmbldstp.c
$GCC $GCCOPTS -S MPstrdmbldstp.c && awk -f show.awk MPstrdmbldstp.s > MPstrdmbldstp.t && /bin/rm MPstrdmbldstp.s
$GCC $GCCOPTS $LINKOPTS -o MPstrdmbldstr.exe affinity.o outs.o utils.o litmus_rand.o MPstrdmbldstr.c
$GCC $GCCOPTS -S MPstrdmbldstr.c && awk -f show.awk MPstrdmbldstr.s > MPstrdmbldstr.t && /bin/rm MPstrdmbldstr.s
$GCC $GCCOPTS $LINKOPTS -o MPstrisbstr.exe affinity.o outs.o utils.o litmus_rand.o MPstrisbstr.c
$GCC $GCCOPTS -S MPstrisbstr.c && awk -f show.awk MPstrisbstr.s > MPstrisbstr.t && /bin/rm MPstrisbstr.s
$GCC $GCCOPTS $LINKOPTS -o MPstrstp.exe affinity.o outs.o utils.o litmus_rand.o MPstrstp.c
$GCC $GCCOPTS -S MPstrstp.c && awk -f show.awk MPstrstp.s > MPstrstp.t && /bin/rm MPstrstp.s
$GCC $GCCOPTS $LINKOPTS -o MPswpdmbldstr.exe affinity.o outs.o utils.o litmus_rand.o MPswpdmbldstr.c
$GCC $GCCOPTS -S MPswpdmbldstr.c && awk -f show.awk MPswpdmbldstr.s > MPswpdmbldstr.t && /bin/rm MPswpdmbldstr.s
$GCC $GCCOPTS $LINKOPTS -o WideOrderedRead.exe affinity.o outs.o utils.o litmus_rand.o WideOrderedRead.c
$GCC $GCCOPTS -S WideOrderedRead.c && awk -f show.awk WideOrderedRead.s > WideOrderedRead.t && /bin/rm WideOrderedRead.s
$GCC $GCCOPTS $LINKOPTS -o WideOrderedReadSwapped.exe affinity.o outs.o utils.o litmus_rand.o WideOrderedReadSwapped.c
$GCC $GCCOPTS -S WideOrderedReadSwapped.c && awk -f show.awk WideOrderedReadSwapped.s > WideOrderedReadSwapped.t && /bin/rm WideOrderedReadSwapped.s
$GCC $GCCOPTS $LINKOPTS -o WidePairRead.exe affinity.o outs.o utils.o litmus_rand.o WidePairRead.c
$GCC $GCCOPTS -S WidePairRead.c && awk -f show.awk WidePairRead.s > WidePairRead.t && /bin/rm WidePairRead.s
$GCC $GCCOPTS $LINKOPTS -o WidePairReadSwapped.exe affinity.o outs.o utils.o litmus_rand.o WidePairReadSwapped.c
$GCC $GCCOPTS -S WidePairReadSwapped.c && awk -f show.awk WidePairReadSwapped.s > WidePairReadSwapped.t && /bin/rm WidePairReadSwapped.s
$GCC $GCCOPTS $LINKOPTS -o WidePlainPairRead.exe affinity.o outs.o utils.o litmus_rand.o WidePlainPairRead.c
$GCC $GCCOPTS -S WidePlainPairRead.c && awk -f show.awk WidePlainPairRead.s > WidePlainPairRead.t && /bin/rm WidePlainPairRead.s
$GCC $GCCOPTS $LINKOPTS -o WideStoreSolo.exe affinity.o outs.o utils.o litmus_rand.o WideStoreSolo.c
$GCC $GCCOPTS -S WideStoreSolo.c && awk -f show.awk WideStoreSolo.s > WideStoreSolo.t && /bin/rm WideStoreSolo.s
