#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -fomit-frame-pointer -O2 -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o 2+2W+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+mfence+po.c
$GCC $GCCOPTS -S 2+2W+mfence+po.c && awk -f show.awk 2+2W+mfence+po.s > 2+2W+mfence+po.t && /bin/rm 2+2W+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+mfences.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+mfences.c
$GCC $GCCOPTS -S 2+2W+mfences.c && awk -f show.awk 2+2W+mfences.s > 2+2W+mfences.t && /bin/rm 2+2W+mfences.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W.exe affinity.o outs.o utils.o litmus_rand.o 2+2W.c
$GCC $GCCOPTS -S 2+2W.c && awk -f show.awk 2+2W.s > 2+2W.t && /bin/rm 2+2W.s
$GCC $GCCOPTS $LINKOPTS -o CoRR+mfences.exe affinity.o outs.o utils.o litmus_rand.o CoRR+mfences.c
$GCC $GCCOPTS -S CoRR+mfences.c && awk -f show.awk CoRR+mfences.s > CoRR+mfences.t && /bin/rm CoRR+mfences.s
$GCC $GCCOPTS $LINKOPTS -o CoRR.exe affinity.o outs.o utils.o litmus_rand.o CoRR.c
$GCC $GCCOPTS -S CoRR.c && awk -f show.awk CoRR.s > CoRR.t && /bin/rm CoRR.s
$GCC $GCCOPTS $LINKOPTS -o CoRW1+mfences.exe affinity.o outs.o utils.o litmus_rand.o CoRW1+mfences.c
$GCC $GCCOPTS -S CoRW1+mfences.c && awk -f show.awk CoRW1+mfences.s > CoRW1+mfences.t && /bin/rm CoRW1+mfences.s
$GCC $GCCOPTS $LINKOPTS -o CoRW1.exe affinity.o outs.o utils.o litmus_rand.o CoRW1.c
$GCC $GCCOPTS -S CoRW1.c && awk -f show.awk CoRW1.s > CoRW1.t && /bin/rm CoRW1.s
$GCC $GCCOPTS $LINKOPTS -o CoRW2+mfences.exe affinity.o outs.o utils.o litmus_rand.o CoRW2+mfences.c
$GCC $GCCOPTS -S CoRW2+mfences.c && awk -f show.awk CoRW2+mfences.s > CoRW2+mfences.t && /bin/rm CoRW2+mfences.s
$GCC $GCCOPTS $LINKOPTS -o CoRW2.exe affinity.o outs.o utils.o litmus_rand.o CoRW2.c
$GCC $GCCOPTS -S CoRW2.c && awk -f show.awk CoRW2.s > CoRW2.t && /bin/rm CoRW2.s
$GCC $GCCOPTS $LINKOPTS -o CoWR+mfences.exe affinity.o outs.o utils.o litmus_rand.o CoWR+mfences.c
$GCC $GCCOPTS -S CoWR+mfences.c && awk -f show.awk CoWR+mfences.s > CoWR+mfences.t && /bin/rm CoWR+mfences.s
$GCC $GCCOPTS $LINKOPTS -o CoWR.exe affinity.o outs.o utils.o litmus_rand.o CoWR.c
$GCC $GCCOPTS -S CoWR.c && awk -f show.awk CoWR.s > CoWR.t && /bin/rm CoWR.s
$GCC $GCCOPTS $LINKOPTS -o CoWW+mfences.exe affinity.o outs.o utils.o litmus_rand.o CoWW+mfences.c
$GCC $GCCOPTS -S CoWW+mfences.c && awk -f show.awk CoWW+mfences.s > CoWW+mfences.t && /bin/rm CoWW+mfences.s
$GCC $GCCOPTS $LINKOPTS -o CoWW.exe affinity.o outs.o utils.o litmus_rand.o CoWW.c
$GCC $GCCOPTS -S CoWW.c && awk -f show.awk CoWW.s > CoWW.t && /bin/rm CoWW.s
$GCC $GCCOPTS $LINKOPTS -o Exch+rmw-mfence+rmw-po.exe affinity.o outs.o utils.o litmus_rand.o Exch+rmw-mfence+rmw-po.c
$GCC $GCCOPTS -S Exch+rmw-mfence+rmw-po.c && awk -f show.awk Exch+rmw-mfence+rmw-po.s > Exch+rmw-mfence+rmw-po.t && /bin/rm Exch+rmw-mfence+rmw-po.s
$GCC $GCCOPTS $LINKOPTS -o Exch+rmw-mfences.exe affinity.o outs.o utils.o litmus_rand.o Exch+rmw-mfences.c
$GCC $GCCOPTS -S Exch+rmw-mfences.c && awk -f show.awk Exch+rmw-mfences.s > Exch+rmw-mfences.t && /bin/rm Exch+rmw-mfences.s
$GCC $GCCOPTS $LINKOPTS -o Exch+rmw-pos.exe affinity.o outs.o utils.o litmus_rand.o Exch+rmw-pos.c
$GCC $GCCOPTS -S Exch+rmw-pos.c && awk -f show.awk Exch+rmw-pos.s > Exch+rmw-pos.t && /bin/rm Exch+rmw-pos.s
$GCC $GCCOPTS $LINKOPTS -o ExchMP+rmw-mfence+mfence.exe affinity.o outs.o utils.o litmus_rand.o ExchMP+rmw-mfence+mfence.c
$GCC $GCCOPTS -S ExchMP+rmw-mfence+mfence.c && awk -f show.awk ExchMP+rmw-mfence+mfence.s > ExchMP+rmw-mfence+mfence.t && /bin/rm ExchMP+rmw-mfence+mfence.s
$GCC $GCCOPTS $LINKOPTS -o ExchMP+rmw-mfence+po.exe affinity.o outs.o utils.o litmus_rand.o ExchMP+rmw-mfence+po.c
$GCC $GCCOPTS -S ExchMP+rmw-mfence+po.c && awk -f show.awk ExchMP+rmw-mfence+po.s > ExchMP+rmw-mfence+po.t && /bin/rm ExchMP+rmw-mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o ExchMP+rmw-po+mfence.exe affinity.o outs.o utils.o litmus_rand.o ExchMP+rmw-po+mfence.c
$GCC $GCCOPTS -S ExchMP+rmw-po+mfence.c && awk -f show.awk ExchMP+rmw-po+mfence.s > ExchMP+rmw-po+mfence.t && /bin/rm ExchMP+rmw-po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o ExchMP+rmw-po+po.exe affinity.o outs.o utils.o litmus_rand.o ExchMP+rmw-po+po.c
$GCC $GCCOPTS -S ExchMP+rmw-po+po.c && awk -f show.awk ExchMP+rmw-po+po.s > ExchMP+rmw-po+po.t && /bin/rm ExchMP+rmw-po+po.s
$GCC $GCCOPTS $LINKOPTS -o ExchS+mfence+rmw-mfence.exe affinity.o outs.o utils.o litmus_rand.o ExchS+mfence+rmw-mfence.c
$GCC $GCCOPTS -S ExchS+mfence+rmw-mfence.c && awk -f show.awk ExchS+mfence+rmw-mfence.s > ExchS+mfence+rmw-mfence.t && /bin/rm ExchS+mfence+rmw-mfence.s
$GCC $GCCOPTS $LINKOPTS -o ExchS+mfence+rmw-po.exe affinity.o outs.o utils.o litmus_rand.o ExchS+mfence+rmw-po.c
$GCC $GCCOPTS -S ExchS+mfence+rmw-po.c && awk -f show.awk ExchS+mfence+rmw-po.s > ExchS+mfence+rmw-po.t && /bin/rm ExchS+mfence+rmw-po.s
$GCC $GCCOPTS $LINKOPTS -o ExchS+po+rmw-mfence.exe affinity.o outs.o utils.o litmus_rand.o ExchS+po+rmw-mfence.c
$GCC $GCCOPTS -S ExchS+po+rmw-mfence.c && awk -f show.awk ExchS+po+rmw-mfence.s > ExchS+po+rmw-mfence.t && /bin/rm ExchS+po+rmw-mfence.s
$GCC $GCCOPTS $LINKOPTS -o ExchS+po+rmw-po.exe affinity.o outs.o utils.o litmus_rand.o ExchS+po+rmw-po.c
$GCC $GCCOPTS -S ExchS+po+rmw-po.c && awk -f show.awk ExchS+po+rmw-po.s > ExchS+po+rmw-po.t && /bin/rm ExchS+po+rmw-po.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o IRIW+mfence+po.c
$GCC $GCCOPTS -S IRIW+mfence+po.c && awk -f show.awk IRIW+mfence+po.s > IRIW+mfence+po.t && /bin/rm IRIW+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o IRIW+mfences.exe affinity.o outs.o utils.o litmus_rand.o IRIW+mfences.c
$GCC $GCCOPTS -S IRIW+mfences.c && awk -f show.awk IRIW+mfences.s > IRIW+mfences.t && /bin/rm IRIW+mfences.s
$GCC $GCCOPTS $LINKOPTS -o IRIW.exe affinity.o outs.o utils.o litmus_rand.o IRIW.c
$GCC $GCCOPTS -S IRIW.c && awk -f show.awk IRIW.s > IRIW.t && /bin/rm IRIW.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+mfence+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o ISA2+mfence+mfence+po.c
$GCC $GCCOPTS -S ISA2+mfence+mfence+po.c && awk -f show.awk ISA2+mfence+mfence+po.s > ISA2+mfence+mfence+po.t && /bin/rm ISA2+mfence+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+mfence+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o ISA2+mfence+po+mfence.c
$GCC $GCCOPTS -S ISA2+mfence+po+mfence.c && awk -f show.awk ISA2+mfence+po+mfence.s > ISA2+mfence+po+mfence.t && /bin/rm ISA2+mfence+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+mfence+po+po.exe affinity.o outs.o utils.o litmus_rand.o ISA2+mfence+po+po.c
$GCC $GCCOPTS -S ISA2+mfence+po+po.c && awk -f show.awk ISA2+mfence+po+po.s > ISA2+mfence+po+po.t && /bin/rm ISA2+mfence+po+po.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+mfences.exe affinity.o outs.o utils.o litmus_rand.o ISA2+mfences.c
$GCC $GCCOPTS -S ISA2+mfences.c && awk -f show.awk ISA2+mfences.s > ISA2+mfences.t && /bin/rm ISA2+mfences.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+mfence+mfence.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+mfence+mfence.c
$GCC $GCCOPTS -S ISA2+po+mfence+mfence.c && awk -f show.awk ISA2+po+mfence+mfence.s > ISA2+po+mfence+mfence.t && /bin/rm ISA2+po+mfence+mfence.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+mfence+po.c
$GCC $GCCOPTS -S ISA2+po+mfence+po.c && awk -f show.awk ISA2+po+mfence+po.s > ISA2+po+mfence+po.t && /bin/rm ISA2+po+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+po+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o ISA2+po+po+mfence.c
$GCC $GCCOPTS -S ISA2+po+po+mfence.c && awk -f show.awk ISA2+po+po+mfence.s > ISA2+po+po+mfence.t && /bin/rm ISA2+po+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o ISA2.exe affinity.o outs.o utils.o litmus_rand.o ISA2.c
$GCC $GCCOPTS -S ISA2.c && awk -f show.awk ISA2.s > ISA2.t && /bin/rm ISA2.s
$GCC $GCCOPTS $LINKOPTS -o LB+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o LB+mfence+po.c
$GCC $GCCOPTS -S LB+mfence+po.c && awk -f show.awk LB+mfence+po.s > LB+mfence+po.t && /bin/rm LB+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o LB+mfences.exe affinity.o outs.o utils.o litmus_rand.o LB+mfences.c
$GCC $GCCOPTS -S LB+mfences.c && awk -f show.awk LB+mfences.s > LB+mfences.t && /bin/rm LB+mfences.s
$GCC $GCCOPTS $LINKOPTS -o LB.exe affinity.o outs.o utils.o litmus_rand.o LB.c
$GCC $GCCOPTS -S LB.c && awk -f show.awk LB.s > LB.t && /bin/rm LB.s
$GCC $GCCOPTS $LINKOPTS -o MP+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o MP+mfence+po.c
$GCC $GCCOPTS -S MP+mfence+po.c && awk -f show.awk MP+mfence+po.s > MP+mfence+po.t && /bin/rm MP+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+mfences.exe affinity.o outs.o utils.o litmus_rand.o MP+mfences.c
$GCC $GCCOPTS -S MP+mfences.c && awk -f show.awk MP+mfences.s > MP+mfences.t && /bin/rm MP+mfences.s
$GCC $GCCOPTS $LINKOPTS -o MP+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o MP+po+mfence.c
$GCC $GCCOPTS -S MP+po+mfence.c && awk -f show.awk MP+po+mfence.s > MP+po+mfence.t && /bin/rm MP+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o MP.exe affinity.o outs.o utils.o litmus_rand.o MP.c
$GCC $GCCOPTS -S MP.c && awk -f show.awk MP.s > MP.t && /bin/rm MP.s
$GCC $GCCOPTS $LINKOPTS -o R+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o R+mfence+po.c
$GCC $GCCOPTS -S R+mfence+po.c && awk -f show.awk R+mfence+po.s > R+mfence+po.t && /bin/rm R+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o R+mfences.exe affinity.o outs.o utils.o litmus_rand.o R+mfences.c
$GCC $GCCOPTS -S R+mfences.c && awk -f show.awk R+mfences.s > R+mfences.t && /bin/rm R+mfences.s
$GCC $GCCOPTS $LINKOPTS -o R+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o R+po+mfence.c
$GCC $GCCOPTS -S R+po+mfence.c && awk -f show.awk R+po+mfence.s > R+po+mfence.t && /bin/rm R+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o R.exe affinity.o outs.o utils.o litmus_rand.o R.c
$GCC $GCCOPTS -S R.c && awk -f show.awk R.s > R.t && /bin/rm R.s
$GCC $GCCOPTS $LINKOPTS -o S+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o S+mfence+po.c
$GCC $GCCOPTS -S S+mfence+po.c && awk -f show.awk S+mfence+po.s > S+mfence+po.t && /bin/rm S+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o S+mfences.exe affinity.o outs.o utils.o litmus_rand.o S+mfences.c
$GCC $GCCOPTS -S S+mfences.c && awk -f show.awk S+mfences.s > S+mfences.t && /bin/rm S+mfences.s
$GCC $GCCOPTS $LINKOPTS -o S+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o S+po+mfence.c
$GCC $GCCOPTS -S S+po+mfence.c && awk -f show.awk S+po+mfence.s > S+po+mfence.t && /bin/rm S+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o S.exe affinity.o outs.o utils.o litmus_rand.o S.c
$GCC $GCCOPTS -S S.c && awk -f show.awk S.s > S.t && /bin/rm S.s
$GCC $GCCOPTS $LINKOPTS -o SB+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o SB+mfence+po.c
$GCC $GCCOPTS -S SB+mfence+po.c && awk -f show.awk SB+mfence+po.s > SB+mfence+po.t && /bin/rm SB+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o SB+mfences.exe affinity.o outs.o utils.o litmus_rand.o SB+mfences.c
$GCC $GCCOPTS -S SB+mfences.c && awk -f show.awk SB+mfences.s > SB+mfences.t && /bin/rm SB+mfences.s
$GCC $GCCOPTS $LINKOPTS -o SB.exe affinity.o outs.o utils.o litmus_rand.o SB.c
$GCC $GCCOPTS -S SB.c && awk -f show.awk SB.s > SB.t && /bin/rm SB.s
$GCC $GCCOPTS $LINKOPTS -o WRC+mfence+po.exe affinity.o outs.o utils.o litmus_rand.o WRC+mfence+po.c
$GCC $GCCOPTS -S WRC+mfence+po.c && awk -f show.awk WRC+mfence+po.s > WRC+mfence+po.t && /bin/rm WRC+mfence+po.s
$GCC $GCCOPTS $LINKOPTS -o WRC+mfences.exe affinity.o outs.o utils.o litmus_rand.o WRC+mfences.c
$GCC $GCCOPTS -S WRC+mfences.c && awk -f show.awk WRC+mfences.s > WRC+mfences.t && /bin/rm WRC+mfences.s
$GCC $GCCOPTS $LINKOPTS -o WRC+po+mfence.exe affinity.o outs.o utils.o litmus_rand.o WRC+po+mfence.c
$GCC $GCCOPTS -S WRC+po+mfence.c && awk -f show.awk WRC+po+mfence.s > WRC+po+mfence.t && /bin/rm WRC+po+mfence.s
$GCC $GCCOPTS $LINKOPTS -o WRC.exe affinity.o outs.o utils.o litmus_rand.o WRC.c
$GCC $GCCOPTS -S WRC.c && awk -f show.awk WRC.s > WRC.t && /bin/rm WRC.s
