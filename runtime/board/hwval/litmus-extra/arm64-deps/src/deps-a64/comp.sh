#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o LB+addr-CAS.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-CAS.c
$GCC $GCCOPTS -S LB+addr-CAS.c && awk -f show.awk LB+addr-CAS.s > LB+addr-CAS.t && /bin/rm LB+addr-CAS.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-CASP.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-CASP.c
$GCC $GCCOPTS -S LB+addr-CASP.c && awk -f show.awk LB+addr-CASP.s > LB+addr-CASP.t && /bin/rm LB+addr-CASP.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-LDADD.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-LDADD.c
$GCC $GCCOPTS -S LB+addr-LDADD.c && awk -f show.awk LB+addr-LDADD.s > LB+addr-LDADD.t && /bin/rm LB+addr-LDADD.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-LDSET.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-LDSET.c
$GCC $GCCOPTS -S LB+addr-LDSET.c && awk -f show.awk LB+addr-LDSET.s > LB+addr-LDSET.t && /bin/rm LB+addr-LDSET.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STPW-base.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STPW-base.c
$GCC $GCCOPTS -S LB+addr-STPW-base.c && awk -f show.awk LB+addr-STPW-base.s > LB+addr-STPW-base.t && /bin/rm LB+addr-STPW-base.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STPW-post.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STPW-post.c
$GCC $GCCOPTS -S LB+addr-STPW-post.c && awk -f show.awk LB+addr-STPW-post.s > LB+addr-STPW-post.t && /bin/rm LB+addr-STPW-post.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STPW-pre.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STPW-pre.c
$GCC $GCCOPTS -S LB+addr-STPW-pre.c && awk -f show.awk LB+addr-STPW-pre.s > LB+addr-STPW-pre.t && /bin/rm LB+addr-STPW-pre.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STPX-base.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STPX-base.c
$GCC $GCCOPTS -S LB+addr-STPX-base.c && awk -f show.awk LB+addr-STPX-base.s > LB+addr-STPX-base.t && /bin/rm LB+addr-STPX-base.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STPX-post.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STPX-post.c
$GCC $GCCOPTS -S LB+addr-STPX-post.c && awk -f show.awk LB+addr-STPX-post.s > LB+addr-STPX-post.t && /bin/rm LB+addr-STPX-post.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STPX-pre.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STPX-pre.c
$GCC $GCCOPTS -S LB+addr-STPX-pre.c && awk -f show.awk LB+addr-STPX-pre.s > LB+addr-STPX-pre.t && /bin/rm LB+addr-STPX-pre.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRBW-base.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRBW-base.c
$GCC $GCCOPTS -S LB+addr-STRBW-base.c && awk -f show.awk LB+addr-STRBW-base.s > LB+addr-STRBW-base.t && /bin/rm LB+addr-STRBW-base.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRBW-lsl.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRBW-lsl.c
$GCC $GCCOPTS -S LB+addr-STRBW-lsl.c && awk -f show.awk LB+addr-STRBW-lsl.s > LB+addr-STRBW-lsl.t && /bin/rm LB+addr-STRBW-lsl.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRBW-post.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRBW-post.c
$GCC $GCCOPTS -S LB+addr-STRBW-post.c && awk -f show.awk LB+addr-STRBW-post.s > LB+addr-STRBW-post.t && /bin/rm LB+addr-STRBW-post.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRBW-pre.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRBW-pre.c
$GCC $GCCOPTS -S LB+addr-STRBW-pre.c && awk -f show.awk LB+addr-STRBW-pre.s > LB+addr-STRBW-pre.t && /bin/rm LB+addr-STRBW-pre.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRBW-reg.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRBW-reg.c
$GCC $GCCOPTS -S LB+addr-STRBW-reg.c && awk -f show.awk LB+addr-STRBW-reg.s > LB+addr-STRBW-reg.t && /bin/rm LB+addr-STRBW-reg.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRBW-sxtw.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRBW-sxtw.c
$GCC $GCCOPTS -S LB+addr-STRBW-sxtw.c && awk -f show.awk LB+addr-STRBW-sxtw.s > LB+addr-STRBW-sxtw.t && /bin/rm LB+addr-STRBW-sxtw.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRBW-uxtw.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRBW-uxtw.c
$GCC $GCCOPTS -S LB+addr-STRBW-uxtw.c && awk -f show.awk LB+addr-STRBW-uxtw.s > LB+addr-STRBW-uxtw.t && /bin/rm LB+addr-STRBW-uxtw.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRHW-base.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRHW-base.c
$GCC $GCCOPTS -S LB+addr-STRHW-base.c && awk -f show.awk LB+addr-STRHW-base.s > LB+addr-STRHW-base.t && /bin/rm LB+addr-STRHW-base.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRHW-lsl.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRHW-lsl.c
$GCC $GCCOPTS -S LB+addr-STRHW-lsl.c && awk -f show.awk LB+addr-STRHW-lsl.s > LB+addr-STRHW-lsl.t && /bin/rm LB+addr-STRHW-lsl.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRHW-post.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRHW-post.c
$GCC $GCCOPTS -S LB+addr-STRHW-post.c && awk -f show.awk LB+addr-STRHW-post.s > LB+addr-STRHW-post.t && /bin/rm LB+addr-STRHW-post.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRHW-pre.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRHW-pre.c
$GCC $GCCOPTS -S LB+addr-STRHW-pre.c && awk -f show.awk LB+addr-STRHW-pre.s > LB+addr-STRHW-pre.t && /bin/rm LB+addr-STRHW-pre.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRHW-reg.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRHW-reg.c
$GCC $GCCOPTS -S LB+addr-STRHW-reg.c && awk -f show.awk LB+addr-STRHW-reg.s > LB+addr-STRHW-reg.t && /bin/rm LB+addr-STRHW-reg.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRHW-sxtw.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRHW-sxtw.c
$GCC $GCCOPTS -S LB+addr-STRHW-sxtw.c && awk -f show.awk LB+addr-STRHW-sxtw.s > LB+addr-STRHW-sxtw.t && /bin/rm LB+addr-STRHW-sxtw.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRHW-uxtw.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRHW-uxtw.c
$GCC $GCCOPTS -S LB+addr-STRHW-uxtw.c && awk -f show.awk LB+addr-STRHW-uxtw.s > LB+addr-STRHW-uxtw.t && /bin/rm LB+addr-STRHW-uxtw.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRW-base.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRW-base.c
$GCC $GCCOPTS -S LB+addr-STRW-base.c && awk -f show.awk LB+addr-STRW-base.s > LB+addr-STRW-base.t && /bin/rm LB+addr-STRW-base.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRW-lsl.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRW-lsl.c
$GCC $GCCOPTS -S LB+addr-STRW-lsl.c && awk -f show.awk LB+addr-STRW-lsl.s > LB+addr-STRW-lsl.t && /bin/rm LB+addr-STRW-lsl.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRW-post.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRW-post.c
$GCC $GCCOPTS -S LB+addr-STRW-post.c && awk -f show.awk LB+addr-STRW-post.s > LB+addr-STRW-post.t && /bin/rm LB+addr-STRW-post.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRW-pre.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRW-pre.c
$GCC $GCCOPTS -S LB+addr-STRW-pre.c && awk -f show.awk LB+addr-STRW-pre.s > LB+addr-STRW-pre.t && /bin/rm LB+addr-STRW-pre.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRW-reg.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRW-reg.c
$GCC $GCCOPTS -S LB+addr-STRW-reg.c && awk -f show.awk LB+addr-STRW-reg.s > LB+addr-STRW-reg.t && /bin/rm LB+addr-STRW-reg.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRW-sxtw.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRW-sxtw.c
$GCC $GCCOPTS -S LB+addr-STRW-sxtw.c && awk -f show.awk LB+addr-STRW-sxtw.s > LB+addr-STRW-sxtw.t && /bin/rm LB+addr-STRW-sxtw.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRW-uxtw.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRW-uxtw.c
$GCC $GCCOPTS -S LB+addr-STRW-uxtw.c && awk -f show.awk LB+addr-STRW-uxtw.s > LB+addr-STRW-uxtw.t && /bin/rm LB+addr-STRW-uxtw.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRX-base.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRX-base.c
$GCC $GCCOPTS -S LB+addr-STRX-base.c && awk -f show.awk LB+addr-STRX-base.s > LB+addr-STRX-base.t && /bin/rm LB+addr-STRX-base.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRX-lsl.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRX-lsl.c
$GCC $GCCOPTS -S LB+addr-STRX-lsl.c && awk -f show.awk LB+addr-STRX-lsl.s > LB+addr-STRX-lsl.t && /bin/rm LB+addr-STRX-lsl.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRX-post.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRX-post.c
$GCC $GCCOPTS -S LB+addr-STRX-post.c && awk -f show.awk LB+addr-STRX-post.s > LB+addr-STRX-post.t && /bin/rm LB+addr-STRX-post.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRX-pre.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRX-pre.c
$GCC $GCCOPTS -S LB+addr-STRX-pre.c && awk -f show.awk LB+addr-STRX-pre.s > LB+addr-STRX-pre.t && /bin/rm LB+addr-STRX-pre.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRX-reg.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRX-reg.c
$GCC $GCCOPTS -S LB+addr-STRX-reg.c && awk -f show.awk LB+addr-STRX-reg.s > LB+addr-STRX-reg.t && /bin/rm LB+addr-STRX-reg.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRX-sxtw.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRX-sxtw.c
$GCC $GCCOPTS -S LB+addr-STRX-sxtw.c && awk -f show.awk LB+addr-STRX-sxtw.s > LB+addr-STRX-sxtw.t && /bin/rm LB+addr-STRX-sxtw.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STRX-uxtw.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STRX-uxtw.c
$GCC $GCCOPTS -S LB+addr-STRX-uxtw.c && awk -f show.awk LB+addr-STRX-uxtw.s > LB+addr-STRX-uxtw.t && /bin/rm LB+addr-STRX-uxtw.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-STXR.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-STXR.c
$GCC $GCCOPTS -S LB+addr-STXR.c && awk -f show.awk LB+addr-STXR.s > LB+addr-STXR.t && /bin/rm LB+addr-STXR.s
$GCC $GCCOPTS $LINKOPTS -o LB+addr-SWP.exe affinity.o outs.o utils.o litmus_rand.o LB+addr-SWP.c
$GCC $GCCOPTS -S LB+addr-SWP.c && awk -f show.awk LB+addr-SWP.s > LB+addr-SWP.t && /bin/rm LB+addr-SWP.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas-cmp-CASAX.exe affinity.o outs.o utils.o litmus_rand.o LB+cas-cmp-CASAX.c
$GCC $GCCOPTS -S LB+cas-cmp-CASAX.c && awk -f show.awk LB+cas-cmp-CASAX.s > LB+cas-cmp-CASAX.t && /bin/rm LB+cas-cmp-CASAX.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas-cmp-CASBW.exe affinity.o outs.o utils.o litmus_rand.o LB+cas-cmp-CASBW.c
$GCC $GCCOPTS -S LB+cas-cmp-CASBW.c && awk -f show.awk LB+cas-cmp-CASBW.s > LB+cas-cmp-CASBW.t && /bin/rm LB+cas-cmp-CASBW.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas-cmp-CASHW.exe affinity.o outs.o utils.o litmus_rand.o LB+cas-cmp-CASHW.c
$GCC $GCCOPTS -S LB+cas-cmp-CASHW.c && awk -f show.awk LB+cas-cmp-CASHW.s > LB+cas-cmp-CASHW.t && /bin/rm LB+cas-cmp-CASHW.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas-cmp-CASP1.exe affinity.o outs.o utils.o litmus_rand.o LB+cas-cmp-CASP1.c
$GCC $GCCOPTS -S LB+cas-cmp-CASP1.c && awk -f show.awk LB+cas-cmp-CASP1.s > LB+cas-cmp-CASP1.t && /bin/rm LB+cas-cmp-CASP1.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas-cmp-CASP2.exe affinity.o outs.o utils.o litmus_rand.o LB+cas-cmp-CASP2.c
$GCC $GCCOPTS -S LB+cas-cmp-CASP2.c && awk -f show.awk LB+cas-cmp-CASP2.s > LB+cas-cmp-CASP2.t && /bin/rm LB+cas-cmp-CASP2.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas-cmp-CASW.exe affinity.o outs.o utils.o litmus_rand.o LB+cas-cmp-CASW.c
$GCC $GCCOPTS -S LB+cas-cmp-CASW.c && awk -f show.awk LB+cas-cmp-CASW.s > LB+cas-cmp-CASW.t && /bin/rm LB+cas-cmp-CASW.s
$GCC $GCCOPTS $LINKOPTS -o LB+cas-cmp-CASX.exe affinity.o outs.o utils.o litmus_rand.o LB+cas-cmp-CASX.c
$GCC $GCCOPTS -S LB+cas-cmp-CASX.c && awk -f show.awk LB+cas-cmp-CASX.s > LB+cas-cmp-CASX.t && /bin/rm LB+cas-cmp-CASX.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-ADDS-BEQ.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-ADDS-BEQ.c
$GCC $GCCOPTS -S LB+ctrl-ADDS-BEQ.c && awk -f show.awk LB+ctrl-ADDS-BEQ.s > LB+ctrl-ADDS-BEQ.t && /bin/rm LB+ctrl-ADDS-BEQ.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-ANDS-BEQ.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-ANDS-BEQ.c
$GCC $GCCOPTS -S LB+ctrl-ANDS-BEQ.c && awk -f show.awk LB+ctrl-ANDS-BEQ.s > LB+ctrl-ANDS-BEQ.t && /bin/rm LB+ctrl-ANDS-BEQ.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-CBNZ-W.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-CBNZ-W.c
$GCC $GCCOPTS -S LB+ctrl-CBNZ-W.c && awk -f show.awk LB+ctrl-CBNZ-W.s > LB+ctrl-CBNZ-W.t && /bin/rm LB+ctrl-CBNZ-W.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-CBNZ-X.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-CBNZ-X.c
$GCC $GCCOPTS -S LB+ctrl-CBNZ-X.c && awk -f show.awk LB+ctrl-CBNZ-X.s > LB+ctrl-CBNZ-X.t && /bin/rm LB+ctrl-CBNZ-X.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-CBZ-W.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-CBZ-W.c
$GCC $GCCOPTS -S LB+ctrl-CBZ-W.c && awk -f show.awk LB+ctrl-CBZ-W.s > LB+ctrl-CBZ-W.t && /bin/rm LB+ctrl-CBZ-W.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-CBZ-X.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-CBZ-X.c
$GCC $GCCOPTS -S LB+ctrl-CBZ-X.c && awk -f show.awk LB+ctrl-CBZ-X.s > LB+ctrl-CBZ-X.t && /bin/rm LB+ctrl-CBZ-X.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-CMP-BEQ.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-CMP-BEQ.c
$GCC $GCCOPTS -S LB+ctrl-CMP-BEQ.c && awk -f show.awk LB+ctrl-CMP-BEQ.s > LB+ctrl-CMP-BEQ.t && /bin/rm LB+ctrl-CMP-BEQ.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-CMP-BNE.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-CMP-BNE.c
$GCC $GCCOPTS -S LB+ctrl-CMP-BNE.c && awk -f show.awk LB+ctrl-CMP-BNE.s > LB+ctrl-CMP-BNE.t && /bin/rm LB+ctrl-CMP-BNE.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-CMPW-BGE.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-CMPW-BGE.c
$GCC $GCCOPTS -S LB+ctrl-CMPW-BGE.c && awk -f show.awk LB+ctrl-CMPW-BGE.s > LB+ctrl-CMPW-BGE.t && /bin/rm LB+ctrl-CMPW-BGE.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-CMPreg-BNE.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-CMPreg-BNE.c
$GCC $GCCOPTS -S LB+ctrl-CMPreg-BNE.c && awk -f show.awk LB+ctrl-CMPreg-BNE.s > LB+ctrl-CMPreg-BNE.t && /bin/rm LB+ctrl-CMPreg-BNE.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-EOR-CBNZ.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-EOR-CBNZ.c
$GCC $GCCOPTS -S LB+ctrl-EOR-CBNZ.c && awk -f show.awk LB+ctrl-EOR-CBNZ.s > LB+ctrl-EOR-CBNZ.t && /bin/rm LB+ctrl-EOR-CBNZ.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-SUBS-BEQ.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-SUBS-BEQ.c
$GCC $GCCOPTS -S LB+ctrl-SUBS-BEQ.c && awk -f show.awk LB+ctrl-SUBS-BEQ.s > LB+ctrl-SUBS-BEQ.t && /bin/rm LB+ctrl-SUBS-BEQ.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-TBNZ-X.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-TBNZ-X.c
$GCC $GCCOPTS -S LB+ctrl-TBNZ-X.c && awk -f show.awk LB+ctrl-TBNZ-X.s > LB+ctrl-TBNZ-X.t && /bin/rm LB+ctrl-TBNZ-X.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-TBZ-W.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-TBZ-W.c
$GCC $GCCOPTS -S LB+ctrl-TBZ-W.c && awk -f show.awk LB+ctrl-TBZ-W.s > LB+ctrl-TBZ-W.t && /bin/rm LB+ctrl-TBZ-W.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-TBZ-X.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-TBZ-X.c
$GCC $GCCOPTS -S LB+ctrl-TBZ-X.c && awk -f show.awk LB+ctrl-TBZ-X.s > LB+ctrl-TBZ-X.t && /bin/rm LB+ctrl-TBZ-X.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-TST-BNE.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-TST-BNE.c
$GCC $GCCOPTS -S LB+ctrl-TST-BNE.c && awk -f show.awk LB+ctrl-TST-BNE.s > LB+ctrl-TST-BNE.t && /bin/rm LB+ctrl-TST-BNE.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-none-B.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-none-B.c
$GCC $GCCOPTS -S LB+ctrl-none-B.c && awk -f show.awk LB+ctrl-none-B.s > LB+ctrl-none-B.t && /bin/rm LB+ctrl-none-B.s
$GCC $GCCOPTS $LINKOPTS -o LB+ctrl-none-flags-kill.exe affinity.o outs.o utils.o litmus_rand.o LB+ctrl-none-flags-kill.c
$GCC $GCCOPTS -S LB+ctrl-none-flags-kill.c && awk -f show.awk LB+ctrl-none-flags-kill.s > LB+ctrl-none-flags-kill.t && /bin/rm LB+ctrl-none-flags-kill.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-CASBW.exe affinity.o outs.o utils.o litmus_rand.o LB+data-CASBW.c
$GCC $GCCOPTS -S LB+data-CASBW.c && awk -f show.awk LB+data-CASBW.s > LB+data-CASBW.t && /bin/rm LB+data-CASBW.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-CASHW.exe affinity.o outs.o utils.o litmus_rand.o LB+data-CASHW.c
$GCC $GCCOPTS -S LB+data-CASHW.c && awk -f show.awk LB+data-CASHW.s > LB+data-CASHW.t && /bin/rm LB+data-CASHW.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-CASP-read1.exe affinity.o outs.o utils.o litmus_rand.o LB+data-CASP-read1.c
$GCC $GCCOPTS -S LB+data-CASP-read1.c && awk -f show.awk LB+data-CASP-read1.s > LB+data-CASP-read1.t && /bin/rm LB+data-CASP-read1.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-CASP-read2.exe affinity.o outs.o utils.o litmus_rand.o LB+data-CASP-read2.c
$GCC $GCCOPTS -S LB+data-CASP-read2.c && awk -f show.awk LB+data-CASP-read2.s > LB+data-CASP-read2.t && /bin/rm LB+data-CASP-read2.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-CASW.exe affinity.o outs.o utils.o litmus_rand.o LB+data-CASW.c
$GCC $GCCOPTS -S LB+data-CASW.c && awk -f show.awk LB+data-CASW.s > LB+data-CASW.t && /bin/rm LB+data-CASW.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-CASX.exe affinity.o outs.o utils.o litmus_rand.o LB+data-CASX.c
$GCC $GCCOPTS -S LB+data-CASX.c && awk -f show.awk LB+data-CASX.s > LB+data-CASX.t && /bin/rm LB+data-CASX.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-LDADDBW.exe affinity.o outs.o utils.o litmus_rand.o LB+data-LDADDBW.c
$GCC $GCCOPTS -S LB+data-LDADDBW.c && awk -f show.awk LB+data-LDADDBW.s > LB+data-LDADDBW.t && /bin/rm LB+data-LDADDBW.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-LDADDX.exe affinity.o outs.o utils.o litmus_rand.o LB+data-LDADDX.c
$GCC $GCCOPTS -S LB+data-LDADDX.c && awk -f show.awk LB+data-LDADDX.s > LB+data-LDADDX.t && /bin/rm LB+data-LDADDX.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-LDEORX.exe affinity.o outs.o utils.o litmus_rand.o LB+data-LDEORX.c
$GCC $GCCOPTS -S LB+data-LDEORX.c && awk -f show.awk LB+data-LDEORX.s > LB+data-LDEORX.t && /bin/rm LB+data-LDEORX.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-LDSETX.exe affinity.o outs.o utils.o litmus_rand.o LB+data-LDSETX.c
$GCC $GCCOPTS -S LB+data-LDSETX.c && awk -f show.awk LB+data-LDSETX.s > LB+data-LDSETX.t && /bin/rm LB+data-LDSETX.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-LDSMAXX.exe affinity.o outs.o utils.o litmus_rand.o LB+data-LDSMAXX.c
$GCC $GCCOPTS -S LB+data-LDSMAXX.c && awk -f show.awk LB+data-LDSMAXX.s > LB+data-LDSMAXX.t && /bin/rm LB+data-LDSMAXX.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-LDUMAXX.exe affinity.o outs.o utils.o litmus_rand.o LB+data-LDUMAXX.c
$GCC $GCCOPTS -S LB+data-LDUMAXX.c && awk -f show.awk LB+data-LDUMAXX.s > LB+data-LDUMAXX.t && /bin/rm LB+data-LDUMAXX.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPW-base-dep1-read1.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPW-base-dep1-read1.c
$GCC $GCCOPTS -S LB+data-STPW-base-dep1-read1.c && awk -f show.awk LB+data-STPW-base-dep1-read1.s > LB+data-STPW-base-dep1-read1.t && /bin/rm LB+data-STPW-base-dep1-read1.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPW-base-dep1-read2.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPW-base-dep1-read2.c
$GCC $GCCOPTS -S LB+data-STPW-base-dep1-read2.c && awk -f show.awk LB+data-STPW-base-dep1-read2.s > LB+data-STPW-base-dep1-read2.t && /bin/rm LB+data-STPW-base-dep1-read2.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPW-base-dep2-read1.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPW-base-dep2-read1.c
$GCC $GCCOPTS -S LB+data-STPW-base-dep2-read1.c && awk -f show.awk LB+data-STPW-base-dep2-read1.s > LB+data-STPW-base-dep2-read1.t && /bin/rm LB+data-STPW-base-dep2-read1.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPW-base-dep2-read2.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPW-base-dep2-read2.c
$GCC $GCCOPTS -S LB+data-STPW-base-dep2-read2.c && awk -f show.awk LB+data-STPW-base-dep2-read2.s > LB+data-STPW-base-dep2-read2.t && /bin/rm LB+data-STPW-base-dep2-read2.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPW-post-dep1-read1.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPW-post-dep1-read1.c
$GCC $GCCOPTS -S LB+data-STPW-post-dep1-read1.c && awk -f show.awk LB+data-STPW-post-dep1-read1.s > LB+data-STPW-post-dep1-read1.t && /bin/rm LB+data-STPW-post-dep1-read1.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPW-post-dep1-read2.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPW-post-dep1-read2.c
$GCC $GCCOPTS -S LB+data-STPW-post-dep1-read2.c && awk -f show.awk LB+data-STPW-post-dep1-read2.s > LB+data-STPW-post-dep1-read2.t && /bin/rm LB+data-STPW-post-dep1-read2.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPW-post-dep2-read1.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPW-post-dep2-read1.c
$GCC $GCCOPTS -S LB+data-STPW-post-dep2-read1.c && awk -f show.awk LB+data-STPW-post-dep2-read1.s > LB+data-STPW-post-dep2-read1.t && /bin/rm LB+data-STPW-post-dep2-read1.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPW-post-dep2-read2.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPW-post-dep2-read2.c
$GCC $GCCOPTS -S LB+data-STPW-post-dep2-read2.c && awk -f show.awk LB+data-STPW-post-dep2-read2.s > LB+data-STPW-post-dep2-read2.t && /bin/rm LB+data-STPW-post-dep2-read2.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPW-pre-dep1-read1.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPW-pre-dep1-read1.c
$GCC $GCCOPTS -S LB+data-STPW-pre-dep1-read1.c && awk -f show.awk LB+data-STPW-pre-dep1-read1.s > LB+data-STPW-pre-dep1-read1.t && /bin/rm LB+data-STPW-pre-dep1-read1.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPW-pre-dep1-read2.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPW-pre-dep1-read2.c
$GCC $GCCOPTS -S LB+data-STPW-pre-dep1-read2.c && awk -f show.awk LB+data-STPW-pre-dep1-read2.s > LB+data-STPW-pre-dep1-read2.t && /bin/rm LB+data-STPW-pre-dep1-read2.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPW-pre-dep2-read1.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPW-pre-dep2-read1.c
$GCC $GCCOPTS -S LB+data-STPW-pre-dep2-read1.c && awk -f show.awk LB+data-STPW-pre-dep2-read1.s > LB+data-STPW-pre-dep2-read1.t && /bin/rm LB+data-STPW-pre-dep2-read1.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPW-pre-dep2-read2.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPW-pre-dep2-read2.c
$GCC $GCCOPTS -S LB+data-STPW-pre-dep2-read2.c && awk -f show.awk LB+data-STPW-pre-dep2-read2.s > LB+data-STPW-pre-dep2-read2.t && /bin/rm LB+data-STPW-pre-dep2-read2.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPX-base-dep1-read1.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPX-base-dep1-read1.c
$GCC $GCCOPTS -S LB+data-STPX-base-dep1-read1.c && awk -f show.awk LB+data-STPX-base-dep1-read1.s > LB+data-STPX-base-dep1-read1.t && /bin/rm LB+data-STPX-base-dep1-read1.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPX-base-dep1-read2.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPX-base-dep1-read2.c
$GCC $GCCOPTS -S LB+data-STPX-base-dep1-read2.c && awk -f show.awk LB+data-STPX-base-dep1-read2.s > LB+data-STPX-base-dep1-read2.t && /bin/rm LB+data-STPX-base-dep1-read2.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPX-base-dep2-read1.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPX-base-dep2-read1.c
$GCC $GCCOPTS -S LB+data-STPX-base-dep2-read1.c && awk -f show.awk LB+data-STPX-base-dep2-read1.s > LB+data-STPX-base-dep2-read1.t && /bin/rm LB+data-STPX-base-dep2-read1.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPX-base-dep2-read2.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPX-base-dep2-read2.c
$GCC $GCCOPTS -S LB+data-STPX-base-dep2-read2.c && awk -f show.awk LB+data-STPX-base-dep2-read2.s > LB+data-STPX-base-dep2-read2.t && /bin/rm LB+data-STPX-base-dep2-read2.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPX-post-dep1-read1.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPX-post-dep1-read1.c
$GCC $GCCOPTS -S LB+data-STPX-post-dep1-read1.c && awk -f show.awk LB+data-STPX-post-dep1-read1.s > LB+data-STPX-post-dep1-read1.t && /bin/rm LB+data-STPX-post-dep1-read1.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPX-post-dep1-read2.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPX-post-dep1-read2.c
$GCC $GCCOPTS -S LB+data-STPX-post-dep1-read2.c && awk -f show.awk LB+data-STPX-post-dep1-read2.s > LB+data-STPX-post-dep1-read2.t && /bin/rm LB+data-STPX-post-dep1-read2.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPX-post-dep2-read1.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPX-post-dep2-read1.c
$GCC $GCCOPTS -S LB+data-STPX-post-dep2-read1.c && awk -f show.awk LB+data-STPX-post-dep2-read1.s > LB+data-STPX-post-dep2-read1.t && /bin/rm LB+data-STPX-post-dep2-read1.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPX-post-dep2-read2.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPX-post-dep2-read2.c
$GCC $GCCOPTS -S LB+data-STPX-post-dep2-read2.c && awk -f show.awk LB+data-STPX-post-dep2-read2.s > LB+data-STPX-post-dep2-read2.t && /bin/rm LB+data-STPX-post-dep2-read2.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPX-pre-dep1-read1.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPX-pre-dep1-read1.c
$GCC $GCCOPTS -S LB+data-STPX-pre-dep1-read1.c && awk -f show.awk LB+data-STPX-pre-dep1-read1.s > LB+data-STPX-pre-dep1-read1.t && /bin/rm LB+data-STPX-pre-dep1-read1.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPX-pre-dep1-read2.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPX-pre-dep1-read2.c
$GCC $GCCOPTS -S LB+data-STPX-pre-dep1-read2.c && awk -f show.awk LB+data-STPX-pre-dep1-read2.s > LB+data-STPX-pre-dep1-read2.t && /bin/rm LB+data-STPX-pre-dep1-read2.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPX-pre-dep2-read1.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPX-pre-dep2-read1.c
$GCC $GCCOPTS -S LB+data-STPX-pre-dep2-read1.c && awk -f show.awk LB+data-STPX-pre-dep2-read1.s > LB+data-STPX-pre-dep2-read1.t && /bin/rm LB+data-STPX-pre-dep2-read1.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STPX-pre-dep2-read2.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STPX-pre-dep2-read2.c
$GCC $GCCOPTS -S LB+data-STPX-pre-dep2-read2.c && awk -f show.awk LB+data-STPX-pre-dep2-read2.s > LB+data-STPX-pre-dep2-read2.t && /bin/rm LB+data-STPX-pre-dep2-read2.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRBW-base.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRBW-base.c
$GCC $GCCOPTS -S LB+data-STRBW-base.c && awk -f show.awk LB+data-STRBW-base.s > LB+data-STRBW-base.t && /bin/rm LB+data-STRBW-base.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRBW-lsl.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRBW-lsl.c
$GCC $GCCOPTS -S LB+data-STRBW-lsl.c && awk -f show.awk LB+data-STRBW-lsl.s > LB+data-STRBW-lsl.t && /bin/rm LB+data-STRBW-lsl.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRBW-post.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRBW-post.c
$GCC $GCCOPTS -S LB+data-STRBW-post.c && awk -f show.awk LB+data-STRBW-post.s > LB+data-STRBW-post.t && /bin/rm LB+data-STRBW-post.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRBW-pre.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRBW-pre.c
$GCC $GCCOPTS -S LB+data-STRBW-pre.c && awk -f show.awk LB+data-STRBW-pre.s > LB+data-STRBW-pre.t && /bin/rm LB+data-STRBW-pre.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRBW-reg.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRBW-reg.c
$GCC $GCCOPTS -S LB+data-STRBW-reg.c && awk -f show.awk LB+data-STRBW-reg.s > LB+data-STRBW-reg.t && /bin/rm LB+data-STRBW-reg.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRBW-sxtw.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRBW-sxtw.c
$GCC $GCCOPTS -S LB+data-STRBW-sxtw.c && awk -f show.awk LB+data-STRBW-sxtw.s > LB+data-STRBW-sxtw.t && /bin/rm LB+data-STRBW-sxtw.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRBW-uxtw.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRBW-uxtw.c
$GCC $GCCOPTS -S LB+data-STRBW-uxtw.c && awk -f show.awk LB+data-STRBW-uxtw.s > LB+data-STRBW-uxtw.t && /bin/rm LB+data-STRBW-uxtw.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRHW-base.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRHW-base.c
$GCC $GCCOPTS -S LB+data-STRHW-base.c && awk -f show.awk LB+data-STRHW-base.s > LB+data-STRHW-base.t && /bin/rm LB+data-STRHW-base.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRHW-lsl.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRHW-lsl.c
$GCC $GCCOPTS -S LB+data-STRHW-lsl.c && awk -f show.awk LB+data-STRHW-lsl.s > LB+data-STRHW-lsl.t && /bin/rm LB+data-STRHW-lsl.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRHW-post.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRHW-post.c
$GCC $GCCOPTS -S LB+data-STRHW-post.c && awk -f show.awk LB+data-STRHW-post.s > LB+data-STRHW-post.t && /bin/rm LB+data-STRHW-post.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRHW-pre.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRHW-pre.c
$GCC $GCCOPTS -S LB+data-STRHW-pre.c && awk -f show.awk LB+data-STRHW-pre.s > LB+data-STRHW-pre.t && /bin/rm LB+data-STRHW-pre.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRHW-reg.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRHW-reg.c
$GCC $GCCOPTS -S LB+data-STRHW-reg.c && awk -f show.awk LB+data-STRHW-reg.s > LB+data-STRHW-reg.t && /bin/rm LB+data-STRHW-reg.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRHW-sxtw.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRHW-sxtw.c
$GCC $GCCOPTS -S LB+data-STRHW-sxtw.c && awk -f show.awk LB+data-STRHW-sxtw.s > LB+data-STRHW-sxtw.t && /bin/rm LB+data-STRHW-sxtw.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRHW-uxtw.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRHW-uxtw.c
$GCC $GCCOPTS -S LB+data-STRHW-uxtw.c && awk -f show.awk LB+data-STRHW-uxtw.s > LB+data-STRHW-uxtw.t && /bin/rm LB+data-STRHW-uxtw.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRW-base.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRW-base.c
$GCC $GCCOPTS -S LB+data-STRW-base.c && awk -f show.awk LB+data-STRW-base.s > LB+data-STRW-base.t && /bin/rm LB+data-STRW-base.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRW-lsl.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRW-lsl.c
$GCC $GCCOPTS -S LB+data-STRW-lsl.c && awk -f show.awk LB+data-STRW-lsl.s > LB+data-STRW-lsl.t && /bin/rm LB+data-STRW-lsl.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRW-post.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRW-post.c
$GCC $GCCOPTS -S LB+data-STRW-post.c && awk -f show.awk LB+data-STRW-post.s > LB+data-STRW-post.t && /bin/rm LB+data-STRW-post.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRW-pre.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRW-pre.c
$GCC $GCCOPTS -S LB+data-STRW-pre.c && awk -f show.awk LB+data-STRW-pre.s > LB+data-STRW-pre.t && /bin/rm LB+data-STRW-pre.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRW-reg.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRW-reg.c
$GCC $GCCOPTS -S LB+data-STRW-reg.c && awk -f show.awk LB+data-STRW-reg.s > LB+data-STRW-reg.t && /bin/rm LB+data-STRW-reg.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRW-sxtw.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRW-sxtw.c
$GCC $GCCOPTS -S LB+data-STRW-sxtw.c && awk -f show.awk LB+data-STRW-sxtw.s > LB+data-STRW-sxtw.t && /bin/rm LB+data-STRW-sxtw.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRW-uxtw.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRW-uxtw.c
$GCC $GCCOPTS -S LB+data-STRW-uxtw.c && awk -f show.awk LB+data-STRW-uxtw.s > LB+data-STRW-uxtw.t && /bin/rm LB+data-STRW-uxtw.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRX-base.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRX-base.c
$GCC $GCCOPTS -S LB+data-STRX-base.c && awk -f show.awk LB+data-STRX-base.s > LB+data-STRX-base.t && /bin/rm LB+data-STRX-base.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRX-lsl.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRX-lsl.c
$GCC $GCCOPTS -S LB+data-STRX-lsl.c && awk -f show.awk LB+data-STRX-lsl.s > LB+data-STRX-lsl.t && /bin/rm LB+data-STRX-lsl.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRX-post.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRX-post.c
$GCC $GCCOPTS -S LB+data-STRX-post.c && awk -f show.awk LB+data-STRX-post.s > LB+data-STRX-post.t && /bin/rm LB+data-STRX-post.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRX-pre.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRX-pre.c
$GCC $GCCOPTS -S LB+data-STRX-pre.c && awk -f show.awk LB+data-STRX-pre.s > LB+data-STRX-pre.t && /bin/rm LB+data-STRX-pre.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRX-reg.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRX-reg.c
$GCC $GCCOPTS -S LB+data-STRX-reg.c && awk -f show.awk LB+data-STRX-reg.s > LB+data-STRX-reg.t && /bin/rm LB+data-STRX-reg.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRX-sxtw.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRX-sxtw.c
$GCC $GCCOPTS -S LB+data-STRX-sxtw.c && awk -f show.awk LB+data-STRX-sxtw.s > LB+data-STRX-sxtw.t && /bin/rm LB+data-STRX-sxtw.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STRX-uxtw.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STRX-uxtw.c
$GCC $GCCOPTS -S LB+data-STRX-uxtw.c && awk -f show.awk LB+data-STRX-uxtw.s > LB+data-STRX-uxtw.t && /bin/rm LB+data-STRX-uxtw.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STXP.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STXP.c
$GCC $GCCOPTS -S LB+data-STXP.c && awk -f show.awk LB+data-STXP.s > LB+data-STXP.t && /bin/rm LB+data-STXP.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STXRBW.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STXRBW.c
$GCC $GCCOPTS -S LB+data-STXRBW.c && awk -f show.awk LB+data-STXRBW.s > LB+data-STXRBW.t && /bin/rm LB+data-STXRBW.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STXRHW.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STXRHW.c
$GCC $GCCOPTS -S LB+data-STXRHW.c && awk -f show.awk LB+data-STXRHW.s > LB+data-STXRHW.t && /bin/rm LB+data-STXRHW.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STXRW.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STXRW.c
$GCC $GCCOPTS -S LB+data-STXRW.c && awk -f show.awk LB+data-STXRW.s > LB+data-STXRW.t && /bin/rm LB+data-STXRW.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-STXRX.exe affinity.o outs.o utils.o litmus_rand.o LB+data-STXRX.c
$GCC $GCCOPTS -S LB+data-STXRX.c && awk -f show.awk LB+data-STXRX.s > LB+data-STXRX.t && /bin/rm LB+data-STXRX.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-SWPBW.exe affinity.o outs.o utils.o litmus_rand.o LB+data-SWPBW.c
$GCC $GCCOPTS -S LB+data-SWPBW.c && awk -f show.awk LB+data-SWPBW.s > LB+data-SWPBW.t && /bin/rm LB+data-SWPBW.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-SWPHW.exe affinity.o outs.o utils.o litmus_rand.o LB+data-SWPHW.c
$GCC $GCCOPTS -S LB+data-SWPHW.c && awk -f show.awk LB+data-SWPHW.s > LB+data-SWPHW.t && /bin/rm LB+data-SWPHW.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-SWPW.exe affinity.o outs.o utils.o litmus_rand.o LB+data-SWPW.c
$GCC $GCCOPTS -S LB+data-SWPW.c && awk -f show.awk LB+data-SWPW.s > LB+data-SWPW.t && /bin/rm LB+data-SWPW.s
$GCC $GCCOPTS $LINKOPTS -o LB+data-SWPX.exe affinity.o outs.o utils.o litmus_rand.o LB+data-SWPX.c
$GCC $GCCOPTS -S LB+data-SWPX.c && awk -f show.awk LB+data-SWPX.s > LB+data-SWPX.t && /bin/rm LB+data-SWPX.s
$GCC $GCCOPTS $LINKOPTS -o LB+pick-CSEL-src1-sel-data.exe affinity.o outs.o utils.o litmus_rand.o LB+pick-CSEL-src1-sel-data.c
$GCC $GCCOPTS -S LB+pick-CSEL-src1-sel-data.c && awk -f show.awk LB+pick-CSEL-src1-sel-data.s > LB+pick-CSEL-src1-sel-data.t && /bin/rm LB+pick-CSEL-src1-sel-data.s
$GCC $GCCOPTS $LINKOPTS -o LB+pick-CSEL-src2-unsel-data.exe affinity.o outs.o utils.o litmus_rand.o LB+pick-CSEL-src2-unsel-data.c
$GCC $GCCOPTS -S LB+pick-CSEL-src2-unsel-data.c && awk -f show.awk LB+pick-CSEL-src2-unsel-data.s > LB+pick-CSEL-src2-unsel-data.t && /bin/rm LB+pick-CSEL-src2-unsel-data.s
$GCC $GCCOPTS $LINKOPTS -o LB+pick-cond-CSEL-addr.exe affinity.o outs.o utils.o litmus_rand.o LB+pick-cond-CSEL-addr.c
$GCC $GCCOPTS -S LB+pick-cond-CSEL-addr.c && awk -f show.awk LB+pick-cond-CSEL-addr.s > LB+pick-cond-CSEL-addr.t && /bin/rm LB+pick-cond-CSEL-addr.s
$GCC $GCCOPTS $LINKOPTS -o LB+pick-cond-CSEL-data.exe affinity.o outs.o utils.o litmus_rand.o LB+pick-cond-CSEL-data.c
$GCC $GCCOPTS -S LB+pick-cond-CSEL-data.c && awk -f show.awk LB+pick-cond-CSEL-data.s > LB+pick-cond-CSEL-data.t && /bin/rm LB+pick-cond-CSEL-data.s
$GCC $GCCOPTS $LINKOPTS -o LB+pick-cond-CSET-addr.exe affinity.o outs.o utils.o litmus_rand.o LB+pick-cond-CSET-addr.c
$GCC $GCCOPTS -S LB+pick-cond-CSET-addr.c && awk -f show.awk LB+pick-cond-CSET-addr.s > LB+pick-cond-CSET-addr.t && /bin/rm LB+pick-cond-CSET-addr.s
$GCC $GCCOPTS $LINKOPTS -o LB+pick-cond-CSINC-data.exe affinity.o outs.o utils.o litmus_rand.o LB+pick-cond-CSINC-data.c
$GCC $GCCOPTS -S LB+pick-cond-CSINC-data.c && awk -f show.awk LB+pick-cond-CSINC-data.s > LB+pick-cond-CSINC-data.t && /bin/rm LB+pick-cond-CSINC-data.s
$GCC $GCCOPTS $LINKOPTS -o LB+pick-cond-CSINV-data.exe affinity.o outs.o utils.o litmus_rand.o LB+pick-cond-CSINV-data.c
$GCC $GCCOPTS -S LB+pick-cond-CSINV-data.c && awk -f show.awk LB+pick-cond-CSINV-data.s > LB+pick-cond-CSINV-data.t && /bin/rm LB+pick-cond-CSINV-data.s
$GCC $GCCOPTS $LINKOPTS -o LB+pick-cond-CSNEG-data.exe affinity.o outs.o utils.o litmus_rand.o LB+pick-cond-CSNEG-data.c
$GCC $GCCOPTS -S LB+pick-cond-CSNEG-data.c && awk -f show.awk LB+pick-cond-CSNEG-data.s > LB+pick-cond-CSNEG-data.t && /bin/rm LB+pick-cond-CSNEG-data.s
$GCC $GCCOPTS $LINKOPTS -o LB+wb-data-STPX-post.exe affinity.o outs.o utils.o litmus_rand.o LB+wb-data-STPX-post.c
$GCC $GCCOPTS -S LB+wb-data-STPX-post.c && awk -f show.awk LB+wb-data-STPX-post.s > LB+wb-data-STPX-post.t && /bin/rm LB+wb-data-STPX-post.s
$GCC $GCCOPTS $LINKOPTS -o LB+wb-data-STRBW-post.exe affinity.o outs.o utils.o litmus_rand.o LB+wb-data-STRBW-post.c
$GCC $GCCOPTS -S LB+wb-data-STRBW-post.c && awk -f show.awk LB+wb-data-STRBW-post.s > LB+wb-data-STRBW-post.t && /bin/rm LB+wb-data-STRBW-post.s
$GCC $GCCOPTS $LINKOPTS -o LB+wb-data-STRBW-pre.exe affinity.o outs.o utils.o litmus_rand.o LB+wb-data-STRBW-pre.c
$GCC $GCCOPTS -S LB+wb-data-STRBW-pre.c && awk -f show.awk LB+wb-data-STRBW-pre.s > LB+wb-data-STRBW-pre.t && /bin/rm LB+wb-data-STRBW-pre.s
$GCC $GCCOPTS $LINKOPTS -o LB+wb-data-STRX-post.exe affinity.o outs.o utils.o litmus_rand.o LB+wb-data-STRX-post.c
$GCC $GCCOPTS -S LB+wb-data-STRX-post.c && awk -f show.awk LB+wb-data-STRX-post.s > LB+wb-data-STRX-post.t && /bin/rm LB+wb-data-STRX-post.s
$GCC $GCCOPTS $LINKOPTS -o LB+wb-data-STRX-pre.exe affinity.o outs.o utils.o litmus_rand.o LB+wb-data-STRX-pre.c
$GCC $GCCOPTS -S LB+wb-data-STRX-pre.c && awk -f show.awk LB+wb-data-STRX-pre.s > LB+wb-data-STRX-pre.t && /bin/rm LB+wb-data-STRX-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-CASAX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-CASAX.c
$GCC $GCCOPTS -S MP+addr-CASAX.c && awk -f show.awk MP+addr-CASAX.s > MP+addr-CASAX.t && /bin/rm MP+addr-CASAX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-CASBW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-CASBW.c
$GCC $GCCOPTS -S MP+addr-CASBW.c && awk -f show.awk MP+addr-CASBW.s > MP+addr-CASBW.t && /bin/rm MP+addr-CASBW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-CASHW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-CASHW.c
$GCC $GCCOPTS -S MP+addr-CASHW.c && awk -f show.awk MP+addr-CASHW.s > MP+addr-CASHW.t && /bin/rm MP+addr-CASHW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-CASPW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-CASPW.c
$GCC $GCCOPTS -S MP+addr-CASPW.c && awk -f show.awk MP+addr-CASPW.s > MP+addr-CASPW.t && /bin/rm MP+addr-CASPW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-CASPX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-CASPX.c
$GCC $GCCOPTS -S MP+addr-CASPX.c && awk -f show.awk MP+addr-CASPX.s > MP+addr-CASPX.t && /bin/rm MP+addr-CASPX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-CASW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-CASW.c
$GCC $GCCOPTS -S MP+addr-CASW.c && awk -f show.awk MP+addr-CASW.s > MP+addr-CASW.t && /bin/rm MP+addr-CASW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-CASX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-CASX.c
$GCC $GCCOPTS -S MP+addr-CASX.c && awk -f show.awk MP+addr-CASX.s > MP+addr-CASX.t && /bin/rm MP+addr-CASX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDADDAX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDADDAX.c
$GCC $GCCOPTS -S MP+addr-LDADDAX.c && awk -f show.awk MP+addr-LDADDAX.s > MP+addr-LDADDAX.t && /bin/rm MP+addr-LDADDAX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDADDBW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDADDBW.c
$GCC $GCCOPTS -S MP+addr-LDADDBW.c && awk -f show.awk MP+addr-LDADDBW.s > MP+addr-LDADDBW.t && /bin/rm MP+addr-LDADDBW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDADDHW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDADDHW.c
$GCC $GCCOPTS -S MP+addr-LDADDHW.c && awk -f show.awk MP+addr-LDADDHW.s > MP+addr-LDADDHW.t && /bin/rm MP+addr-LDADDHW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDADDW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDADDW.c
$GCC $GCCOPTS -S MP+addr-LDADDW.c && awk -f show.awk MP+addr-LDADDW.s > MP+addr-LDADDW.t && /bin/rm MP+addr-LDADDW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDADDX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDADDX.c
$GCC $GCCOPTS -S MP+addr-LDADDX.c && awk -f show.awk MP+addr-LDADDX.s > MP+addr-LDADDX.t && /bin/rm MP+addr-LDADDX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDAPRBW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDAPRBW.c
$GCC $GCCOPTS -S MP+addr-LDAPRBW.c && awk -f show.awk MP+addr-LDAPRBW.s > MP+addr-LDAPRBW.t && /bin/rm MP+addr-LDAPRBW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDAPRHW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDAPRHW.c
$GCC $GCCOPTS -S MP+addr-LDAPRHW.c && awk -f show.awk MP+addr-LDAPRHW.s > MP+addr-LDAPRHW.t && /bin/rm MP+addr-LDAPRHW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDAPRW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDAPRW.c
$GCC $GCCOPTS -S MP+addr-LDAPRW.c && awk -f show.awk MP+addr-LDAPRW.s > MP+addr-LDAPRW.t && /bin/rm MP+addr-LDAPRW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDAPRX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDAPRX.c
$GCC $GCCOPTS -S MP+addr-LDAPRX.c && awk -f show.awk MP+addr-LDAPRX.s > MP+addr-LDAPRX.t && /bin/rm MP+addr-LDAPRX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDARBW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDARBW.c
$GCC $GCCOPTS -S MP+addr-LDARBW.c && awk -f show.awk MP+addr-LDARBW.s > MP+addr-LDARBW.t && /bin/rm MP+addr-LDARBW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDARHW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDARHW.c
$GCC $GCCOPTS -S MP+addr-LDARHW.c && awk -f show.awk MP+addr-LDARHW.s > MP+addr-LDARHW.t && /bin/rm MP+addr-LDARHW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDARW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDARW.c
$GCC $GCCOPTS -S MP+addr-LDARW.c && awk -f show.awk MP+addr-LDARW.s > MP+addr-LDARW.t && /bin/rm MP+addr-LDARW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDARX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDARX.c
$GCC $GCCOPTS -S MP+addr-LDARX.c && awk -f show.awk MP+addr-LDARX.s > MP+addr-LDARX.t && /bin/rm MP+addr-LDARX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDAXP.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDAXP.c
$GCC $GCCOPTS -S MP+addr-LDAXP.c && awk -f show.awk MP+addr-LDAXP.s > MP+addr-LDAXP.t && /bin/rm MP+addr-LDAXP.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDAXRX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDAXRX.c
$GCC $GCCOPTS -S MP+addr-LDAXRX.c && awk -f show.awk MP+addr-LDAXRX.s > MP+addr-LDAXRX.t && /bin/rm MP+addr-LDAXRX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDCLRX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDCLRX.c
$GCC $GCCOPTS -S MP+addr-LDCLRX.c && awk -f show.awk MP+addr-LDCLRX.s > MP+addr-LDCLRX.t && /bin/rm MP+addr-LDCLRX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDEORX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDEORX.c
$GCC $GCCOPTS -S MP+addr-LDEORX.c && awk -f show.awk MP+addr-LDEORX.s > MP+addr-LDEORX.t && /bin/rm MP+addr-LDEORX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDPSWX-base.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDPSWX-base.c
$GCC $GCCOPTS -S MP+addr-LDPSWX-base.c && awk -f show.awk MP+addr-LDPSWX-base.s > MP+addr-LDPSWX-base.t && /bin/rm MP+addr-LDPSWX-base.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDPSWX-post.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDPSWX-post.c
$GCC $GCCOPTS -S MP+addr-LDPSWX-post.c && awk -f show.awk MP+addr-LDPSWX-post.s > MP+addr-LDPSWX-post.t && /bin/rm MP+addr-LDPSWX-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDPSWX-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDPSWX-pre.c
$GCC $GCCOPTS -S MP+addr-LDPSWX-pre.c && awk -f show.awk MP+addr-LDPSWX-pre.s > MP+addr-LDPSWX-pre.t && /bin/rm MP+addr-LDPSWX-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDPW-base.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDPW-base.c
$GCC $GCCOPTS -S MP+addr-LDPW-base.c && awk -f show.awk MP+addr-LDPW-base.s > MP+addr-LDPW-base.t && /bin/rm MP+addr-LDPW-base.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDPW-post.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDPW-post.c
$GCC $GCCOPTS -S MP+addr-LDPW-post.c && awk -f show.awk MP+addr-LDPW-post.s > MP+addr-LDPW-post.t && /bin/rm MP+addr-LDPW-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDPW-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDPW-pre.c
$GCC $GCCOPTS -S MP+addr-LDPW-pre.c && awk -f show.awk MP+addr-LDPW-pre.s > MP+addr-LDPW-pre.t && /bin/rm MP+addr-LDPW-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDPX-base.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDPX-base.c
$GCC $GCCOPTS -S MP+addr-LDPX-base.c && awk -f show.awk MP+addr-LDPX-base.s > MP+addr-LDPX-base.t && /bin/rm MP+addr-LDPX-base.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDPX-post.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDPX-post.c
$GCC $GCCOPTS -S MP+addr-LDPX-post.c && awk -f show.awk MP+addr-LDPX-post.s > MP+addr-LDPX-post.t && /bin/rm MP+addr-LDPX-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDPX-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDPX-pre.c
$GCC $GCCOPTS -S MP+addr-LDPX-pre.c && awk -f show.awk MP+addr-LDPX-pre.s > MP+addr-LDPX-pre.t && /bin/rm MP+addr-LDPX-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRBW-base.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRBW-base.c
$GCC $GCCOPTS -S MP+addr-LDRBW-base.c && awk -f show.awk MP+addr-LDRBW-base.s > MP+addr-LDRBW-base.t && /bin/rm MP+addr-LDRBW-base.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRBW-lsl.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRBW-lsl.c
$GCC $GCCOPTS -S MP+addr-LDRBW-lsl.c && awk -f show.awk MP+addr-LDRBW-lsl.s > MP+addr-LDRBW-lsl.t && /bin/rm MP+addr-LDRBW-lsl.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRBW-post.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRBW-post.c
$GCC $GCCOPTS -S MP+addr-LDRBW-post.c && awk -f show.awk MP+addr-LDRBW-post.s > MP+addr-LDRBW-post.t && /bin/rm MP+addr-LDRBW-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRBW-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRBW-pre.c
$GCC $GCCOPTS -S MP+addr-LDRBW-pre.c && awk -f show.awk MP+addr-LDRBW-pre.s > MP+addr-LDRBW-pre.t && /bin/rm MP+addr-LDRBW-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRBW-reg.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRBW-reg.c
$GCC $GCCOPTS -S MP+addr-LDRBW-reg.c && awk -f show.awk MP+addr-LDRBW-reg.s > MP+addr-LDRBW-reg.t && /bin/rm MP+addr-LDRBW-reg.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRBW-sxtw.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRBW-sxtw.c
$GCC $GCCOPTS -S MP+addr-LDRBW-sxtw.c && awk -f show.awk MP+addr-LDRBW-sxtw.s > MP+addr-LDRBW-sxtw.t && /bin/rm MP+addr-LDRBW-sxtw.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRBW-uxtw.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRBW-uxtw.c
$GCC $GCCOPTS -S MP+addr-LDRBW-uxtw.c && awk -f show.awk MP+addr-LDRBW-uxtw.s > MP+addr-LDRBW-uxtw.t && /bin/rm MP+addr-LDRBW-uxtw.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRHW-base.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRHW-base.c
$GCC $GCCOPTS -S MP+addr-LDRHW-base.c && awk -f show.awk MP+addr-LDRHW-base.s > MP+addr-LDRHW-base.t && /bin/rm MP+addr-LDRHW-base.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRHW-lsl.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRHW-lsl.c
$GCC $GCCOPTS -S MP+addr-LDRHW-lsl.c && awk -f show.awk MP+addr-LDRHW-lsl.s > MP+addr-LDRHW-lsl.t && /bin/rm MP+addr-LDRHW-lsl.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRHW-post.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRHW-post.c
$GCC $GCCOPTS -S MP+addr-LDRHW-post.c && awk -f show.awk MP+addr-LDRHW-post.s > MP+addr-LDRHW-post.t && /bin/rm MP+addr-LDRHW-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRHW-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRHW-pre.c
$GCC $GCCOPTS -S MP+addr-LDRHW-pre.c && awk -f show.awk MP+addr-LDRHW-pre.s > MP+addr-LDRHW-pre.t && /bin/rm MP+addr-LDRHW-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRHW-reg.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRHW-reg.c
$GCC $GCCOPTS -S MP+addr-LDRHW-reg.c && awk -f show.awk MP+addr-LDRHW-reg.s > MP+addr-LDRHW-reg.t && /bin/rm MP+addr-LDRHW-reg.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRHW-sxtw.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRHW-sxtw.c
$GCC $GCCOPTS -S MP+addr-LDRHW-sxtw.c && awk -f show.awk MP+addr-LDRHW-sxtw.s > MP+addr-LDRHW-sxtw.t && /bin/rm MP+addr-LDRHW-sxtw.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRHW-uxtw.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRHW-uxtw.c
$GCC $GCCOPTS -S MP+addr-LDRHW-uxtw.c && awk -f show.awk MP+addr-LDRHW-uxtw.s > MP+addr-LDRHW-uxtw.t && /bin/rm MP+addr-LDRHW-uxtw.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRSBW-base.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRSBW-base.c
$GCC $GCCOPTS -S MP+addr-LDRSBW-base.c && awk -f show.awk MP+addr-LDRSBW-base.s > MP+addr-LDRSBW-base.t && /bin/rm MP+addr-LDRSBW-base.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRSBW-post.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRSBW-post.c
$GCC $GCCOPTS -S MP+addr-LDRSBW-post.c && awk -f show.awk MP+addr-LDRSBW-post.s > MP+addr-LDRSBW-post.t && /bin/rm MP+addr-LDRSBW-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRSBW-reg.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRSBW-reg.c
$GCC $GCCOPTS -S MP+addr-LDRSBW-reg.c && awk -f show.awk MP+addr-LDRSBW-reg.s > MP+addr-LDRSBW-reg.t && /bin/rm MP+addr-LDRSBW-reg.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRSBX-base.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRSBX-base.c
$GCC $GCCOPTS -S MP+addr-LDRSBX-base.c && awk -f show.awk MP+addr-LDRSBX-base.s > MP+addr-LDRSBX-base.t && /bin/rm MP+addr-LDRSBX-base.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRSBX-post.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRSBX-post.c
$GCC $GCCOPTS -S MP+addr-LDRSBX-post.c && awk -f show.awk MP+addr-LDRSBX-post.s > MP+addr-LDRSBX-post.t && /bin/rm MP+addr-LDRSBX-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRSBX-reg.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRSBX-reg.c
$GCC $GCCOPTS -S MP+addr-LDRSBX-reg.c && awk -f show.awk MP+addr-LDRSBX-reg.s > MP+addr-LDRSBX-reg.t && /bin/rm MP+addr-LDRSBX-reg.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRSHW-base.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRSHW-base.c
$GCC $GCCOPTS -S MP+addr-LDRSHW-base.c && awk -f show.awk MP+addr-LDRSHW-base.s > MP+addr-LDRSHW-base.t && /bin/rm MP+addr-LDRSHW-base.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRSHW-post.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRSHW-post.c
$GCC $GCCOPTS -S MP+addr-LDRSHW-post.c && awk -f show.awk MP+addr-LDRSHW-post.s > MP+addr-LDRSHW-post.t && /bin/rm MP+addr-LDRSHW-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRSHW-reg.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRSHW-reg.c
$GCC $GCCOPTS -S MP+addr-LDRSHW-reg.c && awk -f show.awk MP+addr-LDRSHW-reg.s > MP+addr-LDRSHW-reg.t && /bin/rm MP+addr-LDRSHW-reg.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRSHX-base.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRSHX-base.c
$GCC $GCCOPTS -S MP+addr-LDRSHX-base.c && awk -f show.awk MP+addr-LDRSHX-base.s > MP+addr-LDRSHX-base.t && /bin/rm MP+addr-LDRSHX-base.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRSHX-post.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRSHX-post.c
$GCC $GCCOPTS -S MP+addr-LDRSHX-post.c && awk -f show.awk MP+addr-LDRSHX-post.s > MP+addr-LDRSHX-post.t && /bin/rm MP+addr-LDRSHX-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRSHX-reg.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRSHX-reg.c
$GCC $GCCOPTS -S MP+addr-LDRSHX-reg.c && awk -f show.awk MP+addr-LDRSHX-reg.s > MP+addr-LDRSHX-reg.t && /bin/rm MP+addr-LDRSHX-reg.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRSWX-base.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRSWX-base.c
$GCC $GCCOPTS -S MP+addr-LDRSWX-base.c && awk -f show.awk MP+addr-LDRSWX-base.s > MP+addr-LDRSWX-base.t && /bin/rm MP+addr-LDRSWX-base.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRSWX-post.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRSWX-post.c
$GCC $GCCOPTS -S MP+addr-LDRSWX-post.c && awk -f show.awk MP+addr-LDRSWX-post.s > MP+addr-LDRSWX-post.t && /bin/rm MP+addr-LDRSWX-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRSWX-reg.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRSWX-reg.c
$GCC $GCCOPTS -S MP+addr-LDRSWX-reg.c && awk -f show.awk MP+addr-LDRSWX-reg.s > MP+addr-LDRSWX-reg.t && /bin/rm MP+addr-LDRSWX-reg.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRW-base.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRW-base.c
$GCC $GCCOPTS -S MP+addr-LDRW-base.c && awk -f show.awk MP+addr-LDRW-base.s > MP+addr-LDRW-base.t && /bin/rm MP+addr-LDRW-base.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRW-lsl.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRW-lsl.c
$GCC $GCCOPTS -S MP+addr-LDRW-lsl.c && awk -f show.awk MP+addr-LDRW-lsl.s > MP+addr-LDRW-lsl.t && /bin/rm MP+addr-LDRW-lsl.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRW-post.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRW-post.c
$GCC $GCCOPTS -S MP+addr-LDRW-post.c && awk -f show.awk MP+addr-LDRW-post.s > MP+addr-LDRW-post.t && /bin/rm MP+addr-LDRW-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRW-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRW-pre.c
$GCC $GCCOPTS -S MP+addr-LDRW-pre.c && awk -f show.awk MP+addr-LDRW-pre.s > MP+addr-LDRW-pre.t && /bin/rm MP+addr-LDRW-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRW-reg.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRW-reg.c
$GCC $GCCOPTS -S MP+addr-LDRW-reg.c && awk -f show.awk MP+addr-LDRW-reg.s > MP+addr-LDRW-reg.t && /bin/rm MP+addr-LDRW-reg.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRW-sxtw.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRW-sxtw.c
$GCC $GCCOPTS -S MP+addr-LDRW-sxtw.c && awk -f show.awk MP+addr-LDRW-sxtw.s > MP+addr-LDRW-sxtw.t && /bin/rm MP+addr-LDRW-sxtw.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRW-uxtw.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRW-uxtw.c
$GCC $GCCOPTS -S MP+addr-LDRW-uxtw.c && awk -f show.awk MP+addr-LDRW-uxtw.s > MP+addr-LDRW-uxtw.t && /bin/rm MP+addr-LDRW-uxtw.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRX-base.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRX-base.c
$GCC $GCCOPTS -S MP+addr-LDRX-base.c && awk -f show.awk MP+addr-LDRX-base.s > MP+addr-LDRX-base.t && /bin/rm MP+addr-LDRX-base.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRX-lsl.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRX-lsl.c
$GCC $GCCOPTS -S MP+addr-LDRX-lsl.c && awk -f show.awk MP+addr-LDRX-lsl.s > MP+addr-LDRX-lsl.t && /bin/rm MP+addr-LDRX-lsl.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRX-post.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRX-post.c
$GCC $GCCOPTS -S MP+addr-LDRX-post.c && awk -f show.awk MP+addr-LDRX-post.s > MP+addr-LDRX-post.t && /bin/rm MP+addr-LDRX-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRX-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRX-pre.c
$GCC $GCCOPTS -S MP+addr-LDRX-pre.c && awk -f show.awk MP+addr-LDRX-pre.s > MP+addr-LDRX-pre.t && /bin/rm MP+addr-LDRX-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRX-reg.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRX-reg.c
$GCC $GCCOPTS -S MP+addr-LDRX-reg.c && awk -f show.awk MP+addr-LDRX-reg.s > MP+addr-LDRX-reg.t && /bin/rm MP+addr-LDRX-reg.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRX-sxtw.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRX-sxtw.c
$GCC $GCCOPTS -S MP+addr-LDRX-sxtw.c && awk -f show.awk MP+addr-LDRX-sxtw.s > MP+addr-LDRX-sxtw.t && /bin/rm MP+addr-LDRX-sxtw.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDRX-uxtw.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDRX-uxtw.c
$GCC $GCCOPTS -S MP+addr-LDRX-uxtw.c && awk -f show.awk MP+addr-LDRX-uxtw.s > MP+addr-LDRX-uxtw.t && /bin/rm MP+addr-LDRX-uxtw.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDSETX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDSETX.c
$GCC $GCCOPTS -S MP+addr-LDSETX.c && awk -f show.awk MP+addr-LDSETX.s > MP+addr-LDSETX.t && /bin/rm MP+addr-LDSETX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDSMAXX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDSMAXX.c
$GCC $GCCOPTS -S MP+addr-LDSMAXX.c && awk -f show.awk MP+addr-LDSMAXX.s > MP+addr-LDSMAXX.t && /bin/rm MP+addr-LDSMAXX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDSMINX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDSMINX.c
$GCC $GCCOPTS -S MP+addr-LDSMINX.c && awk -f show.awk MP+addr-LDSMINX.s > MP+addr-LDSMINX.t && /bin/rm MP+addr-LDSMINX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDUMAXX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDUMAXX.c
$GCC $GCCOPTS -S MP+addr-LDUMAXX.c && awk -f show.awk MP+addr-LDUMAXX.s > MP+addr-LDUMAXX.t && /bin/rm MP+addr-LDUMAXX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDUMINX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDUMINX.c
$GCC $GCCOPTS -S MP+addr-LDUMINX.c && awk -f show.awk MP+addr-LDUMINX.s > MP+addr-LDUMINX.t && /bin/rm MP+addr-LDUMINX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDURW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDURW.c
$GCC $GCCOPTS -S MP+addr-LDURW.c && awk -f show.awk MP+addr-LDURW.s > MP+addr-LDURW.t && /bin/rm MP+addr-LDURW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDURX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDURX.c
$GCC $GCCOPTS -S MP+addr-LDURX.c && awk -f show.awk MP+addr-LDURX.s > MP+addr-LDURX.t && /bin/rm MP+addr-LDURX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDXP.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDXP.c
$GCC $GCCOPTS -S MP+addr-LDXP.c && awk -f show.awk MP+addr-LDXP.s > MP+addr-LDXP.t && /bin/rm MP+addr-LDXP.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDXRBW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDXRBW.c
$GCC $GCCOPTS -S MP+addr-LDXRBW.c && awk -f show.awk MP+addr-LDXRBW.s > MP+addr-LDXRBW.t && /bin/rm MP+addr-LDXRBW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDXRHW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDXRHW.c
$GCC $GCCOPTS -S MP+addr-LDXRHW.c && awk -f show.awk MP+addr-LDXRHW.s > MP+addr-LDXRHW.t && /bin/rm MP+addr-LDXRHW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDXRW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDXRW.c
$GCC $GCCOPTS -S MP+addr-LDXRW.c && awk -f show.awk MP+addr-LDXRW.s > MP+addr-LDXRW.t && /bin/rm MP+addr-LDXRW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-LDXRX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-LDXRX.c
$GCC $GCCOPTS -S MP+addr-LDXRX.c && awk -f show.awk MP+addr-LDXRX.s > MP+addr-LDXRX.t && /bin/rm MP+addr-LDXRX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-SWPAX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-SWPAX.c
$GCC $GCCOPTS -S MP+addr-SWPAX.c && awk -f show.awk MP+addr-SWPAX.s > MP+addr-SWPAX.t && /bin/rm MP+addr-SWPAX.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-SWPBW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-SWPBW.c
$GCC $GCCOPTS -S MP+addr-SWPBW.c && awk -f show.awk MP+addr-SWPBW.s > MP+addr-SWPBW.t && /bin/rm MP+addr-SWPBW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-SWPHW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-SWPHW.c
$GCC $GCCOPTS -S MP+addr-SWPHW.c && awk -f show.awk MP+addr-SWPHW.s > MP+addr-SWPHW.t && /bin/rm MP+addr-SWPHW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-SWPW.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-SWPW.c
$GCC $GCCOPTS -S MP+addr-SWPW.c && awk -f show.awk MP+addr-SWPW.s > MP+addr-SWPW.t && /bin/rm MP+addr-SWPW.s
$GCC $GCCOPTS $LINKOPTS -o MP+addr-SWPX.exe affinity.o outs.o utils.o litmus_rand.o MP+addr-SWPX.c
$GCC $GCCOPTS -S MP+addr-SWPX.c && awk -f show.awk MP+addr-SWPX.s > MP+addr-SWPX.t && /bin/rm MP+addr-SWPX.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-ADD-imm.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-ADD-imm.c
$GCC $GCCOPTS -S MP+alu-ADD-imm.c && awk -f show.awk MP+alu-ADD-imm.s > MP+alu-ADD-imm.t && /bin/rm MP+alu-ADD-imm.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-ADD-lsl.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-ADD-lsl.c
$GCC $GCCOPTS -S MP+alu-ADD-lsl.c && awk -f show.awk MP+alu-ADD-lsl.s > MP+alu-ADD-lsl.t && /bin/rm MP+alu-ADD-lsl.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-ADD-reg1.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-ADD-reg1.c
$GCC $GCCOPTS -S MP+alu-ADD-reg1.c && awk -f show.awk MP+alu-ADD-reg1.s > MP+alu-ADD-reg1.t && /bin/rm MP+alu-ADD-reg1.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-ADD-reg2.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-ADD-reg2.c
$GCC $GCCOPTS -S MP+alu-ADD-reg2.c && awk -f show.awk MP+alu-ADD-reg2.s > MP+alu-ADD-reg2.t && /bin/rm MP+alu-ADD-reg2.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-ADD-sxtw.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-ADD-sxtw.c
$GCC $GCCOPTS -S MP+alu-ADD-sxtw.c && awk -f show.awk MP+alu-ADD-sxtw.s > MP+alu-ADD-sxtw.t && /bin/rm MP+alu-ADD-sxtw.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-ADD-uxtw.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-ADD-uxtw.c
$GCC $GCCOPTS -S MP+alu-ADD-uxtw.c && awk -f show.awk MP+alu-ADD-uxtw.s > MP+alu-ADD-uxtw.t && /bin/rm MP+alu-ADD-uxtw.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-ADDS.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-ADDS.c
$GCC $GCCOPTS -S MP+alu-ADDS.c && awk -f show.awk MP+alu-ADDS.s > MP+alu-ADDS.t && /bin/rm MP+alu-ADDS.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-AND-imm.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-AND-imm.c
$GCC $GCCOPTS -S MP+alu-AND-imm.c && awk -f show.awk MP+alu-AND-imm.s > MP+alu-AND-imm.t && /bin/rm MP+alu-AND-imm.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-AND-reg.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-AND-reg.c
$GCC $GCCOPTS -S MP+alu-AND-reg.c && awk -f show.awk MP+alu-AND-reg.s > MP+alu-AND-reg.t && /bin/rm MP+alu-AND-reg.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-ANDS.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-ANDS.c
$GCC $GCCOPTS -S MP+alu-ANDS.c && awk -f show.awk MP+alu-ANDS.s > MP+alu-ANDS.t && /bin/rm MP+alu-ANDS.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-ASR-imm.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-ASR-imm.c
$GCC $GCCOPTS -S MP+alu-ASR-imm.c && awk -f show.awk MP+alu-ASR-imm.s > MP+alu-ASR-imm.t && /bin/rm MP+alu-ASR-imm.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-ASRV.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-ASRV.c
$GCC $GCCOPTS -S MP+alu-ASRV.c && awk -f show.awk MP+alu-ASRV.s > MP+alu-ASRV.t && /bin/rm MP+alu-ASRV.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-BIC.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-BIC.c
$GCC $GCCOPTS -S MP+alu-BIC.c && awk -f show.awk MP+alu-BIC.s > MP+alu-BIC.t && /bin/rm MP+alu-BIC.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-BICS.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-BICS.c
$GCC $GCCOPTS -S MP+alu-BICS.c && awk -f show.awk MP+alu-BICS.s > MP+alu-BICS.t && /bin/rm MP+alu-BICS.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-EON.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-EON.c
$GCC $GCCOPTS -S MP+alu-EON.c && awk -f show.awk MP+alu-EON.s > MP+alu-EON.t && /bin/rm MP+alu-EON.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-EOR-imm.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-EOR-imm.c
$GCC $GCCOPTS -S MP+alu-EOR-imm.c && awk -f show.awk MP+alu-EOR-imm.s > MP+alu-EOR-imm.t && /bin/rm MP+alu-EOR-imm.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-EOR-reg.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-EOR-reg.c
$GCC $GCCOPTS -S MP+alu-EOR-reg.c && awk -f show.awk MP+alu-EOR-reg.s > MP+alu-EOR-reg.t && /bin/rm MP+alu-EOR-reg.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-EOR-self.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-EOR-self.c
$GCC $GCCOPTS -S MP+alu-EOR-self.c && awk -f show.awk MP+alu-EOR-self.s > MP+alu-EOR-self.t && /bin/rm MP+alu-EOR-self.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-EXTR-1.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-EXTR-1.c
$GCC $GCCOPTS -S MP+alu-EXTR-1.c && awk -f show.awk MP+alu-EXTR-1.s > MP+alu-EXTR-1.t && /bin/rm MP+alu-EXTR-1.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-EXTR-2.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-EXTR-2.c
$GCC $GCCOPTS -S MP+alu-EXTR-2.c && awk -f show.awk MP+alu-EXTR-2.s > MP+alu-EXTR-2.t && /bin/rm MP+alu-EXTR-2.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-LSL-imm.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-LSL-imm.c
$GCC $GCCOPTS -S MP+alu-LSL-imm.c && awk -f show.awk MP+alu-LSL-imm.s > MP+alu-LSL-imm.t && /bin/rm MP+alu-LSL-imm.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-LSLV-amount.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-LSLV-amount.c
$GCC $GCCOPTS -S MP+alu-LSLV-amount.c && awk -f show.awk MP+alu-LSLV-amount.s > MP+alu-LSLV-amount.t && /bin/rm MP+alu-LSLV-amount.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-LSLV.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-LSLV.c
$GCC $GCCOPTS -S MP+alu-LSLV.c && awk -f show.awk MP+alu-LSLV.s > MP+alu-LSLV.t && /bin/rm MP+alu-LSLV.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-LSR-imm.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-LSR-imm.c
$GCC $GCCOPTS -S MP+alu-LSR-imm.c && awk -f show.awk MP+alu-LSR-imm.s > MP+alu-LSR-imm.t && /bin/rm MP+alu-LSR-imm.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-LSRV.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-LSRV.c
$GCC $GCCOPTS -S MP+alu-LSRV.c && awk -f show.awk MP+alu-LSRV.s > MP+alu-LSRV.t && /bin/rm MP+alu-LSRV.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-MADD-1.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-MADD-1.c
$GCC $GCCOPTS -S MP+alu-MADD-1.c && awk -f show.awk MP+alu-MADD-1.s > MP+alu-MADD-1.t && /bin/rm MP+alu-MADD-1.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-MADD-acc.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-MADD-acc.c
$GCC $GCCOPTS -S MP+alu-MADD-acc.c && awk -f show.awk MP+alu-MADD-acc.s > MP+alu-MADD-acc.t && /bin/rm MP+alu-MADD-acc.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-MNEG.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-MNEG.c
$GCC $GCCOPTS -S MP+alu-MNEG.c && awk -f show.awk MP+alu-MNEG.s > MP+alu-MNEG.t && /bin/rm MP+alu-MNEG.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-MOV-reg.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-MOV-reg.c
$GCC $GCCOPTS -S MP+alu-MOV-reg.c && awk -f show.awk MP+alu-MOV-reg.s > MP+alu-MOV-reg.t && /bin/rm MP+alu-MOV-reg.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-MOVK-dst.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-MOVK-dst.c
$GCC $GCCOPTS -S MP+alu-MOVK-dst.c && awk -f show.awk MP+alu-MOVK-dst.s > MP+alu-MOVK-dst.t && /bin/rm MP+alu-MOVK-dst.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-MSUB.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-MSUB.c
$GCC $GCCOPTS -S MP+alu-MSUB.c && awk -f show.awk MP+alu-MSUB.s > MP+alu-MSUB.t && /bin/rm MP+alu-MSUB.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-MUL.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-MUL.c
$GCC $GCCOPTS -S MP+alu-MUL.c && awk -f show.awk MP+alu-MUL.s > MP+alu-MUL.t && /bin/rm MP+alu-MUL.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-MVN.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-MVN.c
$GCC $GCCOPTS -S MP+alu-MVN.c && awk -f show.awk MP+alu-MVN.s > MP+alu-MVN.t && /bin/rm MP+alu-MVN.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-NEG.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-NEG.c
$GCC $GCCOPTS -S MP+alu-NEG.c && awk -f show.awk MP+alu-NEG.s > MP+alu-NEG.t && /bin/rm MP+alu-NEG.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-ORN.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-ORN.c
$GCC $GCCOPTS -S MP+alu-ORN.c && awk -f show.awk MP+alu-ORN.s > MP+alu-ORN.t && /bin/rm MP+alu-ORN.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-ORR-imm.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-ORR-imm.c
$GCC $GCCOPTS -S MP+alu-ORR-imm.c && awk -f show.awk MP+alu-ORR-imm.s > MP+alu-ORR-imm.t && /bin/rm MP+alu-ORR-imm.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-ORR-reg.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-ORR-reg.c
$GCC $GCCOPTS -S MP+alu-ORR-reg.c && awk -f show.awk MP+alu-ORR-reg.s > MP+alu-ORR-reg.t && /bin/rm MP+alu-ORR-reg.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-RBIT.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-RBIT.c
$GCC $GCCOPTS -S MP+alu-RBIT.c && awk -f show.awk MP+alu-RBIT.s > MP+alu-RBIT.t && /bin/rm MP+alu-RBIT.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-REV.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-REV.c
$GCC $GCCOPTS -S MP+alu-REV.c && awk -f show.awk MP+alu-REV.s > MP+alu-REV.t && /bin/rm MP+alu-REV.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-REV16.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-REV16.c
$GCC $GCCOPTS -S MP+alu-REV16.c && awk -f show.awk MP+alu-REV16.s > MP+alu-REV16.t && /bin/rm MP+alu-REV16.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-REV32.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-REV32.c
$GCC $GCCOPTS -S MP+alu-REV32.c && awk -f show.awk MP+alu-REV32.s > MP+alu-REV32.t && /bin/rm MP+alu-REV32.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-ROR-imm.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-ROR-imm.c
$GCC $GCCOPTS -S MP+alu-ROR-imm.c && awk -f show.awk MP+alu-ROR-imm.s > MP+alu-ROR-imm.t && /bin/rm MP+alu-ROR-imm.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-RORV.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-RORV.c
$GCC $GCCOPTS -S MP+alu-RORV.c && awk -f show.awk MP+alu-RORV.s > MP+alu-RORV.t && /bin/rm MP+alu-RORV.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-SMADDL.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-SMADDL.c
$GCC $GCCOPTS -S MP+alu-SMADDL.c && awk -f show.awk MP+alu-SMADDL.s > MP+alu-SMADDL.t && /bin/rm MP+alu-SMADDL.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-SMSUBL.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-SMSUBL.c
$GCC $GCCOPTS -S MP+alu-SMSUBL.c && awk -f show.awk MP+alu-SMSUBL.s > MP+alu-SMSUBL.t && /bin/rm MP+alu-SMSUBL.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-SMULL.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-SMULL.c
$GCC $GCCOPTS -S MP+alu-SMULL.c && awk -f show.awk MP+alu-SMULL.s > MP+alu-SMULL.t && /bin/rm MP+alu-SMULL.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-SUB-imm.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-SUB-imm.c
$GCC $GCCOPTS -S MP+alu-SUB-imm.c && awk -f show.awk MP+alu-SUB-imm.s > MP+alu-SUB-imm.t && /bin/rm MP+alu-SUB-imm.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-SUB-reg.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-SUB-reg.c
$GCC $GCCOPTS -S MP+alu-SUB-reg.c && awk -f show.awk MP+alu-SUB-reg.s > MP+alu-SUB-reg.t && /bin/rm MP+alu-SUB-reg.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-SUBS.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-SUBS.c
$GCC $GCCOPTS -S MP+alu-SUBS.c && awk -f show.awk MP+alu-SUBS.s > MP+alu-SUBS.t && /bin/rm MP+alu-SUBS.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-SXTW.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-SXTW.c
$GCC $GCCOPTS -S MP+alu-SXTW.c && awk -f show.awk MP+alu-SXTW.s > MP+alu-SXTW.t && /bin/rm MP+alu-SXTW.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-UMADDL.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-UMADDL.c
$GCC $GCCOPTS -S MP+alu-UMADDL.c && awk -f show.awk MP+alu-UMADDL.s > MP+alu-UMADDL.t && /bin/rm MP+alu-UMADDL.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-UMSUBL.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-UMSUBL.c
$GCC $GCCOPTS -S MP+alu-UMSUBL.c && awk -f show.awk MP+alu-UMSUBL.s > MP+alu-UMSUBL.t && /bin/rm MP+alu-UMSUBL.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-UMULL.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-UMULL.c
$GCC $GCCOPTS -S MP+alu-UMULL.c && awk -f show.awk MP+alu-UMULL.s > MP+alu-UMULL.t && /bin/rm MP+alu-UMULL.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-W-ADD.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-W-ADD.c
$GCC $GCCOPTS -S MP+alu-W-ADD.c && awk -f show.awk MP+alu-W-ADD.s > MP+alu-W-ADD.t && /bin/rm MP+alu-W-ADD.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-W-EOR.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-W-EOR.c
$GCC $GCCOPTS -S MP+alu-W-EOR.c && awk -f show.awk MP+alu-W-EOR.s > MP+alu-W-EOR.t && /bin/rm MP+alu-W-EOR.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-none-MOVN.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-none-MOVN.c
$GCC $GCCOPTS -S MP+alu-none-MOVN.c && awk -f show.awk MP+alu-none-MOVN.s > MP+alu-none-MOVN.t && /bin/rm MP+alu-none-MOVN.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-none-MOVZ-lsl.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-none-MOVZ-lsl.c
$GCC $GCCOPTS -S MP+alu-none-MOVZ-lsl.c && awk -f show.awk MP+alu-none-MOVZ-lsl.s > MP+alu-none-MOVZ-lsl.t && /bin/rm MP+alu-none-MOVZ-lsl.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-none-MOVZ.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-none-MOVZ.c
$GCC $GCCOPTS -S MP+alu-none-MOVZ.c && awk -f show.awk MP+alu-none-MOVZ.s > MP+alu-none-MOVZ.t && /bin/rm MP+alu-none-MOVZ.s
$GCC $GCCOPTS $LINKOPTS -o MP+alu-none-kill.exe affinity.o outs.o utils.o litmus_rand.o MP+alu-none-kill.c
$GCC $GCCOPTS -S MP+alu-none-kill.c && awk -f show.awk MP+alu-none-kill.s > MP+alu-none-kill.t && /bin/rm MP+alu-none-kill.s
$GCC $GCCOPTS $LINKOPTS -o MP+cas-rs-fail.exe affinity.o outs.o utils.o litmus_rand.o MP+cas-rs-fail.c
$GCC $GCCOPTS -S MP+cas-rs-fail.c && awk -f show.awk MP+cas-rs-fail.s > MP+cas-rs-fail.t && /bin/rm MP+cas-rs-fail.s
$GCC $GCCOPTS $LINKOPTS -o MP+cas-rs-ok.exe affinity.o outs.o utils.o litmus_rand.o MP+cas-rs-ok.c
$GCC $GCCOPTS -S MP+cas-rs-ok.c && awk -f show.awk MP+cas-rs-ok.s > MP+cas-rs-ok.t && /bin/rm MP+cas-rs-ok.s
$GCC $GCCOPTS $LINKOPTS -o MP+ctrl-CBNZ-X.exe affinity.o outs.o utils.o litmus_rand.o MP+ctrl-CBNZ-X.c
$GCC $GCCOPTS -S MP+ctrl-CBNZ-X.c && awk -f show.awk MP+ctrl-CBNZ-X.s > MP+ctrl-CBNZ-X.t && /bin/rm MP+ctrl-CBNZ-X.s
$GCC $GCCOPTS $LINKOPTS -o MP+ctrl-CMP-BEQ.exe affinity.o outs.o utils.o litmus_rand.o MP+ctrl-CMP-BEQ.c
$GCC $GCCOPTS -S MP+ctrl-CMP-BEQ.c && awk -f show.awk MP+ctrl-CMP-BEQ.s > MP+ctrl-CMP-BEQ.t && /bin/rm MP+ctrl-CMP-BEQ.s
$GCC $GCCOPTS $LINKOPTS -o MP+ctrl-TBZ-X.exe affinity.o outs.o utils.o litmus_rand.o MP+ctrl-TBZ-X.c
$GCC $GCCOPTS -S MP+ctrl-TBZ-X.c && awk -f show.awk MP+ctrl-TBZ-X.s > MP+ctrl-TBZ-X.t && /bin/rm MP+ctrl-TBZ-X.s
$GCC $GCCOPTS $LINKOPTS -o MP+ctrlisb-CBNZ-X.exe affinity.o outs.o utils.o litmus_rand.o MP+ctrlisb-CBNZ-X.c
$GCC $GCCOPTS -S MP+ctrlisb-CBNZ-X.c && awk -f show.awk MP+ctrlisb-CBNZ-X.s > MP+ctrlisb-CBNZ-X.t && /bin/rm MP+ctrlisb-CBNZ-X.s
$GCC $GCCOPTS $LINKOPTS -o MP+ctrlisb-CMP-BEQ.exe affinity.o outs.o utils.o litmus_rand.o MP+ctrlisb-CMP-BEQ.c
$GCC $GCCOPTS -S MP+ctrlisb-CMP-BEQ.c && awk -f show.awk MP+ctrlisb-CMP-BEQ.s > MP+ctrlisb-CMP-BEQ.t && /bin/rm MP+ctrlisb-CMP-BEQ.s
$GCC $GCCOPTS $LINKOPTS -o MP+ctrlisb-TBZ-X.exe affinity.o outs.o utils.o litmus_rand.o MP+ctrlisb-TBZ-X.c
$GCC $GCCOPTS -S MP+ctrlisb-TBZ-X.c && awk -f show.awk MP+ctrlisb-TBZ-X.s > MP+ctrlisb-TBZ-X.t && /bin/rm MP+ctrlisb-TBZ-X.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CINC.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CINC.c
$GCC $GCCOPTS -S MP+pick-CINC.c && awk -f show.awk MP+pick-CINC.s > MP+pick-CINC.t && /bin/rm MP+pick-CINC.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CSEL-src1-sel.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CSEL-src1-sel.c
$GCC $GCCOPTS -S MP+pick-CSEL-src1-sel.c && awk -f show.awk MP+pick-CSEL-src1-sel.s > MP+pick-CSEL-src1-sel.t && /bin/rm MP+pick-CSEL-src1-sel.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CSEL-src1-unsel.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CSEL-src1-unsel.c
$GCC $GCCOPTS -S MP+pick-CSEL-src1-unsel.c && awk -f show.awk MP+pick-CSEL-src1-unsel.s > MP+pick-CSEL-src1-unsel.t && /bin/rm MP+pick-CSEL-src1-unsel.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CSEL-src2-sel.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CSEL-src2-sel.c
$GCC $GCCOPTS -S MP+pick-CSEL-src2-sel.c && awk -f show.awk MP+pick-CSEL-src2-sel.s > MP+pick-CSEL-src2-sel.t && /bin/rm MP+pick-CSEL-src2-sel.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CSEL-src2-unsel.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CSEL-src2-unsel.c
$GCC $GCCOPTS -S MP+pick-CSEL-src2-unsel.c && awk -f show.awk MP+pick-CSEL-src2-unsel.s > MP+pick-CSEL-src2-unsel.t && /bin/rm MP+pick-CSEL-src2-unsel.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CSINC-src1-sel.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CSINC-src1-sel.c
$GCC $GCCOPTS -S MP+pick-CSINC-src1-sel.c && awk -f show.awk MP+pick-CSINC-src1-sel.s > MP+pick-CSINC-src1-sel.t && /bin/rm MP+pick-CSINC-src1-sel.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CSINC-src1-unsel.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CSINC-src1-unsel.c
$GCC $GCCOPTS -S MP+pick-CSINC-src1-unsel.c && awk -f show.awk MP+pick-CSINC-src1-unsel.s > MP+pick-CSINC-src1-unsel.t && /bin/rm MP+pick-CSINC-src1-unsel.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CSINC-src2-sel.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CSINC-src2-sel.c
$GCC $GCCOPTS -S MP+pick-CSINC-src2-sel.c && awk -f show.awk MP+pick-CSINC-src2-sel.s > MP+pick-CSINC-src2-sel.t && /bin/rm MP+pick-CSINC-src2-sel.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CSINC-src2-unsel.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CSINC-src2-unsel.c
$GCC $GCCOPTS -S MP+pick-CSINC-src2-unsel.c && awk -f show.awk MP+pick-CSINC-src2-unsel.s > MP+pick-CSINC-src2-unsel.t && /bin/rm MP+pick-CSINC-src2-unsel.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CSINV-src1-sel.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CSINV-src1-sel.c
$GCC $GCCOPTS -S MP+pick-CSINV-src1-sel.c && awk -f show.awk MP+pick-CSINV-src1-sel.s > MP+pick-CSINV-src1-sel.t && /bin/rm MP+pick-CSINV-src1-sel.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CSINV-src1-unsel.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CSINV-src1-unsel.c
$GCC $GCCOPTS -S MP+pick-CSINV-src1-unsel.c && awk -f show.awk MP+pick-CSINV-src1-unsel.s > MP+pick-CSINV-src1-unsel.t && /bin/rm MP+pick-CSINV-src1-unsel.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CSINV-src2-sel.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CSINV-src2-sel.c
$GCC $GCCOPTS -S MP+pick-CSINV-src2-sel.c && awk -f show.awk MP+pick-CSINV-src2-sel.s > MP+pick-CSINV-src2-sel.t && /bin/rm MP+pick-CSINV-src2-sel.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CSINV-src2-unsel.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CSINV-src2-unsel.c
$GCC $GCCOPTS -S MP+pick-CSINV-src2-unsel.c && awk -f show.awk MP+pick-CSINV-src2-unsel.s > MP+pick-CSINV-src2-unsel.t && /bin/rm MP+pick-CSINV-src2-unsel.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CSNEG-src1-sel.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CSNEG-src1-sel.c
$GCC $GCCOPTS -S MP+pick-CSNEG-src1-sel.c && awk -f show.awk MP+pick-CSNEG-src1-sel.s > MP+pick-CSNEG-src1-sel.t && /bin/rm MP+pick-CSNEG-src1-sel.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CSNEG-src1-unsel.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CSNEG-src1-unsel.c
$GCC $GCCOPTS -S MP+pick-CSNEG-src1-unsel.c && awk -f show.awk MP+pick-CSNEG-src1-unsel.s > MP+pick-CSNEG-src1-unsel.t && /bin/rm MP+pick-CSNEG-src1-unsel.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CSNEG-src2-sel.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CSNEG-src2-sel.c
$GCC $GCCOPTS -S MP+pick-CSNEG-src2-sel.c && awk -f show.awk MP+pick-CSNEG-src2-sel.s > MP+pick-CSNEG-src2-sel.t && /bin/rm MP+pick-CSNEG-src2-sel.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-CSNEG-src2-unsel.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-CSNEG-src2-unsel.c
$GCC $GCCOPTS -S MP+pick-CSNEG-src2-unsel.c && awk -f show.awk MP+pick-CSNEG-src2-unsel.s > MP+pick-CSNEG-src2-unsel.t && /bin/rm MP+pick-CSNEG-src2-unsel.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-cond-CSEL.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-cond-CSEL.c
$GCC $GCCOPTS -S MP+pick-cond-CSEL.c && awk -f show.awk MP+pick-cond-CSEL.s > MP+pick-cond-CSEL.t && /bin/rm MP+pick-cond-CSEL.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-cond-CSET.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-cond-CSET.c
$GCC $GCCOPTS -S MP+pick-cond-CSET.c && awk -f show.awk MP+pick-cond-CSET.s > MP+pick-cond-CSET.t && /bin/rm MP+pick-cond-CSET.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-cond-CSETM.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-cond-CSETM.c
$GCC $GCCOPTS -S MP+pick-cond-CSETM.c && awk -f show.awk MP+pick-cond-CSETM.s > MP+pick-cond-CSETM.t && /bin/rm MP+pick-cond-CSETM.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-cond-CSINC.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-cond-CSINC.c
$GCC $GCCOPTS -S MP+pick-cond-CSINC.c && awk -f show.awk MP+pick-cond-CSINC.s > MP+pick-cond-CSINC.t && /bin/rm MP+pick-cond-CSINC.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-cond-CSINV.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-cond-CSINV.c
$GCC $GCCOPTS -S MP+pick-cond-CSINV.c && awk -f show.awk MP+pick-cond-CSINV.s > MP+pick-cond-CSINV.t && /bin/rm MP+pick-cond-CSINV.s
$GCC $GCCOPTS $LINKOPTS -o MP+pick-cond-CSNEG.exe affinity.o outs.o utils.o litmus_rand.o MP+pick-cond-CSNEG.c
$GCC $GCCOPTS -S MP+pick-cond-CSNEG.c && awk -f show.awk MP+pick-cond-CSNEG.s > MP+pick-cond-CSNEG.t && /bin/rm MP+pick-cond-CSNEG.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-CASBW.exe affinity.o outs.o utils.o litmus_rand.o MP+src-CASBW.c
$GCC $GCCOPTS -S MP+src-CASBW.c && awk -f show.awk MP+src-CASBW.s > MP+src-CASBW.t && /bin/rm MP+src-CASBW.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-CASP-rs1.exe affinity.o outs.o utils.o litmus_rand.o MP+src-CASP-rs1.c
$GCC $GCCOPTS -S MP+src-CASP-rs1.c && awk -f show.awk MP+src-CASP-rs1.s > MP+src-CASP-rs1.t && /bin/rm MP+src-CASP-rs1.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-CASP-rs2.exe affinity.o outs.o utils.o litmus_rand.o MP+src-CASP-rs2.c
$GCC $GCCOPTS -S MP+src-CASP-rs2.c && awk -f show.awk MP+src-CASP-rs2.s > MP+src-CASP-rs2.t && /bin/rm MP+src-CASP-rs2.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-CASW.exe affinity.o outs.o utils.o litmus_rand.o MP+src-CASW.c
$GCC $GCCOPTS -S MP+src-CASW.c && awk -f show.awk MP+src-CASW.s > MP+src-CASW.t && /bin/rm MP+src-CASW.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-CASX.exe affinity.o outs.o utils.o litmus_rand.o MP+src-CASX.c
$GCC $GCCOPTS -S MP+src-CASX.c && awk -f show.awk MP+src-CASX.s > MP+src-CASX.t && /bin/rm MP+src-CASX.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDADDHW.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDADDHW.c
$GCC $GCCOPTS -S MP+src-LDADDHW.c && awk -f show.awk MP+src-LDADDHW.s > MP+src-LDADDHW.t && /bin/rm MP+src-LDADDHW.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDADDX.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDADDX.c
$GCC $GCCOPTS -S MP+src-LDADDX.c && awk -f show.awk MP+src-LDADDX.s > MP+src-LDADDX.t && /bin/rm MP+src-LDADDX.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDCLRX.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDCLRX.c
$GCC $GCCOPTS -S MP+src-LDCLRX.c && awk -f show.awk MP+src-LDCLRX.s > MP+src-LDCLRX.t && /bin/rm MP+src-LDCLRX.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDEORX.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDEORX.c
$GCC $GCCOPTS -S MP+src-LDEORX.c && awk -f show.awk MP+src-LDEORX.s > MP+src-LDEORX.t && /bin/rm MP+src-LDEORX.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDPSWX-dst1.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDPSWX-dst1.c
$GCC $GCCOPTS -S MP+src-LDPSWX-dst1.c && awk -f show.awk MP+src-LDPSWX-dst1.s > MP+src-LDPSWX-dst1.t && /bin/rm MP+src-LDPSWX-dst1.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDPSWX-dst2.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDPSWX-dst2.c
$GCC $GCCOPTS -S MP+src-LDPSWX-dst2.c && awk -f show.awk MP+src-LDPSWX-dst2.s > MP+src-LDPSWX-dst2.t && /bin/rm MP+src-LDPSWX-dst2.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDPW-dst1.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDPW-dst1.c
$GCC $GCCOPTS -S MP+src-LDPW-dst1.c && awk -f show.awk MP+src-LDPW-dst1.s > MP+src-LDPW-dst1.t && /bin/rm MP+src-LDPW-dst1.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDPW-dst2.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDPW-dst2.c
$GCC $GCCOPTS -S MP+src-LDPW-dst2.c && awk -f show.awk MP+src-LDPW-dst2.s > MP+src-LDPW-dst2.t && /bin/rm MP+src-LDPW-dst2.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDPX-dst1.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDPX-dst1.c
$GCC $GCCOPTS -S MP+src-LDPX-dst1.c && awk -f show.awk MP+src-LDPX-dst1.s > MP+src-LDPX-dst1.t && /bin/rm MP+src-LDPX-dst1.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDPX-dst2.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDPX-dst2.c
$GCC $GCCOPTS -S MP+src-LDPX-dst2.c && awk -f show.awk MP+src-LDPX-dst2.s > MP+src-LDPX-dst2.t && /bin/rm MP+src-LDPX-dst2.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDRBW.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDRBW.c
$GCC $GCCOPTS -S MP+src-LDRBW.c && awk -f show.awk MP+src-LDRBW.s > MP+src-LDRBW.t && /bin/rm MP+src-LDRBW.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDRHW.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDRHW.c
$GCC $GCCOPTS -S MP+src-LDRHW.c && awk -f show.awk MP+src-LDRHW.s > MP+src-LDRHW.t && /bin/rm MP+src-LDRHW.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDRSBW.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDRSBW.c
$GCC $GCCOPTS -S MP+src-LDRSBW.c && awk -f show.awk MP+src-LDRSBW.s > MP+src-LDRSBW.t && /bin/rm MP+src-LDRSBW.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDRSBX.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDRSBX.c
$GCC $GCCOPTS -S MP+src-LDRSBX.c && awk -f show.awk MP+src-LDRSBX.s > MP+src-LDRSBX.t && /bin/rm MP+src-LDRSBX.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDRSHX.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDRSHX.c
$GCC $GCCOPTS -S MP+src-LDRSHX.c && awk -f show.awk MP+src-LDRSHX.s > MP+src-LDRSHX.t && /bin/rm MP+src-LDRSHX.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDRSWX.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDRSWX.c
$GCC $GCCOPTS -S MP+src-LDRSWX.c && awk -f show.awk MP+src-LDRSWX.s > MP+src-LDRSWX.t && /bin/rm MP+src-LDRSWX.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDRW.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDRW.c
$GCC $GCCOPTS -S MP+src-LDRW.c && awk -f show.awk MP+src-LDRW.s > MP+src-LDRW.t && /bin/rm MP+src-LDRW.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDRX-post.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDRX-post.c
$GCC $GCCOPTS -S MP+src-LDRX-post.c && awk -f show.awk MP+src-LDRX-post.s > MP+src-LDRX-post.t && /bin/rm MP+src-LDRX-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDRX-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDRX-pre.c
$GCC $GCCOPTS -S MP+src-LDRX-pre.c && awk -f show.awk MP+src-LDRX-pre.s > MP+src-LDRX-pre.t && /bin/rm MP+src-LDRX-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDRX-reg.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDRX-reg.c
$GCC $GCCOPTS -S MP+src-LDRX-reg.c && awk -f show.awk MP+src-LDRX-reg.s > MP+src-LDRX-reg.t && /bin/rm MP+src-LDRX-reg.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDSETX.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDSETX.c
$GCC $GCCOPTS -S MP+src-LDSETX.c && awk -f show.awk MP+src-LDSETX.s > MP+src-LDSETX.t && /bin/rm MP+src-LDSETX.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDSMAXX.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDSMAXX.c
$GCC $GCCOPTS -S MP+src-LDSMAXX.c && awk -f show.awk MP+src-LDSMAXX.s > MP+src-LDSMAXX.t && /bin/rm MP+src-LDSMAXX.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDUMINX.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDUMINX.c
$GCC $GCCOPTS -S MP+src-LDUMINX.c && awk -f show.awk MP+src-LDUMINX.s > MP+src-LDUMINX.t && /bin/rm MP+src-LDUMINX.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDURX.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDURX.c
$GCC $GCCOPTS -S MP+src-LDURX.c && awk -f show.awk MP+src-LDURX.s > MP+src-LDURX.t && /bin/rm MP+src-LDURX.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDXPX-dst1.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDXPX-dst1.c
$GCC $GCCOPTS -S MP+src-LDXPX-dst1.c && awk -f show.awk MP+src-LDXPX-dst1.s > MP+src-LDXPX-dst1.t && /bin/rm MP+src-LDXPX-dst1.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDXPX-dst2.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDXPX-dst2.c
$GCC $GCCOPTS -S MP+src-LDXPX-dst2.c && awk -f show.awk MP+src-LDXPX-dst2.s > MP+src-LDXPX-dst2.t && /bin/rm MP+src-LDXPX-dst2.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDXRBW.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDXRBW.c
$GCC $GCCOPTS -S MP+src-LDXRBW.c && awk -f show.awk MP+src-LDXRBW.s > MP+src-LDXRBW.t && /bin/rm MP+src-LDXRBW.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDXRW.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDXRW.c
$GCC $GCCOPTS -S MP+src-LDXRW.c && awk -f show.awk MP+src-LDXRW.s > MP+src-LDXRW.t && /bin/rm MP+src-LDXRW.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-LDXRX.exe affinity.o outs.o utils.o litmus_rand.o MP+src-LDXRX.c
$GCC $GCCOPTS -S MP+src-LDXRX.c && awk -f show.awk MP+src-LDXRX.s > MP+src-LDXRX.t && /bin/rm MP+src-LDXRX.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-SWPBW.exe affinity.o outs.o utils.o litmus_rand.o MP+src-SWPBW.c
$GCC $GCCOPTS -S MP+src-SWPBW.c && awk -f show.awk MP+src-SWPBW.s > MP+src-SWPBW.t && /bin/rm MP+src-SWPBW.s
$GCC $GCCOPTS $LINKOPTS -o MP+src-SWPX.exe affinity.o outs.o utils.o litmus_rand.o MP+src-SWPX.c
$GCC $GCCOPTS -S MP+src-SWPX.c && awk -f show.awk MP+src-SWPX.s > MP+src-SWPX.t && /bin/rm MP+src-SWPX.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-addr-LDP-post.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-addr-LDP-post.c
$GCC $GCCOPTS -S MP+wb-addr-LDP-post.c && awk -f show.awk MP+wb-addr-LDP-post.s > MP+wb-addr-LDP-post.t && /bin/rm MP+wb-addr-LDP-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-addr-LDP-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-addr-LDP-pre.c
$GCC $GCCOPTS -S MP+wb-addr-LDP-pre.c && awk -f show.awk MP+wb-addr-LDP-pre.s > MP+wb-addr-LDP-pre.t && /bin/rm MP+wb-addr-LDP-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-addr-LDR-post.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-addr-LDR-post.c
$GCC $GCCOPTS -S MP+wb-addr-LDR-post.c && awk -f show.awk MP+wb-addr-LDR-post.s > MP+wb-addr-LDR-post.t && /bin/rm MP+wb-addr-LDR-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-addr-LDR-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-addr-LDR-pre.c
$GCC $GCCOPTS -S MP+wb-addr-LDR-pre.c && awk -f show.awk MP+wb-addr-LDR-pre.s > MP+wb-addr-LDR-pre.t && /bin/rm MP+wb-addr-LDR-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-addr-STP-post.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-addr-STP-post.c
$GCC $GCCOPTS -S MP+wb-addr-STP-post.c && awk -f show.awk MP+wb-addr-STP-post.s > MP+wb-addr-STP-post.t && /bin/rm MP+wb-addr-STP-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-addr-STP-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-addr-STP-pre.c
$GCC $GCCOPTS -S MP+wb-addr-STP-pre.c && awk -f show.awk MP+wb-addr-STP-pre.s > MP+wb-addr-STP-pre.t && /bin/rm MP+wb-addr-STP-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-addr-STR-post.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-addr-STR-post.c
$GCC $GCCOPTS -S MP+wb-addr-STR-post.c && awk -f show.awk MP+wb-addr-STR-post.s > MP+wb-addr-STR-post.t && /bin/rm MP+wb-addr-STR-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-addr-STR-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-addr-STR-pre.c
$GCC $GCCOPTS -S MP+wb-addr-STR-pre.c && awk -f show.awk MP+wb-addr-STR-pre.s > MP+wb-addr-STR-pre.t && /bin/rm MP+wb-addr-STR-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-data-STPW-post.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-data-STPW-post.c
$GCC $GCCOPTS -S MP+wb-data-STPW-post.c && awk -f show.awk MP+wb-data-STPW-post.s > MP+wb-data-STPW-post.t && /bin/rm MP+wb-data-STPW-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-data-STPW-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-data-STPW-pre.c
$GCC $GCCOPTS -S MP+wb-data-STPW-pre.c && awk -f show.awk MP+wb-data-STPW-pre.s > MP+wb-data-STPW-pre.t && /bin/rm MP+wb-data-STPW-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-data-STPX-post.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-data-STPX-post.c
$GCC $GCCOPTS -S MP+wb-data-STPX-post.c && awk -f show.awk MP+wb-data-STPX-post.s > MP+wb-data-STPX-post.t && /bin/rm MP+wb-data-STPX-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-data-STPX-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-data-STPX-pre.c
$GCC $GCCOPTS -S MP+wb-data-STPX-pre.c && awk -f show.awk MP+wb-data-STPX-pre.s > MP+wb-data-STPX-pre.t && /bin/rm MP+wb-data-STPX-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-data-STRBW-post.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-data-STRBW-post.c
$GCC $GCCOPTS -S MP+wb-data-STRBW-post.c && awk -f show.awk MP+wb-data-STRBW-post.s > MP+wb-data-STRBW-post.t && /bin/rm MP+wb-data-STRBW-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-data-STRBW-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-data-STRBW-pre.c
$GCC $GCCOPTS -S MP+wb-data-STRBW-pre.c && awk -f show.awk MP+wb-data-STRBW-pre.s > MP+wb-data-STRBW-pre.t && /bin/rm MP+wb-data-STRBW-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-data-STRHW-post.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-data-STRHW-post.c
$GCC $GCCOPTS -S MP+wb-data-STRHW-post.c && awk -f show.awk MP+wb-data-STRHW-post.s > MP+wb-data-STRHW-post.t && /bin/rm MP+wb-data-STRHW-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-data-STRHW-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-data-STRHW-pre.c
$GCC $GCCOPTS -S MP+wb-data-STRHW-pre.c && awk -f show.awk MP+wb-data-STRHW-pre.s > MP+wb-data-STRHW-pre.t && /bin/rm MP+wb-data-STRHW-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-data-STRW-post.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-data-STRW-post.c
$GCC $GCCOPTS -S MP+wb-data-STRW-post.c && awk -f show.awk MP+wb-data-STRW-post.s > MP+wb-data-STRW-post.t && /bin/rm MP+wb-data-STRW-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-data-STRW-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-data-STRW-pre.c
$GCC $GCCOPTS -S MP+wb-data-STRW-pre.c && awk -f show.awk MP+wb-data-STRW-pre.s > MP+wb-data-STRW-pre.t && /bin/rm MP+wb-data-STRW-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-data-STRX-post.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-data-STRX-post.c
$GCC $GCCOPTS -S MP+wb-data-STRX-post.c && awk -f show.awk MP+wb-data-STRX-post.s > MP+wb-data-STRX-post.t && /bin/rm MP+wb-data-STRX-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-data-STRX-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-data-STRX-pre.c
$GCC $GCCOPTS -S MP+wb-data-STRX-pre.c && awk -f show.awk MP+wb-data-STRX-pre.s > MP+wb-data-STRX-pre.t && /bin/rm MP+wb-data-STRX-pre.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-ldval-LDPX-post.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-ldval-LDPX-post.c
$GCC $GCCOPTS -S MP+wb-ldval-LDPX-post.c && awk -f show.awk MP+wb-ldval-LDPX-post.s > MP+wb-ldval-LDPX-post.t && /bin/rm MP+wb-ldval-LDPX-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-ldval-LDRBW-post.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-ldval-LDRBW-post.c
$GCC $GCCOPTS -S MP+wb-ldval-LDRBW-post.c && awk -f show.awk MP+wb-ldval-LDRBW-post.s > MP+wb-ldval-LDRBW-post.t && /bin/rm MP+wb-ldval-LDRBW-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-ldval-LDRSWX-post.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-ldval-LDRSWX-post.c
$GCC $GCCOPTS -S MP+wb-ldval-LDRSWX-post.c && awk -f show.awk MP+wb-ldval-LDRSWX-post.s > MP+wb-ldval-LDRSWX-post.t && /bin/rm MP+wb-ldval-LDRSWX-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-ldval-LDRX-post.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-ldval-LDRX-post.c
$GCC $GCCOPTS -S MP+wb-ldval-LDRX-post.c && awk -f show.awk MP+wb-ldval-LDRX-post.s > MP+wb-ldval-LDRX-post.t && /bin/rm MP+wb-ldval-LDRX-post.s
$GCC $GCCOPTS $LINKOPTS -o MP+wb-ldval-LDRX-pre.exe affinity.o outs.o utils.o litmus_rand.o MP+wb-ldval-LDRX-pre.c
$GCC $GCCOPTS -S MP+wb-ldval-LDRX-pre.c && awk -f show.awk MP+wb-ldval-LDRX-pre.s > MP+wb-ldval-LDRX-pre.t && /bin/rm MP+wb-ldval-LDRX-pre.s
