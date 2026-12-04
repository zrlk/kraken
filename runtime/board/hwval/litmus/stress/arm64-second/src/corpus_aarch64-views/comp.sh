#!/bin/sh
GCC=gcc
GCCOPTS="-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread"
LINKOPTS=""
/bin/rm -f *.exe *.s
$GCC $GCCOPTS -O2 -c affinity.c
$GCC $GCCOPTS -O2 -c outs.c
$GCC $GCCOPTS -O2 -c utils.c
$GCC $GCCOPTS -O2 -c litmus_rand.c
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.st+dsb.st.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.st+dsb.st.c
$GCC $GCCOPTS -S 2+2W+dmb.st+dsb.st.c && awk -f show.awk 2+2W+dmb.st+dsb.st.s > 2+2W+dmb.st+dsb.st.t && /bin/rm 2+2W+dmb.st+dsb.st.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.st+po.c
$GCC $GCCOPTS -S 2+2W+dmb.st+po.c && awk -f show.awk 2+2W+dmb.st+po.s > 2+2W+dmb.st+po.t && /bin/rm 2+2W+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dmb.sts.c
$GCC $GCCOPTS -S 2+2W+dmb.sts.c && awk -f show.awk 2+2W+dmb.sts.s > 2+2W+dmb.sts.t && /bin/rm 2+2W+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.st+po.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.st+po.c
$GCC $GCCOPTS -S 2+2W+dsb.st+po.c && awk -f show.awk 2+2W+dsb.st+po.s > 2+2W+dsb.st+po.t && /bin/rm 2+2W+dsb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o 2+2W+dsb.sts.exe affinity.o outs.o utils.o litmus_rand.o 2+2W+dsb.sts.c
$GCC $GCCOPTS -S 2+2W+dsb.sts.c && awk -f show.awk 2+2W+dsb.sts.s > 2+2W+dsb.sts.t && /bin/rm 2+2W+dsb.sts.s
$GCC $GCCOPTS $LINKOPTS -o DSBST-leak.exe affinity.o outs.o utils.o litmus_rand.o DSBST-leak.c
$GCC $GCCOPTS -S DSBST-leak.c && awk -f show.awk DSBST-leak.s > DSBST-leak.t && /bin/rm DSBST-leak.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+dmb.st+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+dmb.st+addr.c
$GCC $GCCOPTS -S ISA2+dmb.st+dmb.st+addr.c && awk -f show.awk ISA2+dmb.st+dmb.st+addr.s > ISA2+dmb.st+dmb.st+addr.t && /bin/rm ISA2+dmb.st+dmb.st+addr.s
$GCC $GCCOPTS $LINKOPTS -o ISA2+dmb.st+dsb.st+addr.exe affinity.o outs.o utils.o litmus_rand.o ISA2+dmb.st+dsb.st+addr.c
$GCC $GCCOPTS -S ISA2+dmb.st+dsb.st+addr.c && awk -f show.awk ISA2+dmb.st+dsb.st+addr.s > ISA2+dmb.st+dsb.st+addr.t && /bin/rm ISA2+dmb.st+dsb.st+addr.s
$GCC $GCCOPTS $LINKOPTS -o LB+datapair00.exe affinity.o outs.o utils.o litmus_rand.o LB+datapair00.c
$GCC $GCCOPTS -S LB+datapair00.c && awk -f show.awk LB+datapair00.s > LB+datapair00.t && /bin/rm LB+datapair00.s
$GCC $GCCOPTS $LINKOPTS -o LB+datapair01+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o LB+datapair01+dmb.ld.c
$GCC $GCCOPTS -S LB+datapair01+dmb.ld.c && awk -f show.awk LB+datapair01+dmb.ld.s > LB+datapair01+dmb.ld.t && /bin/rm LB+datapair01+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o LB+datapair01-post.exe affinity.o outs.o utils.o litmus_rand.o LB+datapair01-post.c
$GCC $GCCOPTS -S LB+datapair01-post.c && awk -f show.awk LB+datapair01-post.s > LB+datapair01-post.t && /bin/rm LB+datapair01-post.s
$GCC $GCCOPTS $LINKOPTS -o LB+datapair01.exe affinity.o outs.o utils.o litmus_rand.o LB+datapair01.c
$GCC $GCCOPTS -S LB+datapair01.c && awk -f show.awk LB+datapair01.s > LB+datapair01.t && /bin/rm LB+datapair01.s
$GCC $GCCOPTS $LINKOPTS -o LB+datapair10-post.exe affinity.o outs.o utils.o litmus_rand.o LB+datapair10-post.c
$GCC $GCCOPTS -S LB+datapair10-post.c && awk -f show.awk LB+datapair10-post.s > LB+datapair10-post.t && /bin/rm LB+datapair10-post.s
$GCC $GCCOPTS $LINKOPTS -o LB+datapair10.exe affinity.o outs.o utils.o litmus_rand.o LB+datapair10.c
$GCC $GCCOPTS -S LB+datapair10.c && awk -f show.awk LB+datapair10.s > LB+datapair10.t && /bin/rm LB+datapair10.s
$GCC $GCCOPTS $LINKOPTS -o LB+datapair11.exe affinity.o outs.o utils.o litmus_rand.o LB+datapair11.c
$GCC $GCCOPTS -S LB+datapair11.c && awk -f show.awk LB+datapair11.s > LB+datapair11.t && /bin/rm LB+datapair11.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.ld+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.ld+dmb.st.c
$GCC $GCCOPTS -S LB+dmb.ld+dmb.st.c && awk -f show.awk LB+dmb.ld+dmb.st.s > LB+dmb.ld+dmb.st.t && /bin/rm LB+dmb.ld+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.ld+dsb.st.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.ld+dsb.st.c
$GCC $GCCOPTS -S LB+dmb.ld+dsb.st.c && awk -f show.awk LB+dmb.ld+dsb.st.s > LB+dmb.ld+dsb.st.t && /bin/rm LB+dmb.ld+dsb.st.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.st+addr.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.st+addr.c
$GCC $GCCOPTS -S LB+dmb.st+addr.c && awk -f show.awk LB+dmb.st+addr.s > LB+dmb.st+addr.t && /bin/rm LB+dmb.st+addr.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.st+ctrl.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.st+ctrl.c
$GCC $GCCOPTS -S LB+dmb.st+ctrl.c && awk -f show.awk LB+dmb.st+ctrl.s > LB+dmb.st+ctrl.t && /bin/rm LB+dmb.st+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.st+data.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.st+data.c
$GCC $GCCOPTS -S LB+dmb.st+data.c && awk -f show.awk LB+dmb.st+data.s > LB+dmb.st+data.t && /bin/rm LB+dmb.st+data.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.st+dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.st+dsb.ld.c
$GCC $GCCOPTS -S LB+dmb.st+dsb.ld.c && awk -f show.awk LB+dmb.st+dsb.ld.s > LB+dmb.st+dsb.ld.t && /bin/rm LB+dmb.st+dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.st+dsb.st.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.st+dsb.st.c
$GCC $GCCOPTS -S LB+dmb.st+dsb.st.c && awk -f show.awk LB+dmb.st+dsb.st.s > LB+dmb.st+dsb.st.t && /bin/rm LB+dmb.st+dsb.st.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.st+po.c
$GCC $GCCOPTS -S LB+dmb.st+po.c && awk -f show.awk LB+dmb.st+po.s > LB+dmb.st+po.t && /bin/rm LB+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.st+popl.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.st+popl.c
$GCC $GCCOPTS -S LB+dmb.st+popl.c && awk -f show.awk LB+dmb.st+popl.s > LB+dmb.st+popl.t && /bin/rm LB+dmb.st+popl.s
$GCC $GCCOPTS $LINKOPTS -o LB+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o LB+dmb.sts.c
$GCC $GCCOPTS -S LB+dmb.sts.c && awk -f show.awk LB+dmb.sts.s > LB+dmb.sts.t && /bin/rm LB+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o LB+dsb.ld+dsb.st.exe affinity.o outs.o utils.o litmus_rand.o LB+dsb.ld+dsb.st.c
$GCC $GCCOPTS -S LB+dsb.ld+dsb.st.c && awk -f show.awk LB+dsb.ld+dsb.st.s > LB+dsb.ld+dsb.st.t && /bin/rm LB+dsb.ld+dsb.st.s
$GCC $GCCOPTS $LINKOPTS -o LB+dsb.st+addr.exe affinity.o outs.o utils.o litmus_rand.o LB+dsb.st+addr.c
$GCC $GCCOPTS -S LB+dsb.st+addr.c && awk -f show.awk LB+dsb.st+addr.s > LB+dsb.st+addr.t && /bin/rm LB+dsb.st+addr.s
$GCC $GCCOPTS $LINKOPTS -o LB+dsb.st+ctrl.exe affinity.o outs.o utils.o litmus_rand.o LB+dsb.st+ctrl.c
$GCC $GCCOPTS -S LB+dsb.st+ctrl.c && awk -f show.awk LB+dsb.st+ctrl.s > LB+dsb.st+ctrl.t && /bin/rm LB+dsb.st+ctrl.s
$GCC $GCCOPTS $LINKOPTS -o LB+dsb.st+data.exe affinity.o outs.o utils.o litmus_rand.o LB+dsb.st+data.c
$GCC $GCCOPTS -S LB+dsb.st+data.c && awk -f show.awk LB+dsb.st+data.s > LB+dsb.st+data.t && /bin/rm LB+dsb.st+data.s
$GCC $GCCOPTS $LINKOPTS -o LB+dsb.st+po.exe affinity.o outs.o utils.o litmus_rand.o LB+dsb.st+po.c
$GCC $GCCOPTS -S LB+dsb.st+po.c && awk -f show.awk LB+dsb.st+po.s > LB+dsb.st+po.t && /bin/rm LB+dsb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o LB+dsb.st+popl.exe affinity.o outs.o utils.o litmus_rand.o LB+dsb.st+popl.c
$GCC $GCCOPTS -S LB+dsb.st+popl.c && awk -f show.awk LB+dsb.st+popl.s > LB+dsb.st+popl.t && /bin/rm LB+dsb.st+popl.s
$GCC $GCCOPTS $LINKOPTS -o LB+dsb.sts.exe affinity.o outs.o utils.o litmus_rand.o LB+dsb.sts.c
$GCC $GCCOPTS -S LB+dsb.sts.c && awk -f show.awk LB+dsb.sts.s > LB+dsb.sts.t && /bin/rm LB+dsb.sts.s
$GCC $GCCOPTS $LINKOPTS -o LB+pair-tworeads0.exe affinity.o outs.o utils.o litmus_rand.o LB+pair-tworeads0.c
$GCC $GCCOPTS -S LB+pair-tworeads0.c && awk -f show.awk LB+pair-tworeads0.s > LB+pair-tworeads0.t && /bin/rm LB+pair-tworeads0.s
$GCC $GCCOPTS $LINKOPTS -o LB+pair-tworeads1.exe affinity.o outs.o utils.o litmus_rand.o LB+pair-tworeads1.c
$GCC $GCCOPTS -S LB+pair-tworeads1.c && awk -f show.awk LB+pair-tworeads1.s > LB+pair-tworeads1.t && /bin/rm LB+pair-tworeads1.s
$GCC $GCCOPTS $LINKOPTS -o LB+stadd-dmb.ld+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o LB+stadd-dmb.ld+dmb.sy.c
$GCC $GCCOPTS -S LB+stadd-dmb.ld+dmb.sy.c && awk -f show.awk LB+stadd-dmb.ld+dmb.sy.s > LB+stadd-dmb.ld+dmb.sy.t && /bin/rm LB+stadd-dmb.ld+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb+addr-CAS-rfi-LDAPR-addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb+addr-CAS-rfi-LDAPR-addr.c
$GCC $GCCOPTS -S MP+dmb+addr-CAS-rfi-LDAPR-addr.c && awk -f show.awk MP+dmb+addr-CAS-rfi-LDAPR-addr.s > MP+dmb+addr-CAS-rfi-LDAPR-addr.t && /bin/rm MP+dmb+addr-CAS-rfi-LDAPR-addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb+addr-CAS-rfi-LDAR-addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb+addr-CAS-rfi-LDAR-addr.c
$GCC $GCCOPTS -S MP+dmb+addr-CAS-rfi-LDAR-addr.c && awk -f show.awk MP+dmb+addr-CAS-rfi-LDAR-addr.s > MP+dmb+addr-CAS-rfi-LDAR-addr.t && /bin/rm MP+dmb+addr-CAS-rfi-LDAR-addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb+addr-CAS-rfi-LDR-addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb+addr-CAS-rfi-LDR-addr.c
$GCC $GCCOPTS -S MP+dmb+addr-CAS-rfi-LDR-addr.c && awk -f show.awk MP+dmb+addr-CAS-rfi-LDR-addr.s > MP+dmb+addr-CAS-rfi-LDR-addr.t && /bin/rm MP+dmb+addr-CAS-rfi-LDR-addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb+addr-XCL-rfi-LDAPR-addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb+addr-XCL-rfi-LDAPR-addr.c
$GCC $GCCOPTS -S MP+dmb+addr-XCL-rfi-LDAPR-addr.c && awk -f show.awk MP+dmb+addr-XCL-rfi-LDAPR-addr.s > MP+dmb+addr-XCL-rfi-LDAPR-addr.t && /bin/rm MP+dmb+addr-XCL-rfi-LDAPR-addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb+addr-XCL-rfi-LDAR-addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb+addr-XCL-rfi-LDAR-addr.c
$GCC $GCCOPTS -S MP+dmb+addr-XCL-rfi-LDAR-addr.c && awk -f show.awk MP+dmb+addr-XCL-rfi-LDAR-addr.s > MP+dmb+addr-XCL-rfi-LDAR-addr.t && /bin/rm MP+dmb+addr-XCL-rfi-LDAR-addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb+addr-XCL-rfi-LDR-addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb+addr-XCL-rfi-LDR-addr.c
$GCC $GCCOPTS -S MP+dmb+addr-XCL-rfi-LDR-addr.c && awk -f show.awk MP+dmb+addr-XCL-rfi-LDR-addr.s > MP+dmb+addr-XCL-rfi-LDR-addr.t && /bin/rm MP+dmb+addr-XCL-rfi-LDR-addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+addr-ldp.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+addr-ldp.c
$GCC $GCCOPTS -S MP+dmb.st+addr-ldp.c && awk -f show.awk MP+dmb.st+addr-ldp.s > MP+dmb.st+addr-ldp.t && /bin/rm MP+dmb.st+addr-ldp.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+addr.c
$GCC $GCCOPTS -S MP+dmb.st+addr.c && awk -f show.awk MP+dmb.st+addr.s > MP+dmb.st+addr.t && /bin/rm MP+dmb.st+addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+dmb.ld.c
$GCC $GCCOPTS -S MP+dmb.st+dmb.ld.c && awk -f show.awk MP+dmb.st+dmb.ld.s > MP+dmb.st+dmb.ld.t && /bin/rm MP+dmb.st+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+dsb.ld.c
$GCC $GCCOPTS -S MP+dmb.st+dsb.ld.c && awk -f show.awk MP+dmb.st+dsb.ld.s > MP+dmb.st+dsb.ld.t && /bin/rm MP+dmb.st+dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+dsb.st.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+dsb.st.c
$GCC $GCCOPTS -S MP+dmb.st+dsb.st.c && awk -f show.awk MP+dmb.st+dsb.st.s > MP+dmb.st+dsb.st.t && /bin/rm MP+dmb.st+dsb.st.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+po.c
$GCC $GCCOPTS -S MP+dmb.st+po.c && awk -f show.awk MP+dmb.st+po.s > MP+dmb.st+po.t && /bin/rm MP+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+stp-wb.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+stp-wb.c
$GCC $GCCOPTS -S MP+dmb.st+stp-wb.c && awk -f show.awk MP+dmb.st+stp-wb.s > MP+dmb.st+stp-wb.t && /bin/rm MP+dmb.st+stp-wb.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.st+wb.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.st+wb.c
$GCC $GCCOPTS -S MP+dmb.st+wb.c && awk -f show.awk MP+dmb.st+wb.s > MP+dmb.st+wb.t && /bin/rm MP+dmb.st+wb.s
$GCC $GCCOPTS $LINKOPTS -o MP+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o MP+dmb.sts.c
$GCC $GCCOPTS -S MP+dmb.sts.c && awk -f show.awk MP+dmb.sts.s > MP+dmb.sts.t && /bin/rm MP+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.st+addr.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.st+addr.c
$GCC $GCCOPTS -S MP+dsb.st+addr.c && awk -f show.awk MP+dsb.st+addr.s > MP+dsb.st+addr.t && /bin/rm MP+dsb.st+addr.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.st+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.st+dmb.ld.c
$GCC $GCCOPTS -S MP+dsb.st+dmb.ld.c && awk -f show.awk MP+dsb.st+dmb.ld.s > MP+dsb.st+dmb.ld.t && /bin/rm MP+dsb.st+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.st+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.st+dmb.st.c
$GCC $GCCOPTS -S MP+dsb.st+dmb.st.c && awk -f show.awk MP+dsb.st+dmb.st.s > MP+dsb.st+dmb.st.t && /bin/rm MP+dsb.st+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.st+dsb.ld.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.st+dsb.ld.c
$GCC $GCCOPTS -S MP+dsb.st+dsb.ld.c && awk -f show.awk MP+dsb.st+dsb.ld.s > MP+dsb.st+dsb.ld.t && /bin/rm MP+dsb.st+dsb.ld.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.st+po.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.st+po.c
$GCC $GCCOPTS -S MP+dsb.st+po.c && awk -f show.awk MP+dsb.st+po.s > MP+dsb.st+po.t && /bin/rm MP+dsb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o MP+dsb.sts.exe affinity.o outs.o utils.o litmus_rand.o MP+dsb.sts.c
$GCC $GCCOPTS -S MP+dsb.sts.c && awk -f show.awk MP+dsb.sts.s > MP+dsb.sts.t && /bin/rm MP+dsb.sts.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+dmb.sy.c
$GCC $GCCOPTS -S R+dmb.st+dmb.sy.c && awk -f show.awk R+dmb.st+dmb.sy.s > R+dmb.st+dmb.sy.t && /bin/rm R+dmb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+dsb.st.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+dsb.st.c
$GCC $GCCOPTS -S R+dmb.st+dsb.st.c && awk -f show.awk R+dmb.st+dsb.st.s > R+dmb.st+dsb.st.t && /bin/rm R+dmb.st+dsb.st.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.st+po.c
$GCC $GCCOPTS -S R+dmb.st+po.c && awk -f show.awk R+dmb.st+po.s > R+dmb.st+po.t && /bin/rm R+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o R+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o R+dmb.sts.c
$GCC $GCCOPTS -S R+dmb.sts.c && awk -f show.awk R+dmb.sts.s > R+dmb.sts.t && /bin/rm R+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.st+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.st+dmb.st.c
$GCC $GCCOPTS -S R+dsb.st+dmb.st.c && awk -f show.awk R+dsb.st+dmb.st.s > R+dsb.st+dmb.st.t && /bin/rm R+dsb.st+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.st+dmb.sy.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.st+dmb.sy.c
$GCC $GCCOPTS -S R+dsb.st+dmb.sy.c && awk -f show.awk R+dsb.st+dmb.sy.s > R+dsb.st+dmb.sy.t && /bin/rm R+dsb.st+dmb.sy.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.st+po.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.st+po.c
$GCC $GCCOPTS -S R+dsb.st+po.c && awk -f show.awk R+dsb.st+po.s > R+dsb.st+po.t && /bin/rm R+dsb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o R+dsb.sts.exe affinity.o outs.o utils.o litmus_rand.o R+dsb.sts.c
$GCC $GCCOPTS -S R+dsb.sts.c && awk -f show.awk R+dsb.sts.s > R+dsb.sts.t && /bin/rm R+dsb.sts.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+data.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+data.c
$GCC $GCCOPTS -S S+dmb.st+data.c && awk -f show.awk S+dmb.st+data.s > S+dmb.st+data.t && /bin/rm S+dmb.st+data.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+dsb.st.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+dsb.st.c
$GCC $GCCOPTS -S S+dmb.st+dsb.st.c && awk -f show.awk S+dmb.st+dsb.st.s > S+dmb.st+dsb.st.t && /bin/rm S+dmb.st+dsb.st.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.st+po.c
$GCC $GCCOPTS -S S+dmb.st+po.c && awk -f show.awk S+dmb.st+po.s > S+dmb.st+po.t && /bin/rm S+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o S+dmb.sts.exe affinity.o outs.o utils.o litmus_rand.o S+dmb.sts.c
$GCC $GCCOPTS -S S+dmb.sts.c && awk -f show.awk S+dmb.sts.s > S+dmb.sts.t && /bin/rm S+dmb.sts.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.st+data.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.st+data.c
$GCC $GCCOPTS -S S+dsb.st+data.c && awk -f show.awk S+dsb.st+data.s > S+dsb.st+data.t && /bin/rm S+dsb.st+data.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.st+dmb.st.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.st+dmb.st.c
$GCC $GCCOPTS -S S+dsb.st+dmb.st.c && awk -f show.awk S+dsb.st+dmb.st.s > S+dsb.st+dmb.st.t && /bin/rm S+dsb.st+dmb.st.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.st+po.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.st+po.c
$GCC $GCCOPTS -S S+dsb.st+po.c && awk -f show.awk S+dsb.st+po.s > S+dsb.st+po.t && /bin/rm S+dsb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o S+dsb.sts.exe affinity.o outs.o utils.o litmus_rand.o S+dsb.sts.c
$GCC $GCCOPTS -S S+dsb.sts.c && awk -f show.awk S+dsb.sts.s > S+dsb.sts.t && /bin/rm S+dsb.sts.s
$GCC $GCCOPTS $LINKOPTS -o SB+CAS-rfi-LDAPR-addr.exe affinity.o outs.o utils.o litmus_rand.o SB+CAS-rfi-LDAPR-addr.c
$GCC $GCCOPTS -S SB+CAS-rfi-LDAPR-addr.c && awk -f show.awk SB+CAS-rfi-LDAPR-addr.s > SB+CAS-rfi-LDAPR-addr.t && /bin/rm SB+CAS-rfi-LDAPR-addr.s
$GCC $GCCOPTS $LINKOPTS -o SB+CAS-rfi-LDAR-addr.exe affinity.o outs.o utils.o litmus_rand.o SB+CAS-rfi-LDAR-addr.c
$GCC $GCCOPTS -S SB+CAS-rfi-LDAR-addr.c && awk -f show.awk SB+CAS-rfi-LDAR-addr.s > SB+CAS-rfi-LDAR-addr.t && /bin/rm SB+CAS-rfi-LDAR-addr.s
$GCC $GCCOPTS $LINKOPTS -o SB+CAS-rfi-LDR-addr.exe affinity.o outs.o utils.o litmus_rand.o SB+CAS-rfi-LDR-addr.c
$GCC $GCCOPTS -S SB+CAS-rfi-LDR-addr.c && awk -f show.awk SB+CAS-rfi-LDR-addr.s > SB+CAS-rfi-LDR-addr.t && /bin/rm SB+CAS-rfi-LDR-addr.s
$GCC $GCCOPTS $LINKOPTS -o SB+CASA-rfi-LDAPR-addr.exe affinity.o outs.o utils.o litmus_rand.o SB+CASA-rfi-LDAPR-addr.c
$GCC $GCCOPTS -S SB+CASA-rfi-LDAPR-addr.c && awk -f show.awk SB+CASA-rfi-LDAPR-addr.s > SB+CASA-rfi-LDAPR-addr.t && /bin/rm SB+CASA-rfi-LDAPR-addr.s
$GCC $GCCOPTS $LINKOPTS -o SB+CASA-rfi-LDAR-addr.exe affinity.o outs.o utils.o litmus_rand.o SB+CASA-rfi-LDAR-addr.c
$GCC $GCCOPTS -S SB+CASA-rfi-LDAR-addr.c && awk -f show.awk SB+CASA-rfi-LDAR-addr.s > SB+CASA-rfi-LDAR-addr.t && /bin/rm SB+CASA-rfi-LDAR-addr.s
$GCC $GCCOPTS $LINKOPTS -o SB+CASA-rfi-LDR-addr.exe affinity.o outs.o utils.o litmus_rand.o SB+CASA-rfi-LDR-addr.c
$GCC $GCCOPTS -S SB+CASA-rfi-LDR-addr.c && awk -f show.awk SB+CASA-rfi-LDR-addr.s > SB+CASA-rfi-LDR-addr.t && /bin/rm SB+CASA-rfi-LDR-addr.s
$GCC $GCCOPTS $LINKOPTS -o SB+CASAL-rfi-LDAPR-addr.exe affinity.o outs.o utils.o litmus_rand.o SB+CASAL-rfi-LDAPR-addr.c
$GCC $GCCOPTS -S SB+CASAL-rfi-LDAPR-addr.c && awk -f show.awk SB+CASAL-rfi-LDAPR-addr.s > SB+CASAL-rfi-LDAPR-addr.t && /bin/rm SB+CASAL-rfi-LDAPR-addr.s
$GCC $GCCOPTS $LINKOPTS -o SB+CASAL-rfi-LDAR-addr.exe affinity.o outs.o utils.o litmus_rand.o SB+CASAL-rfi-LDAR-addr.c
$GCC $GCCOPTS -S SB+CASAL-rfi-LDAR-addr.c && awk -f show.awk SB+CASAL-rfi-LDAR-addr.s > SB+CASAL-rfi-LDAR-addr.t && /bin/rm SB+CASAL-rfi-LDAR-addr.s
$GCC $GCCOPTS $LINKOPTS -o SB+CASAL-rfi-LDR-addr.exe affinity.o outs.o utils.o litmus_rand.o SB+CASAL-rfi-LDR-addr.c
$GCC $GCCOPTS -S SB+CASAL-rfi-LDR-addr.c && awk -f show.awk SB+CASAL-rfi-LDR-addr.s > SB+CASAL-rfi-LDR-addr.t && /bin/rm SB+CASAL-rfi-LDR-addr.s
$GCC $GCCOPTS $LINKOPTS -o SB+CASL-rfi-LDAPR-addr.exe affinity.o outs.o utils.o litmus_rand.o SB+CASL-rfi-LDAPR-addr.c
$GCC $GCCOPTS -S SB+CASL-rfi-LDAPR-addr.c && awk -f show.awk SB+CASL-rfi-LDAPR-addr.s > SB+CASL-rfi-LDAPR-addr.t && /bin/rm SB+CASL-rfi-LDAPR-addr.s
$GCC $GCCOPTS $LINKOPTS -o SB+CASL-rfi-LDAR-addr.exe affinity.o outs.o utils.o litmus_rand.o SB+CASL-rfi-LDAR-addr.c
$GCC $GCCOPTS -S SB+CASL-rfi-LDAR-addr.c && awk -f show.awk SB+CASL-rfi-LDAR-addr.s > SB+CASL-rfi-LDAR-addr.t && /bin/rm SB+CASL-rfi-LDAR-addr.s
$GCC $GCCOPTS $LINKOPTS -o SB+CASL-rfi-LDR-addr.exe affinity.o outs.o utils.o litmus_rand.o SB+CASL-rfi-LDR-addr.c
$GCC $GCCOPTS -S SB+CASL-rfi-LDR-addr.c && awk -f show.awk SB+CASL-rfi-LDR-addr.s > SB+CASL-rfi-LDR-addr.t && /bin/rm SB+CASL-rfi-LDR-addr.s
$GCC $GCCOPTS $LINKOPTS -o SB+XCL-rfi-LDAPR-addr.exe affinity.o outs.o utils.o litmus_rand.o SB+XCL-rfi-LDAPR-addr.c
$GCC $GCCOPTS -S SB+XCL-rfi-LDAPR-addr.c && awk -f show.awk SB+XCL-rfi-LDAPR-addr.s > SB+XCL-rfi-LDAPR-addr.t && /bin/rm SB+XCL-rfi-LDAPR-addr.s
$GCC $GCCOPTS $LINKOPTS -o SB+XCL-rfi-LDAR-addr.exe affinity.o outs.o utils.o litmus_rand.o SB+XCL-rfi-LDAR-addr.c
$GCC $GCCOPTS -S SB+XCL-rfi-LDAR-addr.c && awk -f show.awk SB+XCL-rfi-LDAR-addr.s > SB+XCL-rfi-LDAR-addr.t && /bin/rm SB+XCL-rfi-LDAR-addr.s
$GCC $GCCOPTS $LINKOPTS -o SB+dmb.st+dsb.st.exe affinity.o outs.o utils.o litmus_rand.o SB+dmb.st+dsb.st.c
$GCC $GCCOPTS -S SB+dmb.st+dsb.st.c && awk -f show.awk SB+dmb.st+dsb.st.s > SB+dmb.st+dsb.st.t && /bin/rm SB+dmb.st+dsb.st.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.ld+dsb.st.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.ld+dsb.st.c
$GCC $GCCOPTS -S SB+dsb.ld+dsb.st.c && awk -f show.awk SB+dsb.ld+dsb.st.s > SB+dsb.ld+dsb.st.t && /bin/rm SB+dsb.ld+dsb.st.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.st+dsb.sy.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.st+dsb.sy.c
$GCC $GCCOPTS -S SB+dsb.st+dsb.sy.c && awk -f show.awk SB+dsb.st+dsb.sy.s > SB+dsb.st+dsb.sy.t && /bin/rm SB+dsb.st+dsb.sy.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.st+po.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.st+po.c
$GCC $GCCOPTS -S SB+dsb.st+po.c && awk -f show.awk SB+dsb.st+po.s > SB+dsb.st+po.t && /bin/rm SB+dsb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o SB+dsb.sts.exe affinity.o outs.o utils.o litmus_rand.o SB+dsb.sts.c
$GCC $GCCOPTS -S SB+dsb.sts.c && awk -f show.awk SB+dsb.sts.s > SB+dsb.sts.t && /bin/rm SB+dsb.sts.s
$GCC $GCCOPTS $LINKOPTS -o WRC+dmb.st+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+dmb.st+addr.c
$GCC $GCCOPTS -S WRC+dmb.st+addr.c && awk -f show.awk WRC+dmb.st+addr.s > WRC+dmb.st+addr.t && /bin/rm WRC+dmb.st+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+dmb.st+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o WRC+dmb.st+dmb.ld.c
$GCC $GCCOPTS -S WRC+dmb.st+dmb.ld.c && awk -f show.awk WRC+dmb.st+dmb.ld.s > WRC+dmb.st+dmb.ld.t && /bin/rm WRC+dmb.st+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o WRC+dmb.st+po.exe affinity.o outs.o utils.o litmus_rand.o WRC+dmb.st+po.c
$GCC $GCCOPTS -S WRC+dmb.st+po.c && awk -f show.awk WRC+dmb.st+po.s > WRC+dmb.st+po.t && /bin/rm WRC+dmb.st+po.s
$GCC $GCCOPTS $LINKOPTS -o WRC+dsb.st+addr.exe affinity.o outs.o utils.o litmus_rand.o WRC+dsb.st+addr.c
$GCC $GCCOPTS -S WRC+dsb.st+addr.c && awk -f show.awk WRC+dsb.st+addr.s > WRC+dsb.st+addr.t && /bin/rm WRC+dsb.st+addr.s
$GCC $GCCOPTS $LINKOPTS -o WRC+dsb.st+dmb.ld.exe affinity.o outs.o utils.o litmus_rand.o WRC+dsb.st+dmb.ld.c
$GCC $GCCOPTS -S WRC+dsb.st+dmb.ld.c && awk -f show.awk WRC+dsb.st+dmb.ld.s > WRC+dsb.st+dmb.ld.t && /bin/rm WRC+dsb.st+dmb.ld.s
$GCC $GCCOPTS $LINKOPTS -o WRC+dsb.st+po.exe affinity.o outs.o utils.o litmus_rand.o WRC+dsb.st+po.c
$GCC $GCCOPTS -S WRC+dsb.st+po.c && awk -f show.awk WRC+dsb.st+po.s > WRC+dsb.st+po.t && /bin/rm WRC+dsb.st+po.s
