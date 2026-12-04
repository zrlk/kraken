GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread
LINKOPTS=
SRC=\
 2+2W+dmb.st+dsb.st.c\
 2+2W+dmb.st+po.c\
 2+2W+dmb.sts.c\
 2+2W+dsb.st+po.c\
 2+2W+dsb.sts.c\
 DSBST-leak.c\
 ISA2+dmb.st+dmb.st+addr.c\
 ISA2+dmb.st+dsb.st+addr.c\
 LB+datapair00.c\
 LB+datapair01+dmb.ld.c\
 LB+datapair01-post.c\
 LB+datapair01.c\
 LB+datapair10-post.c\
 LB+datapair10.c\
 LB+datapair11.c\
 LB+dmb.ld+dmb.st.c\
 LB+dmb.ld+dsb.st.c\
 LB+dmb.st+addr.c\
 LB+dmb.st+ctrl.c\
 LB+dmb.st+data.c\
 LB+dmb.st+dsb.ld.c\
 LB+dmb.st+dsb.st.c\
 LB+dmb.st+po.c\
 LB+dmb.st+popl.c\
 LB+dmb.sts.c\
 LB+dsb.ld+dsb.st.c\
 LB+dsb.st+addr.c\
 LB+dsb.st+ctrl.c\
 LB+dsb.st+data.c\
 LB+dsb.st+po.c\
 LB+dsb.st+popl.c\
 LB+dsb.sts.c\
 LB+pair-tworeads0.c\
 LB+pair-tworeads1.c\
 LB+stadd-dmb.ld+dmb.sy.c\
 MP+dmb+addr-CAS-rfi-LDAPR-addr.c\
 MP+dmb+addr-CAS-rfi-LDAR-addr.c\
 MP+dmb+addr-CAS-rfi-LDR-addr.c\
 MP+dmb+addr-XCL-rfi-LDAPR-addr.c\
 MP+dmb+addr-XCL-rfi-LDAR-addr.c\
 MP+dmb+addr-XCL-rfi-LDR-addr.c\
 MP+dmb.st+addr-ldp.c\
 MP+dmb.st+addr.c\
 MP+dmb.st+dmb.ld.c\
 MP+dmb.st+dsb.ld.c\
 MP+dmb.st+dsb.st.c\
 MP+dmb.st+po.c\
 MP+dmb.st+stp-wb.c\
 MP+dmb.st+wb.c\
 MP+dmb.sts.c\
 MP+dsb.st+addr.c\
 MP+dsb.st+dmb.ld.c\
 MP+dsb.st+dmb.st.c\
 MP+dsb.st+dsb.ld.c\
 MP+dsb.st+po.c\
 MP+dsb.sts.c\
 R+dmb.st+dmb.sy.c\
 R+dmb.st+dsb.st.c\
 R+dmb.st+po.c\
 R+dmb.sts.c\
 R+dsb.st+dmb.st.c\
 R+dsb.st+dmb.sy.c\
 R+dsb.st+po.c\
 R+dsb.sts.c\
 S+dmb.st+data.c\
 S+dmb.st+dsb.st.c\
 S+dmb.st+po.c\
 S+dmb.sts.c\
 S+dsb.st+data.c\
 S+dsb.st+dmb.st.c\
 S+dsb.st+po.c\
 S+dsb.sts.c\
 SB+CAS-rfi-LDAPR-addr.c\
 SB+CAS-rfi-LDAR-addr.c\
 SB+CAS-rfi-LDR-addr.c\
 SB+CASA-rfi-LDAPR-addr.c\
 SB+CASA-rfi-LDAR-addr.c\
 SB+CASA-rfi-LDR-addr.c\
 SB+CASAL-rfi-LDAPR-addr.c\
 SB+CASAL-rfi-LDAR-addr.c\
 SB+CASAL-rfi-LDR-addr.c\
 SB+CASL-rfi-LDAPR-addr.c\
 SB+CASL-rfi-LDAR-addr.c\
 SB+CASL-rfi-LDR-addr.c\
 SB+XCL-rfi-LDAPR-addr.c\
 SB+XCL-rfi-LDAR-addr.c\
 SB+dmb.st+dsb.st.c\
 SB+dsb.ld+dsb.st.c\
 SB+dsb.st+dsb.sy.c\
 SB+dsb.st+po.c\
 SB+dsb.sts.c\
 WRC+dmb.st+addr.c\
 WRC+dmb.st+dmb.ld.c\
 WRC+dmb.st+po.c\
 WRC+dsb.st+addr.c\
 WRC+dsb.st+dmb.ld.c\
 WRC+dsb.st+po.c\

EXE=$(SRC:.c=.exe)
T=$(SRC:.c=.t)

all: $(EXE) $(T)

clean:
	/bin/rm -f *.o *.s *.t *.exe *~

cleansource:
	/bin/rm -f *.o *.c *.h *.s *~

affinity.o: affinity.c
	$(GCC) $(GCCOPTS) -O2 -c affinity.c

outs.o: outs.c
	$(GCC) $(GCCOPTS) -O2 -c outs.c

utils.o: utils.c
	$(GCC) $(GCCOPTS) -O2 -c utils.c

litmus_rand.o: litmus_rand.c
	$(GCC) $(GCCOPTS) -O2 -c litmus_rand.c

UTILS=affinity.o outs.o utils.o litmus_rand.o

%.exe:%.s $(UTILS)
	$(GCC) $(GCCOPTS) $(LINKOPTS) -o $@ $(UTILS) $<

%.s:%.c
	$(GCC) $(GCCOPTS) -S $<

%.t:%.s
	awk -f show.awk $< > $@

