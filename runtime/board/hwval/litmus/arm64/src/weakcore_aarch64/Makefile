GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread
LINKOPTS=
SRC=\
 BitOpsValue.c\
 CASAtomic.c\
 CoRR.c\
 CoRW1.c\
 CoRW1b.c\
 IRIW+dmb.sy.c\
 IRIW.c\
 LB+cas.c\
 LB+ctrl.c\
 LB+data.c\
 LB+xadd.c\
 LB.c\
 MP+cas+po.c\
 MP+casl+ldar.c\
 MP+dmb.st+addr.c\
 MP+dmb.st+ctrl.c\
 MP+dmb.st+ctrlisb.c\
 MP+dmb.st+dmb.ld.c\
 MP+dmb.st+po.c\
 MP+dmb.sy+cas-addrRs.c\
 MP+dmb.sy+casa-addrRs.c\
 MP+dmb.sy+casal-addrRs.c\
 MP+dmb.sy+casl-addrRs.c\
 MP+dmb.sy+data-rfi-ldar.c\
 MP+dmb.sy+data-rfi-ldr.c\
 MP+dmb.sy+ldr-addr.c\
 MP+po+addr.c\
 MP+po+dmb.ld.c\
 MP+stlr+ldar.c\
 MP+stlr+ldr-str-rfi-ldar.c\
 MP+stlr+swp-rfi-ldar.c\
 MP+xadd+po.c\
 MP+xaddl+ldar.c\
 SB+cas.c\
 SB+dmb.st-rfi-ldar+dmb.sy.c\
 SB+dmb.sy.c\
 SB+rfi-dmb.ld.c\
 SB+swp-rfi-ldar+dmb.sy.c\
 SB+xadd.c\
 SB.c\
 SWPAtomic.c\
 WRC+casdata+addr.c\
 WRC+ctrl+ctrlisb.c\
 WRC+ctrl+po.c\
 WRC+data+addr.c\
 WRC+stlr+swp+ldar.c\
 WRC+swpdata+addr.c\
 WRC+swpdata+po.c\
 WRC+xadddata+addr.c\
 XADDAtomic.c\
 XADDValue.c\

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

