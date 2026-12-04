GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread
LINKOPTS=
SRC=\
 2+2W+dmb.sy+po.c\
 2+2W+dmb.sys.c\
 2+2W.c\
 CAS+data1.c\
 CAS+data2.c\
 LB+BEQ4.c\
 LB+CAS-rfi-ctrl+DMBSY.c\
 LB+CSEL4.c\
 LB+dmb.sy+data-amo.swp.c\
 LB+dmb.sy+po.c\
 LB+dmb.sys.c\
 LB+rel+BEQ.c\
 LB+rel+BEQ2.c\
 LB+rel+BEQ3.c\
 LB+rel+CAS.c\
 LB+rel+CSEL.c\
 LB+rel+CSEL2.c\
 LB+rel+CSEL3.c\
 LB.c\
 MP+CAS-rfi-ctrl+acq.c\
 MP+dmb.sy+po.c\
 MP+dmb.sys.c\
 MP+po+dmb.sy.c\
 MP+rel+CAS-addr.c\
 MP+rel+CAS-ok-MRs-addr.c\
 MP+rel+CAS-ok-RsRs-addr.c\
 MP+rel+CAS-ok-bothRs-addr.c\
 MP+rel+acq.c\
 MP+rel+addr-lrs-acq.c\
 MP+rel+addr-po-loc-addr.c\
 MP+rel+ctrl-lrs-acq.c\
 MP+rel+data-lrs-acq.c\
 MP+rel+rmw-lrs-acq.c\
 MP+rel+swp-acq.c\
 MP.c\
 R+CAS+DMBLD.c\
 R+CAS-rfi-ctrl+DMBST.c\
 R+dmb.sy+po.c\
 R+dmb.sys.c\
 R+po+dmb.sy.c\
 R.c\
 S+dmb.sy+po.c\
 S+dmb.sys.c\
 S+po+dmb.sy.c\
 S.c\
 SB+CAS-rfi-addr+DMBSY.c\
 SB+SWP-rfi-addr+DMBSY.c\
 SB+dmb.sy+po.c\
 SB+dmb.sy+rel-acq.c\
 SB+dmb.sys.c\
 SB.c\
 STABLE.c\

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

