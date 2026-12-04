GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread
LINKOPTS=
SRC=\
 2+2W+dmb.st+dmb.sy.c\
 2+2W+dmb.st+po.c\
 2+2W+dmb.sts.c\
 2+2W+dmb.sy+po.c\
 2+2W+dmb.sys.c\
 2+2W.c\
 Cas+amo.cas-dmb.sy+amo.cas-po.c\
 Cas+amo.cas-dmb.sys.c\
 Cas+amo.cas-pos.c\
 CasMP+amo.cas-dmb.sy+dmb.sy.c\
 CasMP+amo.cas-dmb.sy+po.c\
 CasMP+amo.cas-po+dmb.sy.c\
 CasMP+amo.cas-po+po.c\
 CoRR+addrs.c\
 CoRR+dmb.sys.c\
 CoRR.c\
 CoRW1+addrs.c\
 CoRW1+dmb.sys.c\
 CoRW1.c\
 CoRW2+dmb.sys.c\
 CoRW2.c\
 CoWR+dmb.sys.c\
 CoWR.c\
 CoWW+dmb.sys.c\
 CoWW.c\
 IRIW+addr+po.c\
 IRIW+addrs.c\
 IRIW+dmb.sy+addr.c\
 IRIW+dmb.sy+po.c\
 IRIW+dmb.sys.c\
 IRIW.c\
 ISA2+dmb.st+data+addr.c\
 ISA2+dmb.st+data+dmb.ld.c\
 ISA2+dmb.st+data+po.c\
 ISA2+dmb.st+dmb.sy+addr.c\
 ISA2+dmb.st+dmb.sy+dmb.ld.c\
 ISA2+dmb.st+dmb.sy+po.c\
 ISA2+dmb.st+po+addr.c\
 ISA2+dmb.st+po+dmb.ld.c\
 ISA2+dmb.st+po+po.c\
 ISA2+po+data+addr.c\
 ISA2+po+data+dmb.ld.c\
 ISA2+po+data+po.c\
 ISA2+po+dmb.sy+addr.c\
 ISA2+po+dmb.sy+dmb.ld.c\
 ISA2+po+dmb.sy+po.c\
 ISA2+po+po+addr.c\
 ISA2+po+po+dmb.ld.c\
 ISA2.c\
 LB+addr+ctrl.c\
 LB+addr+data.c\
 LB+addr+po.c\
 LB+addrs.c\
 LB+ctrl+po.c\
 LB+ctrls.c\
 LB+data+ctrl.c\
 LB+data+po.c\
 LB+datas.c\
 LB+dmb.sy+addr.c\
 LB+dmb.sy+ctrl.c\
 LB+dmb.sy+data.c\
 LB+dmb.sy+po.c\
 LB+dmb.sys.c\
 LB.c\
 MP+dmb.st+addr.c\
 MP+dmb.st+ctrl.c\
 MP+dmb.st+ctrlisb.c\
 MP+dmb.st+dmb.ld.c\
 MP+dmb.st+dmb.sy.c\
 MP+dmb.st+po.c\
 MP+dmb.sy+addr.c\
 MP+dmb.sy+ctrl.c\
 MP+dmb.sy+ctrlisb.c\
 MP+dmb.sy+dmb.ld.c\
 MP+dmb.sy+po.c\
 MP+dmb.sys.c\
 MP+po+addr.c\
 MP+po+ctrl.c\
 MP+po+ctrlisb.c\
 MP+po+dmb.ld.c\
 MP+po+dmb.sy.c\
 MP.c\
 R+dmb.st+dmb.sy.c\
 R+dmb.st+po.c\
 R+dmb.sy+po.c\
 R+dmb.sys.c\
 R+po+dmb.sy.c\
 R.c\
 S+dmb.st+addr.c\
 S+dmb.st+data.c\
 S+dmb.st+dmb.sy.c\
 S+dmb.st+po.c\
 S+dmb.sy+addr.c\
 S+dmb.sy+data.c\
 S+dmb.sy+po.c\
 S+dmb.sys.c\
 S+po+addr.c\
 S+po+data.c\
 S+po+dmb.sy.c\
 S.c\
 SB+dmb.sy+po.c\
 SB+dmb.sys.c\
 SB.c\
 Swp+amo.swp-dmb.sy+amo.swp-po.c\
 Swp+amo.swp-dmb.sys.c\
 Swp+amo.swp-pos.c\
 SwpMP+amo.swp-dmb.sy+dmb.sy.c\
 SwpMP+amo.swp-dmb.sy+po.c\
 SwpMP+amo.swp-po+dmb.sy.c\
 SwpMP+amo.swp-po+po.c\
 WRC+addr+ctrlisb.c\
 WRC+addr+dmb.ld.c\
 WRC+addr+po.c\
 WRC+addrs.c\
 WRC+ctrl+addr.c\
 WRC+ctrl+ctrlisb.c\
 WRC+ctrl+dmb.ld.c\
 WRC+ctrl+po.c\
 WRC+data+addr.c\
 WRC+data+ctrlisb.c\
 WRC+data+dmb.ld.c\
 WRC+data+po.c\
 WRC+dmb.sy+addr.c\
 WRC+dmb.sy+ctrlisb.c\
 WRC+dmb.sy+dmb.ld.c\
 WRC+dmb.sy+po.c\
 WRC+po+addr.c\
 WRC+po+ctrlisb.c\
 WRC+po+dmb.ld.c\
 WRC.c\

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

