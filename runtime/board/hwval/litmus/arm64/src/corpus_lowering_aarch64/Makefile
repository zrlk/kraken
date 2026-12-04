GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread
LINKOPTS=
SRC=\
 2+2W+dmb.st+dmb.sy.c\
 2+2W+dmb.st+popl.c\
 2+2W+dmb.sts.c\
 2+2W+dmb.sy+popl.c\
 2+2W+dmb.sys.c\
 2+2W+popls.c\
 CoRR+ldapr+ldapr.c\
 CoRR+ldapr+ldr.c\
 CoRR+ldr+ldapr.c\
 CoWR+stlr-ldapr.c\
 IRIW+dmb.sy+po.c\
 IRIW+dmb.sy+poap.c\
 IRIW+dmb.sy+poqp.c\
 IRIW+dmb.sys.c\
 IRIW+po+poap.c\
 IRIW+po+poqp.c\
 IRIW+poap+poqp.c\
 IRIW+poaps.c\
 IRIW+poqps.c\
 IRIW.c\
 ISA2+dmb.st+poal+addr.c\
 ISA2+dmb.st+poal+poap.c\
 ISA2+dmb.st+poal+poqp.c\
 ISA2+dmb.st+poql+addr.c\
 ISA2+dmb.st+poql+poap.c\
 ISA2+dmb.st+poql+poqp.c\
 ISA2+popl+poal+addr.c\
 ISA2+popl+poal+poap.c\
 ISA2+popl+poal+poqp.c\
 ISA2+popl+poql+addr.c\
 ISA2+popl+poql+poap.c\
 ISA2+popl+poql+poqp.c\
 LB+cas-fail-po+poap.c\
 LB+casa-fail-po+poap.c\
 LB+dmb.st+po.c\
 LB+dmb.st+poap.c\
 LB+dmb.st+popl.c\
 LB+dmb.st+poqp.c\
 LB+dmb.sts.c\
 LB+po+poap.c\
 LB+po+popl.c\
 LB+po+poqp.c\
 LB+poap+poqp.c\
 LB+poaps.c\
 LB+popl+poap.c\
 LB+popl+poqp.c\
 LB+popls.c\
 LB+poqps.c\
 LB.c\
 MP+casal-fail+ldar.c\
 MP+casl-fail+ldar.c\
 MP+dmb.st+addr.c\
 MP+dmb.st+po.c\
 MP+dmb.st+poap.c\
 MP+dmb.st+poqp.c\
 MP+dmb.sy+addr.c\
 MP+dmb.sy+po.c\
 MP+dmb.sy+poap.c\
 MP+dmb.sy+poqp.c\
 MP+po+addr.c\
 MP+po+poap.c\
 MP+po+poqp.c\
 MP+popl+addr.c\
 MP+popl+cas-fail-po.c\
 MP+popl+casa-fail-po.c\
 MP+popl+casal-fail-po.c\
 MP+popl+casl-fail-po.c\
 MP+popl+po.c\
 MP+popl+poap.c\
 MP+popl+poqp.c\
 MP.c\
 MPcr+dmb.st+amo.cas-po.c\
 MPcr+dmb.st+amo.casal-polp.c\
 MPcr+dmb.st+amo.casap-po.c\
 MPcr+popl+amo.cas-po.c\
 MPcr+popl+amo.casal-polp.c\
 MPcr+popl+amo.casap-po.c\
 MPcw+po-amo.cas+addr.c\
 MPcw+po-amo.cas+po.c\
 MPcw+po-amo.cas+poap.c\
 MPcw+po-amo.cas+poqp.c\
 MPcw+po-amo.caspl+addr.c\
 MPcw+po-amo.caspl+po.c\
 MPcw+po-amo.caspl+poap.c\
 MPcw+po-amo.caspl+poqp.c\
 MPcw+popa-amo.casal+addr.c\
 MPcw+popa-amo.casal+po.c\
 MPcw+popa-amo.casal+poap.c\
 MPcw+popa-amo.casal+poqp.c\
 R+dmb.st+dmb.sy.c\
 R+dmb.st+pola.c\
 R+dmb.st+polq.c\
 R+dmb.sts.c\
 R+dmb.sy+dmb.st.c\
 R+dmb.sy+pola.c\
 R+dmb.sy+polq.c\
 R+dmb.sys.c\
 R+popl+dmb.st.c\
 R+popl+dmb.sy.c\
 R+popl+pola.c\
 R+popl+polq.c\
 S+dmb.st+data.c\
 S+dmb.st+po.c\
 S+dmb.st+poap.c\
 S+dmb.st+poqp.c\
 S+dmb.sy+data.c\
 S+dmb.sy+po.c\
 S+dmb.sy+poap.c\
 S+dmb.sy+poqp.c\
 S+popl+data.c\
 S+popl+po.c\
 S+popl+poap.c\
 S+popl+poqp.c\
 SB+casal+polq.c\
 SB+casal-fail+dmb.sy.c\
 SB+casals.c\
 SB+casas.c\
 SB+casls.c\
 SB+cass.c\
 SB+dmb.st+dmb.sy.c\
 SB+dmb.st+po.c\
 SB+dmb.st+pola.c\
 SB+dmb.st+polq.c\
 SB+dmb.sts.c\
 SB+dmb.sy+po.c\
 SB+dmb.sy+pola.c\
 SB+dmb.sy+polq.c\
 SB+dmb.sys.c\
 SB+po+pola.c\
 SB+po+polq.c\
 SB+pola+polq.c\
 SB+polas.c\
 SB+polqs.c\
 SB.c\
 Treiber+cas+ldapr-po.c\
 Treiber+cas+ldar-addr.c\
 Treiber+casal+ldapr-addr.c\
 Treiber+casal+ldapr-po.c\
 Treiber+casl+ldapr-addr.c\
 Treiber+casl+ldapr-po.c\
 Treiber+casl+ldar-addr.c\
 Treiber+casl+ldar-po.c\
 Treiber+casl+ldr-addr.c\
 Treiber+casl+ldr-po.c\
 Treiber+dmb.st-cas+ldapr-po.c\
 Treiber+dmb.st-cas+ldr-addr.c\
 Treiber+stlr-cas+ldar-addr.c\
 TreiberPop+casl+ldapr-addr-casal.c\
 TreiberPop+casl+ldar-addr-casal.c\
 TreiberPop+casl+ldr-addr-casal.c\
 WRC+data+addr.c\
 WRC+data+poap.c\
 WRC+data+poqp.c\
 WRC+popl+addr.c\
 WRC+popl+poap.c\
 WRC+popl+poqp.c\
 WRC+poqp+addr.c\
 WRC+poqp+poap.c\
 WRC+poqps.c\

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

