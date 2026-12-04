GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread
LINKOPTS=
SRC=\
 2+2Wpa+dmb.sy+dmb.syppa.c\
 2+2Wpa+dmb.sy+poppa.c\
 CAS-fail-wb-co.c\
 CAS-fail-wb-coWW.c\
 CAS-fail-wb-dep.c\
 CAS-fail-wb-mp.c\
 CASL-fail-wb-rel.c\
 CASP-fail-W.c\
 CASP-fail-wb-co.c\
 CASP-i128.c\
 CASPAL-SB.c\
 LB+addr-stxr.c\
 LB+data-cas.c\
 LB+data-casp.c\
 LB+data-stlxr.c\
 LB+data-stp-arr.c\
 LB+data-swp.c\
 LB+fdata-stp-arr.c\
 LB+fdata-str.c\
 LB+fdata-stxp-arr.c\
 LB+fdata-stxp-i128.c\
 LB+fdata-stxr.c\
 LB+po-stxp-i128.c\
 LBpa+dmb.sy+dmb.syppa.c\
 LBpa+dmb.sy+poppa.c\
 LBpa+dmb.syppa+po.c\
 LBpa+po+poppa.c\
 LDAXP-STLXP-i128-MP.c\
 LDXP-STXP-i128-2thr.c\
 LDXP-W-i64.c\
 MIX-i128-ldxp-str.c\
 MIX-i128-stxp-ldr.c\
 MP+casp+dmb.sy-wr01.c\
 MP+casp+dmb.sy-wr10.c\
 MP+caspa+dmb.sy-wr01.c\
 MP+caspa+dmb.sy-wr10.c\
 MP+caspal+dmb.sy-wr01.c\
 MP+caspal+dmb.sy-wr10.c\
 MP+caspl+dmb.sy-wr01.c\
 MP+caspl+dmb.sy-wr10.c\
 MP+dmb.sy+casp-rd01.c\
 MP+dmb.sy+casp-rd10.c\
 MP+dmb.sy+caspa-rd01.c\
 MP+dmb.sy+caspa-rd10.c\
 MP+dmb.sy+caspal-rd01.c\
 MP+dmb.sy+caspal-rd10.c\
 MP+dmb.sy+caspl-rd01.c\
 MP+dmb.sy+caspl-rd10.c\
 MP+dmb.sy+ldaxp-arr.c\
 MP+dmb.sy+ldp-arr.c\
 MP+dmb.sy+ldxp-arr.c\
 MP+ldxp-i128.c\
 MP+stlxp+ldaxp-i128.c\
 MP+stlxp-arr+dmb.sy.c\
 MP+stxp+ldxp-i128.c\
 MPpa+dmb.stppa+dmb.ld.c\
 MPpa+dmb.stppa+dmb.sy.c\
 MPpa+dmb.stppa+po.c\
 MPpa+dmb.syppa+dmb.ld.c\
 MPpa+dmb.syppa+dmb.sy.c\
 MPpa+dmb.syppa+po.c\
 MPpa+poppa+dmb.ld.c\
 MPpa+poppa+dmb.sy.c\
 MPpa+poppa+po.c\
 MPpb+dmb.sy+dmb.ldppa.c\
 MPpb+dmb.sy+dmb.syppa.c\
 MPpb+dmb.sy+poppa.c\
 Rpa+dmb.syppa+dmb.sy.c\
 Rpa+poppa+dmb.sy.c\
 SBpa+dmb.sy+dmb.syppa.c\
 SBpa+dmb.sy+poppa.c\
 STXP-arr-2thr.c\
 Spa+dmb.syppa+dmb.sy.c\
 Spa+dmb.syppa+po.c\
 Spa+poppa+dmb.sy.c\
 Spa+poppa+po.c\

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

