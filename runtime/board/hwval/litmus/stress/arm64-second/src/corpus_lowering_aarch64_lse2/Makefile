GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread
LINKOPTS=
SRC=\
 CAS+caspal-arr+casal.c\
 CoWW+stp+caspal-i128.c\
 LB+ldp-stp-i128.c\
 MP+caspal-i128+ldp.c\
 MP+dmb.sy-stp-i128+ldp-dmb.ld.c\
 MP+po-stp-i128+ldp-dmb.ld.c\
 MP+stp-i128+casl+poqp-ldp.c\
 MP+stp-i128+dmb.st+addr-ldp.c\
 MP+stp-i128+dmb.st+poap-ldp.c\
 MP+stp-i128+po+po-ldp.c\
 MP+stp-i128+popl+addr-ldp.c\
 MP+stp-i128+popl+casa-ldp.c\
 MP+stp-i128+popl+po-ldp.c\
 MP+stp-i128+popl+poap-ldp.c\
 MP+stp-i128+popl+poqp-ldp.c\
 MP+stp-i128-dmb.sy+ldr-dmb.ld-ldp.c\
 MP+stp-i128-dmb.sy+po-ldp.c\
 SB+stp-ldp-i128+dmb.sys.c\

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

