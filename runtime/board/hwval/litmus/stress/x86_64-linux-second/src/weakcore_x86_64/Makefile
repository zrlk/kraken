GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -fomit-frame-pointer -O2 -pthread
LINKOPTS=
SRC=\
 CASAtomic.c\
 CoRR.c\
 IRIW+mfence.c\
 IRIW.c\
 LB+cas.c\
 LB+xadd.c\
 LB.c\
 MP+cas+po.c\
 MP+xadd+po.c\
 MP.c\
 SB+cas.c\
 SB+cmpxchg-fails.c\
 SB+mfence.c\
 SB+rfi-pos.c\
 SB+xadd.c\
 SB.c\
 SWPAtomic.c\
 WRC+cmpxchgdata.c\
 WRC+xchgdata.c\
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

