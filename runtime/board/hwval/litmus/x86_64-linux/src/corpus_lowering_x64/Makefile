GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -fomit-frame-pointer -O2 -pthread
LINKOPTS=
SRC=\
 2+2W.c\
 IRIW.c\
 ISA2.c\
 LB.c\
 MP.c\
 R+po+mfence.c\
 R+po+poana.c\
 R.c\
 RWC+po+mfence.c\
 RWC.c\
 S.c\
 SB+mfence+po.c\
 SB+mfence+poana.c\
 SB+mfences.c\
 SB+po+mfence.c\
 SB+po+poana.c\
 SB+poanas.c\
 SB.c\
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

