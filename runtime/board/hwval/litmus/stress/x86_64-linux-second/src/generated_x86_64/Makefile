GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -fomit-frame-pointer -O2 -pthread
LINKOPTS=
SRC=\
 2+2W+mfence+po.c\
 2+2W+mfences.c\
 2+2W.c\
 IRIW+mfence+po.c\
 IRIW+mfences.c\
 IRIW.c\
 LB+mfence+po.c\
 LB+mfences.c\
 LB.c\
 MP+mfence+po.c\
 MP+mfences.c\
 MP+po+mfence.c\
 MP.c\
 R+mfence+po.c\
 R+mfences.c\
 R+po+mfence.c\
 R.c\
 RWC+mfence+po.c\
 RWC+mfences.c\
 RWC+po+mfence.c\
 RWC.c\
 S+mfence+po.c\
 S+mfences.c\
 S+po+mfence.c\
 S.c\
 SB+mfence+po.c\
 SB+mfences.c\
 SB+rfi+rfi-mfence+rfi-po.c\
 SB+rfi+rfi-mfences.c\
 SB+rfi+rfi-pos.c\
 SB.c\
 WRC+mfence+po.c\
 WRC+mfences.c\
 WRC+po+mfence.c\
 WRC.c\
 WWC+mfence+po.c\
 WWC+mfences.c\
 WWC+po+mfence.c\
 WWC.c\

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

