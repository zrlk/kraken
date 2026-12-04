GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -fomit-frame-pointer -O2 -pthread
LINKOPTS=
SRC=\
 2+2W.c\
 LB.c\
 MP+po+po-rfi-po.c\
 MP.c\
 R+po+mfence.c\
 R+po+po-rfi-po.c\
 R+po+rfi-po.c\
 R.c\
 RWC+po+mfence.c\
 RWC+po+rfi-po.c\
 RWC.c\
 S.c\
 SB+mfence+po-rfi-po.c\
 SB+mfence+po.c\
 SB+mfence+rfi-po.c\
 SB+mfences.c\
 SB+po+po-rfi-po.c\
 SB+po+rfi-po.c\
 SB+rfi-po+po-rfi-po.c\
 SB+rfi-pos.c\
 SB.c\
 WRC.c\
 WRR+2W.c\
 WRW+2W.c\
 WRW+WR+po+mfence.c\
 WRW+WR+po+rfi-po.c\
 WRW+WR.c\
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

