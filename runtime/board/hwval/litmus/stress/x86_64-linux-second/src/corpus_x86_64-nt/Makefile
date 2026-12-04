GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -fomit-frame-pointer -O2 -pthread
LINKOPTS=
SRC=\
 2+2W+lfence+ponant.c\
 2+2W+lfence+pontna.c\
 2+2W+mfence+ponant.c\
 2+2W+mfence+pontna.c\
 2+2W+po+ponant.c\
 2+2W+po+pontna.c\
 2+2W+poaa+pontna.c\
 2+2W+poana+pontna.c\
 2+2W+ponaa+ponant.c\
 2+2W+ponaa+pontna.c\
 2+2W+ponant+poaa.c\
 2+2W+ponant+poana.c\
 2+2W+ponant+pontna.c\
 2+2W+ponants.c\
 2+2W+pontnas.c\
 2+2W+sfence+ponant.c\
 2+2W+sfence+pontna.c\
 LB+lfence+ponant.c\
 LB+mfence+ponant.c\
 LB+po+ponant.c\
 LB+ponaa+ponant.c\
 LB+ponants.c\
 LB+sfence+ponant.c\
 MP+ponant+lfence.c\
 MP+ponant+mfence.c\
 MP+ponant+po.c\
 MP+ponant+sfence.c\
 MP+pontna+lfence.c\
 MP+pontna+mfence.c\
 MP+pontna+po.c\
 MP+pontna+sfence.c\
 MP-xchg+ponant+rmw-lfence.c\
 MP-xchg+ponant+rmw-mfence.c\
 MP-xchg+ponant+rmw-po.c\
 MP-xchg+ponant+rmw-sfence.c\
 MP-xchg+ponant+rmwnaa-poana.c\
 MP-xchg+ponant+rmwnant-pontna.c\
 MP-xchg+pontna+rmw-lfence.c\
 MP-xchg+pontna+rmw-mfence.c\
 MP-xchg+pontna+rmw-po.c\
 MP-xchg+pontna+rmw-sfence.c\
 MP-xchg+pontna+rmwnaa-poana.c\
 MP-xchg+pontna+rmwnant-pontna.c\
 R+lfence+pontna.c\
 R+mfence+pontna.c\
 R+po+pontna.c\
 R+poaa+pontna.c\
 R+poana+pontna.c\
 R+ponaa+pontna.c\
 R+ponant+lfence.c\
 R+ponant+mfence.c\
 R+ponant+po.c\
 R+ponant+poana.c\
 R+ponant+pontna.c\
 R+ponant+sfence.c\
 R+pontna+lfence.c\
 R+pontna+mfence.c\
 R+pontna+po.c\
 R+pontna+poana.c\
 R+pontna+sfence.c\
 R+pontnas.c\
 R+sfence+pontna.c\
 RWC+lfence+pontna.c\
 RWC+mfence+pontna.c\
 RWC+po+pontna.c\
 RWC+sfence+pontna.c\
 S+lfence+ponant.c\
 S+mfence+ponant.c\
 S+po+ponant.c\
 S+poaa+ponant.c\
 S+poana+ponant.c\
 S+ponaa+ponant.c\
 S+ponant+lfence.c\
 S+ponant+mfence.c\
 S+ponant+po.c\
 S+ponant+ponaa.c\
 S+ponant+sfence.c\
 S+ponants.c\
 S+pontna+lfence.c\
 S+pontna+mfence.c\
 S+pontna+po.c\
 S+pontna+ponaa.c\
 S+pontna+ponant.c\
 S+pontna+sfence.c\
 S+sfence+ponant.c\
 SB+lfence+pontna.c\
 SB+mfence+pontna.c\
 SB+po+pontna.c\
 SB+poana+pontna.c\
 SB+pontnas.c\
 SB+sfence+pontna.c\
 WRC+ponant+lfence.c\
 WRC+ponant+mfence.c\
 WRC+ponant+po.c\
 WRC+ponant+sfence.c\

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

