GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -fomit-frame-pointer -O2 -pthread
LINKOPTS=
SRC=\
 2+2W+lfence+mfence.c\
 2+2W+lfences.c\
 2+2W+mfences.c\
 2+2W+pos.c\
 2+2W+sfence+mfence.c\
 2+2W+sfences.c\
 MP+lfence+mfence.c\
 MP+lfences.c\
 MP+mfence+lfence.c\
 MP+mfence+sfence.c\
 MP+mfences.c\
 MP+pos.c\
 MP+sfence+mfence.c\
 MP+sfences.c\
 R+lfence+mfence.c\
 R+lfences.c\
 R+mfence+lfence.c\
 R+mfence+sfence.c\
 R+mfences.c\
 R+pos.c\
 R+sfence+mfence.c\
 R+sfences.c\
 S+lfence+mfence.c\
 S+lfences.c\
 S+mfence+lfence.c\
 S+mfence+sfence.c\
 S+mfences.c\
 S+pos.c\
 S+sfence+mfence.c\
 S+sfences.c\
 SB+lfence+mfence.c\
 SB+lfences.c\
 SB+mfences.c\
 SB+pos.c\
 SB+sfence+mfence.c\
 SB+sfences.c\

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

