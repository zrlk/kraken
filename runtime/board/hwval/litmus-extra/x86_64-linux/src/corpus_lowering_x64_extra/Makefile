GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -O2 -pthread

EXE=2+2W+cmpxchgs.exe CAS16+cmpxchg16bs.exe CoRR+cmpxchg.exe CoRR16+movdqa.exe CoWW+movdqa+cmpxchg16b.exe IRIW+cmpxchgs.exe LB+cmpxchgs.exe MP+cmpxchg+po.exe MP+po+cmpxchg-fail.exe MP+po+cmpxchg.exe MP+po+cmpxchg16b.exe MP+po+movdqa-flag.exe MP16+cmpxchg16b+movdqa.exe MP16+movdqa+po.exe R+po+cmpxchg.exe SB+cmpxchg-fail+mfence.exe SB+cmpxchg-fails.exe SB+cmpxchg16b+mfence.exe SB+cmpxchg16b-fail+mfence.exe SB+cmpxchgs.exe SB16+mfences.exe SB16+movdqas.exe Treiber+cmpxchg+mov-addr.exe Treiber+cmpxchg+mov-po.exe TreiberPop+cmpxchg+mov-addr-cmpxchg.exe

all: $(EXE)

%.exe: %.c harness.h
	$(GCC) $(GCCOPTS) -o $@ $<

%.s: %.c harness.h
	$(GCC) $(GCCOPTS) -S -o $@ $<

clean:
	rm -f *.exe *.s
