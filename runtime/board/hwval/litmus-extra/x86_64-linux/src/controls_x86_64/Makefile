GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -O2 -pthread

EXE=SB.exe SB+mfences.exe MP.exe R.exe 2+2W.exe

all: $(EXE)

%.exe: %.c harness.h
	$(GCC) $(GCCOPTS) -o $@ $<

%.s: %.c harness.h
	$(GCC) $(GCCOPTS) -S -o $@ $<

clean:
	rm -f *.exe *.s
