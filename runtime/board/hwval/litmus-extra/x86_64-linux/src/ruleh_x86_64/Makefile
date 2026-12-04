GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -O2 -pthread

EXE=H-x86-L4o2+2W.exe H-x86-L4o2+cmpxchg+xadd.exe H-x86-L8o4+2W.exe H-x86-L8o4+xchg+xadd.exe H-x86-L8o60+2W.exe H-x86-U4o6+2W.exe H-x86-U4o6+movs.exe

all: $(EXE)

%.exe: %.c harness.h
	$(GCC) $(GCCOPTS) -o $@ $<

%.s: %.c harness.h
	$(GCC) $(GCCOPTS) -S -o $@ $<

clean:
	rm -f *.exe *.s
