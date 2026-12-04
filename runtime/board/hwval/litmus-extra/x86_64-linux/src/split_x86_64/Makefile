GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -O2 -pthread

EXE=Split8+movs.exe Split8+2W.exe Split8+cmpxchg+mov.exe Split8+xchg+mov.exe U8o1+movs.exe U8o1+2W.exe U8o4+movs.exe U8o4+2W.exe U4o2+movs.exe U4o2+2W.exe U2o1+movs.exe U2o1+2W.exe Page8+movs.exe Page8+2W.exe

all: $(EXE)

%.exe: %.c harness.h
	$(GCC) $(GCCOPTS) -o $@ $<

%.s: %.c harness.h
	$(GCC) $(GCCOPTS) -S -o $@ $<

clean:
	rm -f *.exe *.s
