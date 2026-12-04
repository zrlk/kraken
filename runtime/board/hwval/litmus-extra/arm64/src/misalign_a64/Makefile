GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -pthread

EXE=U8o1+str+ldr.exe U8o1+2W.exe U8o4+str+ldr.exe U8o4+2W.exe U8o60+str+ldr.exe U8o60+2W.exe U4o2+str+ldr.exe U4o2+2W.exe

all: $(EXE)

%.exe: %.c harness.h
	$(GCC) $(GCCOPTS) -o $@ $<

%.s: %.c harness.h
	$(GCC) $(GCCOPTS) -S -o $@ $<

clean:
	rm -f *.exe *.s
