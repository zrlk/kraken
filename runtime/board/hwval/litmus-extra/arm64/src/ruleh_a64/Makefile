GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -pthread

EXE=H-a64-CASAL8o12+2W.exe H-a64-CASAL8o12+casal+ldr.exe H-a64-CASAL8o4+2W.exe H-a64-CASAL8o4+casal+ldr.exe H-a64-CASP16o8+casp+ldr.exe H-a64-CASPW4+2W.exe H-a64-LDADD8o4+2W.exe H-a64-LDAPR8o4+stlr+ldapr.exe H-a64-LDAR8o12+2W.exe H-a64-LDAR8o12+stlr+ldar.exe H-a64-LDAR8o4+2W.exe H-a64-LDAR8o4+stlr+ldar.exe H-a64-LDXR8o4+loop.exe H-a64-LDXR8o4+str+ldxr.exe H-a64-STLR4o2+2W.exe H-a64-SWP8o4+2W.exe H-a64-SWP8o4+swp+ldr.exe H-a64-U8o12+2W.exe H-a64-U8o12+str+ldr.exe

all: $(EXE)

%.exe: %.c harness.h
	$(GCC) $(GCCOPTS) -o $@ $<

%.s: %.c harness.h
	$(GCC) $(GCCOPTS) -S -o $@ $<

clean:
	rm -f *.exe *.s
