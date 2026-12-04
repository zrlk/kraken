GCC=gcc
GCCOPTS=-D_GNU_SOURCE -Wall -std=gnu99 -O2 -march=armv8.4-a -Wno-error=int-conversion -Wno-error=incompatible-pointer-types -pthread
LINKOPTS=
SRC=\
 GOneCaspSingle.c\
 LBdmbldstp.c\
 LBdmbldstpone.c\
 LBdmbldstpstr.c\
 LBldpstp.c\
 LBldrstp.c\
 LBldrstpstr.c\
 MPcaspdmbldstp.c\
 MPstrdmbldstp.c\
 MPstrdmbldstr.c\
 MPstrisbstr.c\
 MPstrstp.c\
 MPswpdmbldstr.c\
 WideOrderedRead.c\
 WideOrderedReadSwapped.c\
 WidePairRead.c\
 WidePairReadSwapped.c\
 WidePlainPairRead.c\
 WideStoreSolo.c\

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

