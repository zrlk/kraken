# GuC board kit: build the UEFI image that runs the GuC sequence of
# tools/gfxdev's test guest on the board against the board's own GuC
# firmware and compares the message trace with gfxdev's (README.md).
# "make" builds build/guc_board.efi (x86-64 UEFI application, clang and
# lld-link with the gnu-efi headers) and build/esp.img (16 MiB FAT ESP with
# /EFI/BOOT/BOOTX64.EFI and room for /kraken/guc.bin). No firmware is built in.
# The link is preceded by ../tools/efi_libcall_check.py: no compiler runtime helper (/nodefaultlib).

EFI_CC   ?= clang
EFI_LINK ?= lld-link
B        := build
GNUEFI   := ../../../third_party/gnu-efi/inc
MKESP    := ../../efi/mkesp.py
LIBCALL  := python3 ../tools/efi_libcall_check.py
EFI_CFLAGS = --target=x86_64-w64-windows-gnu -std=gnu11 -O2 -Wall -Wextra -Werror \
             -ffreestanding -fshort-wchar -fno-stack-protector -fno-stack-check \
             -mno-stack-arg-probe -mno-red-zone -fno-builtin -nostdlib -nostdinc \
             -isystem $(shell $(EFI_CC) -print-resource-dir)/include \
             -I$(GNUEFI) -I$(GNUEFI)/x86_64 -I.
OBJS := $(addprefix $(B)/,efi.obj guc.obj bcs.obj guctrace.obj guc_trace_exp.obj)
HDRS := hw.h coh.h guctrace.h

all: $(B)/esp.img

$(B)/%.obj: %.c $(HDRS)
	@mkdir -p $(B)
	$(EFI_CC) $(EFI_CFLAGS) -c $< -o $@

# The expected GuC message trace (guc_trace.exp) as the C string guc_trace_exp.
$(B)/guc_trace_exp.c: guc_trace.exp
	@mkdir -p $(B)
	awk 'BEGIN { print "const char guc_trace_exp[] =" } \
	     /[^-a-z0-9 =]/ { bad = 1; print "bad trace line " NR >"/dev/stderr"; exit } \
	     { print "    \"" $$0 "\\n\"" } \
	     END { print "    \"\";"; exit bad }' $< >$@ || { rm -f $@; exit 1; }

$(B)/guc_trace_exp.obj: $(B)/guc_trace_exp.c
	$(EFI_CC) $(EFI_CFLAGS) -c $< -o $@

$(B)/guc_board.efi: $(OBJS)
	$(LIBCALL) $(OBJS)
	$(EFI_LINK) /nologo /subsystem:efi_application /entry:efi_main /nodefaultlib \
	    /dynamicbase /base:0x10000000 /out:$@ $(OBJS)

$(B)/esp.img: $(B)/guc_board.efi $(MKESP)
	python3 $(MKESP) $@ BOOTX64.EFI $< --mib 16

clean:
	rm -rf $(B)

.PHONY: all clean
