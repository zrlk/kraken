# Bare-metal memory-model kit for x86-64 (UEFI). See README.md.
# "make" builds:
#   build/bm.efi        the litmus runs (M1) and, from its menu, the board facts
#   build/bm_facts.efi  P0: board facts and a write test only
#   build/esp.img       FAT ESP with /EFI/BOOT/BOOTX64.EFI = bm.efi
#   build/esp_facts.img the same with bm_facts.efi
# Tools: clang, lld-link, nasm, python3, mkfs.fat (as runtime/board/guc).
# Each link is preceded by a check that no object needs a compiler runtime helper
# (__udivti3, __chkstk, ...): the images link with /nodefaultlib (../../tools/efi_libcall_check.py).

EFI_CC   ?= clang
EFI_LINK ?= lld-link
B        := build
GNUEFI   := ../../../../third_party/gnu-efi/inc
MKESP    := ../../../efi/mkesp.py
LIBCALL  := python3 ../../tools/efi_libcall_check.py
TESTS    ?= tests_bm.txt
EFI_CFLAGS = --target=x86_64-w64-windows-gnu -std=gnu11 -O2 -Wall -Wextra -Werror \
             -ffreestanding -fshort-wchar -fno-stack-protector -fno-stack-check \
             -mno-stack-arg-probe -mno-red-zone -fno-builtin -nostdlib -nostdinc \
             -isystem $(shell $(EFI_CC) -print-resource-dir)/include \
             -I$(GNUEFI) -I$(GNUEFI)/x86_64 -Isrc -DAWALK_NEG=$(AWALK_NEG)
# AWALK_NEG=1|2 builds the page-walk test's negative controls (README.md, W).
AWALK_NEG ?= 0
LIB_OBJS := $(addprefix $(B)/,lib.obj cpu.obj mp.obj acpi.obj paging.obj facts.obj)
HDRS := src/bm.h src/font5x7.h src/facts.h src/xtest.h src/xrun.h src/devices.h src/gpu.h src/awalk.h
ESP_MIB ?= 32
GEN_DEPS := gen/gen_bm.py $(TESTS) home/kraken_states_bm.json ../litmus/home/kraken_states.json \
            ../litmus/home/kraken_states_split.json ../litmus-extra/gen/gen_extra.py \
            src/xshim.h src/xdesc.h src/xtest.h $(wildcard inputs/x86_64/*.litmus)
LINK = $(EFI_LINK) /nologo /subsystem:efi_application /entry:efi_main /nodefaultlib /dynamicbase /base:0x10000000

all: $(B)/esp.img $(B)/esp_facts.img

$(B)/%.obj: src/%.c $(HDRS)
	@mkdir -p $(B)
	$(EFI_CC) $(EFI_CFLAGS) -c $< -o $@

NASM ?= nasm
$(B)/%.obj: src/%.asm
	@mkdir -p $(B)
	$(NASM) -f win64 --reproducible $< -o $@

# The generated tests: one C file per test (the litmus-extra generator's code,
# with src/xshim.h as its harness.h and src/xdesc.h around it), compiled here.
$(B)/gen/x/stamp: $(GEN_DEPS)
	rm -rf $(B)/gen/x && mkdir -p $(B)/gen/x
	python3 gen/gen_bm.py $(TESTS) $(B)/gen/x
	cp src/xshim.h $(B)/gen/x/harness.h
	for f in $(B)/gen/x/t*.c $(B)/gen/x/table.c; do \
	    $(EFI_CC) $(EFI_CFLAGS) -Wno-unused-function -Wno-unused-const-variable -Wno-unused-parameter -c $$f -o $${f%.c}.obj || exit 1; \
	done
	touch $@

$(B)/bm.efi: $(B)/main_bm.obj $(B)/xrun.obj $(B)/devices.obj $(B)/gpu.obj $(B)/awalk.obj $(B)/awalk_x64.obj $(LIB_OBJS) $(B)/gen/x/stamp
	$(LIBCALL) $(B)/main_bm.obj $(B)/xrun.obj $(B)/devices.obj $(B)/gpu.obj $(B)/awalk.obj $(B)/awalk_x64.obj $(LIB_OBJS) $(B)/gen/x/*.obj
	$(LINK) /out:$@ $(B)/main_bm.obj $(B)/xrun.obj $(B)/devices.obj $(B)/gpu.obj $(B)/awalk.obj $(B)/awalk_x64.obj $(LIB_OBJS) $(B)/gen/x/*.obj

$(B)/bm_facts.efi: $(B)/main_facts.obj $(LIB_OBJS)
	$(LIBCALL) $^
	$(LINK) /out:$@ $^

$(B)/esp.img: $(B)/bm.efi $(MKESP)
	python3 $(MKESP) $@ BOOTX64.EFI $< --mib $(ESP_MIB)

$(B)/esp_facts.img: $(B)/bm_facts.efi $(MKESP)
	python3 $(MKESP) $@ BOOTX64.EFI $< --mib $(ESP_MIB)

clean:
	rm -rf $(B)

.PHONY: all clean
