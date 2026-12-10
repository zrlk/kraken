# tools/rtldev: vfio-user model of the board's RTL8168h NIC.
# make -C tools/rtldev -j4        -> build/rtldev, build/unit
# make -C tools/rtldev test       -> host unit tests
#
# libvfio-user and json-mini come from tools/gfxdev/third_party, unchanged.
CC      ?= gcc
CFLAGS  ?= -O2 -g
WARN    := -Wall -Wextra
B       := build
VFU     := ../gfxdev/third_party/libvfio-user
JSON    := ../gfxdev/third_party/json-mini
FW      ?= /lib/firmware/rtl_nic/rtl8168h-2.fw

VFU_SRCS := $(addprefix $(VFU)/lib/,dma.c irq.c libvfio-user.c migration.c \
            pci.c pci_caps.c tran.c tran_sock.c)
VFU_OBJS := $(patsubst $(VFU)/lib/%.c,$(B)/vfu/%.o,$(VFU_SRCS))
VFU_CFLAGS := -std=gnu99 -D_GNU_SOURCE -DDEBUG -fvisibility=hidden \
              -I$(VFU)/include -I$(VFU)/lib -I$(JSON) -Wno-unused-parameter

MODEL_OBJS := $(B)/cfg.o $(B)/regs.o $(B)/indirect.o $(B)/phy.o $(B)/ring.o $(B)/net.o
SRC_HDRS := $(wildcard src/*.h)

all: $(B)/rtldev $(B)/unit

$(B)/vfu/%.o: $(VFU)/lib/%.c
	@mkdir -p $(dir $@)
	$(CC) $(CFLAGS) $(VFU_CFLAGS) -c $< -o $@

$(B)/json.o: $(JSON)/json.c $(JSON)/json.h
	@mkdir -p $(B)
	$(CC) $(CFLAGS) $(WARN) -std=gnu11 -c $< -o $@

$(B)/libvfio-user.a: $(VFU_OBJS) $(B)/json.o
	ar rcs $@ $^

$(B)/%.o: src/%.c $(SRC_HDRS)
	@mkdir -p $(B)
	$(CC) $(CFLAGS) $(WARN) -std=gnu11 -D_GNU_SOURCE -I$(VFU)/include -c $< -o $@

# src/dmaregs.c needs libvfio-user's private headers (the DMA region table).
$(B)/dmaregs.o: src/dmaregs.c src/dmaregs.h
	@mkdir -p $(B)
	$(CC) $(CFLAGS) $(VFU_CFLAGS) -Isrc -c $< -o $@

$(B)/rtldev: $(B)/rtldev.o $(B)/dmaregs.o $(MODEL_OBJS) $(B)/libvfio-user.a
	$(CC) $(CFLAGS) -o $@ $^

$(B)/unit: test/unit.c test/stream_rec.h $(MODEL_OBJS) $(SRC_HDRS)
	$(CC) $(CFLAGS) $(WARN) -std=gnu11 -Isrc -Itest -o $@ test/unit.c $(MODEL_OBJS)

test: $(B)/unit
	$(B)/unit $(FW)

clean:
	rm -rf $(B)

.PHONY: all clean test
