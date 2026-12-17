# Board images for the RTL8168 raw units (untrusted, manual): stage R-a (rtl_a.u: find,
# reset, MAC, PHY, link), stage R-b (rtl_b.u: R-a, then one ARP request sent by DMA, polled),
# stage R-c (rtl_c.u: R-b's send ten times, the tally counters dumped before and after),
# stage R-d (rtl_d.u: R-c with the start state printed, numbered frames, counted waits, the
# link wait that waits for auto-negotiation to complete, and optional resets), and the
# receiving units, with R-d's link wait: rtl_rx.u (R-b, then frames received by DMA until
# the ARP reply), rtl_echo.u (then ARP and ICMP echo replies, built in the ordinary copy of
# the frame) and rtl_echo2.u (the replies written in place in the TX buffer).
#
#   make -C Scc/Test/rtl board        builds the EFI image $(OUT)/rt/.lake/efi/x64/esp.img
#                                     (and stub.efi): the runtime of RT_REV with $(UNIT) as
#                                     its raw unit and the carved RTL8168 package as its start.
#   make -C Scc/Test/rtl unit         only the unit: assemble, link with Scc/Test/elf/raw.ld,
#                                     check with Scc/Test/rawcheck.py (`-`: no Linux twin, as
#                                     for a device start).
#   make -C Scc/Test/rtl sums         SHA-256 of the unit and the two image files.
#
# Variables:
#   UNIT          rtl_a (default), rtl_b, rtl_c, rtl_dw, rtl_d0, rtl_ds, rtl_dws, rtl_rx,
#                 rtl_echo or rtl_echo2:
#                 `make -C Scc/Test/rtl board UNIT=rtl_dw`. The rtl_d images are rtl_d.u with
#                 its constants startReset()/endReset()/linkWaitAn() replaced:
#                   rtl_dw   0/0/1  the link wait for auto-negotiation (rtl_d.u as it is)
#                   rtl_d0   0/0/0  the old link wait (loses the first frames on the board)
#                   rtl_ds   1/0/0  the old link wait after a PHY reset at the start
#                   rtl_dws  1/0/1  the link wait for auto-negotiation after the reset
#                 each committed as board/<image>_x64.s.
#   RTL_FUNCTION  the NIC's bus:device.function (default 02:00.0, the board's port with the
#                 cable; the PCI walk would take 01:00.0 first). Empty: the first 10ec:8168.
#   SCC           a compiler with --start (optional; .lake/build/bin/scc of this repository
#                 has it). Unset: the committed text board/$(UNIT)_x64.s. Set: the unit is
#                 compiled again with `$(SCC) --host raw --start rtl8168 --arch x64 -I ../ping
#                 -I .` and compared with the committed text (a difference is reported, the new
#                 text is used).
#   RT_REV        the revision whose runtime/ and third_party/gnu-efi/ build the image (default
#                 a7dcc820a9fbf5115a48517df6858b20b1e3b13c: the runtime with the RTL8168 start
#                 and 17 routine slots), taken with `git archive` into $(OUT)/rt.
#   FONT          runtime/efi/stub/unifont_all-17.0.05.hex.gz, untracked (default: the copy in
#                 this tree's runtime/efi/stub/).
#
# Needs what runtime/efi/build.sh needs (clang, lld-link, nasm, python3, the font), plus git,
# as and ld for the unit. The units print to the serial port and the screen: xid, mac, eri,
# phy, then "link up <speed> <duplex>" and status 0, or "timeout link" and status 10 (hex)
# after at most linkPolls() polls (~30 s on the board with no link). rtl_b.u then prints
# "tx ok <IntrStatus>" and status 0, or its own line and status per failed step. rtl_c.u
# prints MISC, CPlusCmd, RxConfig and TxConfig before the link wait; after it "tally0", ten
# "tx <i> <opts1>", IntrStatus, TxConfig, ChipCmd, "tx ok 3c" and "tally1" (its header).
# The lines of rtl_d.u and of the receiving units are in their headers. Exit codes: the unit's header. rtl_b.u and rtl_c.u
# write no ERI, EPHY or MAC OCP words and load no PHY firmware.

ROOT := $(abspath ../../..)
OUT := $(ROOT)/.lake/board-rtl
RTL_FUNCTION ?= 02:00.0
SCC ?=
UNIT ?= rtl_a
RT_REV ?= a7dcc820a9fbf5115a48517df6858b20b1e3b13c
FONT ?= $(ROOT)/runtime/efi/stub/unifont_all-17.0.05.hex.gz
UNIT_ELF := $(OUT)/$(UNIT)
RT := $(OUT)/rt
EFI := $(RT)/.lake/efi/x64
RAWLD := $(ROOT)/Scc/Test/elf/raw.ld
RAWCHECK := $(ROOT)/Scc/Test/rawcheck.py

.PHONY: board unit sums clean FORCE

board: unit
	test -f $(FONT) || { echo "FONT: no such file: $(FONT)" >&2; exit 2; }
	rm -rf $(RT) && mkdir -p $(RT)
	git -C $(ROOT) archive $(RT_REV) runtime third_party/gnu-efi | tar -x -C $(RT)
	cp $(FONT) $(RT)/runtime/efi/stub/
	RAW_UNIT=$(UNIT_ELF) RAW_UNIT_START=rtl8168 RTL_FUNCTION=$(RTL_FUNCTION) \
	  bash $(RT)/runtime/efi/build.sh x64
	@$(MAKE) --no-print-directory sums

unit: $(UNIT_ELF)
	python3 $(RAWCHECK) x64 $(UNIT_ELF) - $(OUT)/$(UNIT).s $(RAWLD) > $(OUT)/rawcheck.txt
	@echo "rawcheck: ok ($(OUT)/rawcheck.txt)"

# The source of a unit: the rtl_d images are rtl_d.u with its two reset constants and its link
# wait constant set.
RESETS_rtl_dw := 0 0 1
RESETS_rtl_d0 := 0 0 0
RESETS_rtl_ds := 1 0 0
RESETS_rtl_dws := 1 0 1
SRC := $(if $(RESETS_$(UNIT)),$(OUT)/$(UNIT).u,$(UNIT).u)

$(OUT)/$(UNIT).u: rtl_d.u FORCE
	mkdir -p $(OUT)
	set -- $(RESETS_$(UNIT)); awk -v S=$$1 -v E=$$2 -v W=$$3 \
	  '/^def startReset/ { print; getline; print "  ret " S; next } \
	   /^def endReset/ { print; getline; print "  ret " E; next } \
	   /^def linkWaitAn/ { print; getline; print "  ret " W; next } { print }' rtl_d.u > $@

$(OUT)/$(UNIT).s: board/$(UNIT)_x64.s FORCE
	mkdir -p $(OUT)
	if [ -n "$(SCC)" ]; then \
	  $(MAKE) --no-print-directory $(SRC) && \
	  $(SCC) --host raw --start rtl8168 --arch x64 -I ../ping -I . -o $@ $(SRC) && \
	  { cmp -s $@ board/$(UNIT)_x64.s || echo "note: $(SCC) gives a text other than board/$(UNIT)_x64.s; using it"; }; \
	else cp board/$(UNIT)_x64.s $@; fi

$(UNIT_ELF): $(OUT)/$(UNIT).s
	as -o $(OUT)/$(UNIT).o $<
	ld -static -T $(RAWLD) -z max-page-size=65536 -z noexecstack \
	  -o $@ $(OUT)/$(UNIT).o

sums:
	@cd $(OUT) && sha256sum $(UNIT) $(if $(wildcard $(EFI)/stub.efi),rt/.lake/efi/x64/stub.efi rt/.lake/efi/x64/esp.img)

clean:
	rm -rf $(OUT)

FORCE:
