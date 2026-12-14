# Board images for the RTL8168 raw units (untrusted, manual): stage R-a (rtl_a.u: find,
# reset, MAC, PHY, link), stage R-b (rtl_b.u: R-a, then one ARP request sent by DMA, polled)
# stage R-c (rtl_c.u: R-b's send ten times, the tally counters dumped before and after)
# and stage R-d (rtl_d.u: R-c with the start state printed, numbered frames, counted waits
# and optional PHY/chip resets; five images rtl_d0, rtl_d, rtl_ds, rtl_dw and rtl_dws from
# the one file, rtl_dw and rtl_dws with the link wait that waits for auto-negotiation to
# complete), and stage R-p (rtl_p.u: R-d's start with its PHY reset, then ARP and ICMP echo
# replies for a ping from a host on the cable, served for a counted time; with RxSlice.u,
# the receive side, and DevFrame.u, the replies written in place), and stage MZ0
# (rtl_pp.u: rtl_p.u with the receive pool of RxPool.u).
#
# OPTIMISED TEXTS. board/rtl_p_x64.s and board/rtl_pp_x64.s are NOT the texts of scc: they
# are the untrusted quality back end's, uncertified and optimised (references in callee-saved
# registers, GC tables version 2 with register roots), generated on branch r13-bedev, commit
# ad684d47, by scc-be-x64 (md5 ce3d12ba59c8202266110342caf2fb78) with
#   scc-be-x64 --be-level 5 --be-noinline wc_myIp,wc_peerIp --host raw --start rtl8168
#     --arch x64 -I ../ping -I . -o board/<unit>_x64.s <unit>.u
# (no --be-check; <unit>.u with the Makefile's default constants). Every function is
# allocated (no function falls back to spill-all): the 35 functions of rtl_p and 34 of
# rtl_pp that access the device (device registers) or a cell (cell registers) are allocated
# too, with their device and cell register bases kept in frame slots, emitted from the
# lowering's IR (no IR pass rewrites them), and checked after emission: each function's
# lfences are exactly its device loads, and its loads through device and cell registers are
# the IR's, in order and of their widths. --be-noinline keeps
# myIp() and peerIp() out of line, so each address is one `movq $N, %rax` in the body of
# wc_myIp or wc_peerIp, of the shape setaddr.py rewrites (the back end copies no constant
# across a call). board/rtl_p_tsc_x64.s and board/rtl_pp_tsc_x64.s are the same with
# --be-tsc wc_rxOne (the timing build, TSC below). board/rtl_p_tsc_altreg_x64.s is
# rtl_p's timing text from the back end of branch r13-bedev-altreg, commit f2616aeb (copy
# propagation carries only register copies across labels, so every function passes
# --be-check), generated the same way (TSC_ALT below). The other committed texts (rtl_a ...
# rtl_ps) are scc's. SCC (below)
# compiles with the given compiler instead.
#
#   make -C Scc/Test/rtl board        builds .lake/efi/x64/esp.img (and stub.efi) at the
#                                     repository root: the runtime with $(UNIT).u as its
#                                     raw unit and the carved RTL8168 package as its start.
#   make -C Scc/Test/rtl unit         only the unit: assemble, link with board/raw.ld, check
#                                     with board/rawcheck.py (`-`: no Linux twin, as for a
#                                     device start). Both are copies of the raw-unit link
#                                     script and checker of the compiler of the next release
#                                     (17 routine slots on x86-64, GC tables version 2).
#   make -C Scc/Test/rtl sums         SHA-256 of the unit and the two image files.
#   make -C Scc/Test/rtl timing       builds .lake/efi/x64-timing-vouched/esp.img (and
#                                     stub.efi): the lend routines' timing screen on the
#                                     board's RTL8168 (vouched mode); no unit runs. The
#                                     screen shows one row per routine (least and median
#                                     cycles, a check value (min + median) mod 97), a table
#                                     check (the sum of every number mod 9973) and PASS.
#   make -C Scc/Test/rtl board UNIT=rtl_p TSC=wc_rxOne
#                                     a timing build (untrusted), rtl_p or rtl_pp: the unit
#                                     with cycle probes around every call of wc_rxOne and an
#                                     empty probe pair (data symbol scc_tsc_data), and the
#                                     runtime's TSC=1 build, .lake/efi/x64-tsc/esp.img (and
#                                     stub.efi), which prints both records (calls, least,
#                                     mean, largest, median bucket) when the unit exits.
#                                     Without SCC the unit is board/<unit>_tsc_x64.s with the
#                                     addresses set by setaddr.py; with SCC (an scc-be-x64)
#                                     it is compiled with --be-tsc $(TSC). Without TSC
#                                     nothing changes.
#   make -C Scc/Test/rtl board UNIT=rtl_p TSC=wc_rxOne TSC_BASE=1
#                                     the same timing build of board/rtl_p_tsc_base_x64.s,
#                                     the timing text from the compiler before functions
#                                     with device or cell registers were allocated (they
#                                     fall back to spill-all), into .lake/efi/x64-tsc-base/
#                                     (so both timing images can coexist). Only with
#                                     UNIT=rtl_p, TSC=wc_rxOne and no SCC.
#   make -C Scc/Test/rtl board UNIT=rtl_p TSC=wc_rxOne TSC_ALT=1
#                                     the same timing build of board/rtl_p_tsc_altreg_x64.s
#                                     (OPTIMISED TEXTS above), into .lake/efi/x64-tsc-alt/
#                                     (so it can coexist with the other timing images).
#                                     Only with UNIT=rtl_p, TSC=wc_rxOne, no TSC_BASE and
#                                     no SCC.
#
# Variables:
#   UNIT          rtl_a (default), rtl_b, rtl_c, rtl_d0, rtl_d, rtl_ds, rtl_dw, rtl_dws, rtl_p,
#                 rtl_ps or rtl_pp: `make -C Scc/Test/rtl board UNIT=rtl_d`. rtl_pp is rtl_pp.u
#                 as it is (rtl_p's constants and addresses; every receive buffer back in the
#                 pool once its frame is copied), committed as board/rtl_pp_x64.s. rtl_d0, rtl_ds, rtl_dw
#                 and rtl_dws are rtl_d.u with startReset()/endReset()/linkWaitAn() replaced
#                 (0/0/0, 1/0/0, 0/0/1 and 1/0/1; rtl_d.u is 0/1/0), committed as
#                 board/<image>_x64.s. rtl_p and rtl_ps are rtl_p.u with startReset()/
#                 linkWaitAn() replaced (1/1, as rtl_dws, and 1/0, as rtl_ds), committed as
#                 board/rtl_p_x64.s and board/rtl_ps_x64.s with the default addresses.
#                 rtl_p8125 is rtl_p8125.u (rtl_p.u changed for the RTL8125, its header;
#                 startReset()/linkWaitAn() 1/1), committed as board/rtl_p8125_x64.s, scc's
#                 text with the default addresses, and as board/rtl_p8125_lan_x64.s, scc's text
#                 with two private-range addresses of class C (used when both are 128.x.x.x or
#                 above; one high and one low address needs SCC); its runtime is built with RTL_CHIP=8125
#                 (the stub takes a 10ec:8125 and places the package's blocks for it), into
#                 .lake/efi/x64-rtl8125/. No TSC.
#   MY_IP, PEER_IP  rtl_p, rtl_ps, rtl_pp, rtl_p8125: the unit's IPv4 address and the peer it sends its ARP
#                 request to, dotted quads, four fields 0..255 (default 10.0.2.15 and
#                 10.0.2.2, as in the committed texts; `board` with UNIT=rtl_p8125 takes
#                 no default and stops unless both are given on the command line). Without SCC, setaddr.py rewrites
#                 the committed text: the two constant lines and the granule filler they
#                 move, checked against the assembled text (its header); it stops with a
#                 message when it cannot derive the text. With SCC the unit is compiled with
#                 the addresses and setaddr.py's text is compared with it.
#   SERVE_POLLS, MAX_REPLIES, WAIT_POLLS  rtl_p, rtl_ps, rtl_pp, rtl_p8125, only with SCC: serve's bound in
#                 rounds (default 32000000, about 60 s on the board), the replies after which
#                 serve ends (1..65535, default 1000) and the wait after link up in IntrStatus
#                 reads (default 1600000, about 3 s). Without SCC setting one stops.
#   RTL_FUNCTION  the NIC's bus:device.function (default 02:00.0, the board's port with the
#                 cable; the PCI walk would take 01:00.0 first). Empty: the first 10ec:8168
#                 (10ec:8125 for rtl_p8125).
#   SCC           a compiler with --start (optional). Unset: the committed text
#                 board/$(UNIT)_x64.s, generated by the compiler of the next release with
#                 `scc --host raw --start rtl8168 --arch x64 -I ../ping -I .
#                 -o board/$(UNIT)_x64.s $(UNIT).u`. Set: the unit is compiled
#                 again with it and compared with the committed text (a difference is
#                 reported, the new text is used).
#
# Needs what runtime/efi/build.sh needs (clang, lld-link, nasm, python3, and the untracked
# runtime/efi/stub/unifont_all-17.0.05.hex.gz), plus as and ld for the unit.
# The units print to the serial port and the screen: xid, mac, eri, phy, then
# "link up <speed> <duplex>" and status 0, or "timeout link" and status 10 (hex) after
# at most linkPolls() polls (~30 s on the board with no link). rtl_b.u then prints
# "tx ok <IntrStatus>" and status 0, or its own line and status per failed step. rtl_c.u
# prints MISC, CPlusCmd, RxConfig and TxConfig before the link wait; after it "tally0", ten
# "tx <i> <opts1>", IntrStatus, TxConfig, ChipCmd, "tx ok 3c" and "tally1" (its header).
# Exit codes: the unit's header. rtl_b.u and rtl_c.u write no ERI, EPHY or MAC OCP words
# and load no PHY firmware.

ROOT := $(abspath ../../..)
OUT := $(ROOT)/.lake/board-rtl
RTL_FUNCTION ?= 02:00.0
SCC ?=
UNIT ?= rtl_a
UNIT_ELF := $(OUT)/$(UNIT)
# TSC: a function name: the timing build (above). Without SCC only wc_rxOne, the function
# of the committed texts board/rtl_p_tsc_x64.s and board/rtl_pp_tsc_x64.s.
TSC ?=
TSC_COMMITTED := wc_rxOne
# TSC_BASE=1: the timing text before functions with device or cell registers were allocated.
TSC_BASE ?=
ifneq ($(TSC_BASE),)
ifneq ($(TSC_BASE)|$(UNIT)|$(TSC)|$(SCC),1|rtl_p|wc_rxOne|)
$(error TSC_BASE=1 needs UNIT=rtl_p TSC=wc_rxOne and no SCC (got TSC_BASE=$(TSC_BASE) UNIT=$(UNIT) TSC=$(TSC) SCC=$(SCC)))
endif
endif
# TSC_ALT=1: the timing text of the back end that carries only register copies across labels.
TSC_ALT ?=
ifneq ($(TSC_ALT),)
ifneq ($(TSC_ALT)|$(TSC_BASE)|$(UNIT)|$(TSC)|$(SCC),1||rtl_p|wc_rxOne|)
$(error TSC_ALT=1 needs UNIT=rtl_p TSC=wc_rxOne, no TSC_BASE and no SCC (got TSC_ALT=$(TSC_ALT) TSC_BASE=$(TSC_BASE) UNIT=$(UNIT) TSC=$(TSC) SCC=$(SCC)))
endif
endif
# TSC_SIDE: set when the timing image goes to a directory of its own (TSC_BASE or TSC_ALT).
TSC_SIDE := $(TSC_BASE)$(TSC_ALT)
# rtl_p8125: the stub's RTL8125 build (runtime/efi/build.sh RTL_CHIP=8125).
RTL_CHIP := $(if $(filter rtl_p8125,$(UNIT)),8125,8168)
ifeq ($(RTL_CHIP),8125)
ifneq ($(TSC),)
$(error TSC: not with UNIT=$(UNIT))
endif
endif
EFI := $(ROOT)/.lake/efi/x64$(if $(TSC),-tsc)$(if $(TSC_BASE),-base)$(if $(TSC_ALT),-alt)$(if $(filter 8125,$(RTL_CHIP)),-rtl8125)
TSCFLAG := $(if $(TSC),--be-tsc $(TSC))

.PHONY: board unit sums timing clean FORCE

# TSC_BASE, TSC_ALT: build.sh writes .lake/efi/x64-tsc; that image is set aside meanwhile and
# the new one renamed to .lake/efi/x64-tsc-base or .lake/efi/x64-tsc-alt.
board: unit
	@if [ "$${DMAR_FORCE_REGISTER_INVAL:-0}" != 0 ]; then \
	  echo "board: DMAR_FORCE_REGISTER_INVAL is a QEMU test build, never for the board" >&2; exit 2; fi
	$(if $(TSC_SIDE),t=$(ROOT)/.lake/efi/x64-tsc; rm -rf $$t.keep $(EFI); \
	  if [ -d $$t ]; then mv $$t $$t.keep; fi;) \
	RAW_UNIT=$(UNIT_ELF) RAW_UNIT_START=rtl8168 RTL_FUNCTION=$(RTL_FUNCTION) \
	  RTL_CHIP=$(RTL_CHIP) TSC=$(if $(TSC),1,0) bash $(ROOT)/runtime/efi/build.sh x64 \
	$(if $(TSC_SIDE),; r=$$?; if [ $$r = 0 ]; then mv $$t $(EFI); else rm -rf $$t; fi; \
	  if [ -d $$t.keep ]; then mv $$t.keep $$t; fi; exit $$r)
	@$(MAKE) --no-print-directory sums

# The board image for rtl_p8125 takes its addresses from the command line only, so that a
# forgotten one cannot put the QEMU default into it.
ifneq ($(filter board,$(or $(MAKECMDGOALS),$(.DEFAULT_GOAL))),)
ifeq ($(UNIT),rtl_p8125)
ifneq ($(origin MY_IP)|$(origin PEER_IP),command line|command line)
$(error board UNIT=rtl_p8125: give MY_IP= and PEER_IP= on the command line (the 10.0.2.x defaults are for QEMU))
endif
endif
endif

unit: $(UNIT_ELF)
	python3 board/rawcheck.py x64 $(UNIT_ELF) - $(OUT)/$(UNIT).s \
	  board/raw.ld > $(OUT)/rawcheck.txt
	@echo "rawcheck: ok ($(OUT)/rawcheck.txt)"

# The source of a unit: rtl_d0, rtl_ds, rtl_dw and rtl_dws are rtl_d.u with its two reset
# constants and its link wait constant set.
RESETS_rtl_d0 := 0 0 0
RESETS_rtl_ds := 1 0 0
RESETS_rtl_dw := 0 0 1
RESETS_rtl_dws := 1 0 1
# The rtl_p images: rtl_p.u with startReset() and linkWaitAn() set, and its addresses and
# counts.
PING_rtl_p := 1 1
PING_rtl_ps := 1 0
PING_rtl_pp := 1 1
PING_rtl_p8125 := 1 1
# rtl_pp is rtl_pp.u, which has an eighth constant, rxKeep() (0: rtl_pp.u as it is).
KEEP_rtl_pp := 0
PSRC := $(if $(KEEP_$(UNIT)),rtl_pp.u,$(if $(filter 8125,$(RTL_CHIP)),rtl_p8125.u,rtl_p.u))
PCONSTS := $(if $(KEEP_$(UNIT)),8,7)
MY_IP ?= 10.0.2.15
PEER_IP ?= 10.0.2.2
SERVE_POLLS ?= 32000000
MAX_REPLIES ?= 1000
WAIT_POLLS ?= 1600000
# Those of the counts set on the command line or in the environment (they need SCC).
COUNTS_SET := $(if $(PING_$(UNIT)),$(strip $(foreach v,SERVE_POLLS MAX_REPLIES WAIT_POLLS,$(if $(filter-out undefined file default,$(origin $(v))),$(v)))))
# A dotted quad as a number, or status 1 when it is not four fields 0..255.
IPNUM = awk -v v='$(1)' 'BEGIN { n = split(v, f, "."); x = 0; if (n != 4) exit 1; \
	  for (i = 1; i <= 4; i++) { if (f[i] !~ /^[0-9]+$$/ || f[i] + 0 > 255) exit 1; \
	  x = x * 256 + f[i] }; printf "%.0f\n", x }'
# A decimal count in lo..hi, or status 1.
COUNT = awk -v v='$(1)' 'BEGIN { if (v !~ /^[0-9]+$$/ || v + 0 < $(2) || v + 0 > $(3)) exit 1; \
	  printf "%.0f\n", v }'
SRC := $(if $(RESETS_$(UNIT))$(PING_$(UNIT)),$(OUT)/$(UNIT).u,$(UNIT).u)

ifneq ($(PING_$(UNIT)),)
$(OUT)/$(UNIT).u: $(PSRC) FORCE
	mkdir -p $(OUT)
	my=$$($(call IPNUM,$(MY_IP))) || { echo "MY_IP: not a dotted quad: $(MY_IP)" >&2; exit 2; }; \
	peer=$$($(call IPNUM,$(PEER_IP))) || { echo "PEER_IP: not a dotted quad: $(PEER_IP)" >&2; exit 2; }; \
	sp=$$($(call COUNT,$(SERVE_POLLS),1,4294967295)) || { echo "SERVE_POLLS: not a count 1..4294967295: $(SERVE_POLLS)" >&2; exit 2; }; \
	mr=$$($(call COUNT,$(MAX_REPLIES),1,65535)) || { echo "MAX_REPLIES: not a count 1..65535: $(MAX_REPLIES)" >&2; exit 2; }; \
	wp=$$($(call COUNT,$(WAIT_POLLS),0,4294967295)) || { echo "WAIT_POLLS: not a count 0..4294967295: $(WAIT_POLLS)" >&2; exit 2; }; \
	set -- $(PING_$(UNIT)); awk -v S=$$1 -v W=$$2 -v M=$$my -v P=$$peer -v SP=$$sp -v R=$$mr -v WP=$$wp \
	  -v K=$(KEEP_$(UNIT)) -v NC=$(PCONSTS) \
	  '/^def (startReset|linkWaitAn|myIp|peerIp|servePolls|maxReplies|waitPolls|rxKeep)\(/ { \
	     x = $$2; sub(/\(.*/, "", x); v["startReset"] = S; v["linkWaitAn"] = W; v["myIp"] = M; \
	     v["peerIp"] = P; v["servePolls"] = SP; v["maxReplies"] = R; v["waitPolls"] = WP; \
	     v["rxKeep"] = K; \
	     print; getline; if ($$0 !~ /^  ret [0-9]+$$/) exit 3; print "  ret " v[x]; c[x]++; next } \
	   { print } END { if (length(c) != NC) exit 3; for (x in c) if (c[x] != 1) exit 3 }' \
	  $(PSRC) > $@ || { echo "$(PSRC): a constant's definition is not as expected" >&2; rm -f $@; exit 2; }

# Without SCC: the committed text with the addresses set by setaddr.py.  With SCC: compiled;
# with no count set, setaddr.py's text must equal it (a difference is reported).
# TSC: the probed text, board/<unit>_tsc_x64.s (TSC=wc_rxOne), the same way.
# rtl_p8125 with both addresses at or above 2^31 (first field 128 or more, as on a LAN):
# board/rtl_p8125_lan_x64.s, the same unit compiled with such addresses, whose constant lines
# are already movabsq, so setaddr.py only rewrites the immediates. (The default text's
# granule has no filler left for the longer lines.)
HIGH_IP = $(shell awk -v v='$(1)' 'BEGIN { split(v, f, "."); if (f[1] + 0 >= 128) print "y" }')
LAN_S := $(if $(filter rtl_p8125,$(UNIT)),$(if $(call HIGH_IP,$(MY_IP)),$(if $(call HIGH_IP,$(PEER_IP)),_lan)))
BOARD_S := board/$(UNIT)$(LAN_S)$(if $(TSC),_tsc$(if $(TSC_BASE),_base)$(if $(TSC_ALT),_altreg))_x64.s
SA_OK := $(if $(TSC),$(filter $(TSC_COMMITTED),$(TSC)),y)
$(OUT)/$(UNIT).s: $(if $(SA_OK),$(BOARD_S)) setaddr.py FORCE
	mkdir -p $(OUT)
	if [ -n "$(SCC)" ]; then \
	  $(MAKE) --no-print-directory $(SRC) && \
	  $(SCC) $(TSCFLAG) --host raw --start rtl8168 --arch x64 -I ../ping -I . -o $@ $(SRC) && \
	  { [ -n "$(COUNTS_SET)" ] || [ -z "$(SA_OK)" ] || \
	    { python3 setaddr.py $(BOARD_S) $@.sa $(MY_IP) $(PEER_IP) && cmp -s $@ $@.sa; } || \
	    echo "note: setaddr.py gives a text other than $(SCC)'s; using $(SCC)'s"; }; \
	elif [ -z "$(SA_OK)" ]; then \
	  echo "TSC=$(TSC): set without SCC (the committed probed texts are for $(TSC_COMMITTED))" >&2; \
	  exit 2; \
	elif [ -n "$(COUNTS_SET)" ]; then \
	  echo "$(COUNTS_SET): set without SCC (the committed text $(BOARD_S) has the defaults)" >&2; \
	  exit 2; \
	else python3 setaddr.py $(BOARD_S) $@ '$(MY_IP)' '$(PEER_IP)'; fi
else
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
	  $(SCC) $(TSCFLAG) --host raw --start rtl8168 --arch x64 -I ../ping -I . -o $@ $(SRC) && \
	  { cmp -s $@ board/$(UNIT)_x64.s || echo "note: $(SCC) gives a text other than board/$(UNIT)_x64.s; using it"; }; \
	elif [ -n "$(TSC)" ]; then \
	  echo "TSC: set without SCC (the probes need scc-be-x64 --be-tsc)" >&2; exit 2; \
	else cp board/$(UNIT)_x64.s $@; fi
endif

$(UNIT_ELF): $(OUT)/$(UNIT).s
	as -o $(OUT)/$(UNIT).o $<
	ld -static -T board/raw.ld -z max-page-size=65536 -z noexecstack \
	  -o $@ $(OUT)/$(UNIT).o

# The timing image does not run the unit, but build.sh needs one (RAW_UNIT is
# required for x64 and loader-checked): the same unit as board's.
timing: unit
	RAW_UNIT=$(UNIT_ELF) DEVMEM_TIMING=1 LEND_MODE=vouched RAW_UNIT_START=rtl8168 \
	  RTL_FUNCTION=$(RTL_FUNCTION) TSC=0 bash $(ROOT)/runtime/efi/build.sh x64
	@cd $(ROOT) && sha256sum .lake/efi/x64-timing-vouched/stub.efi .lake/efi/x64-timing-vouched/esp.img

sums:
	@cd $(ROOT) && sha256sum .lake/board-rtl/$(UNIT) $(if $(wildcard $(EFI)/stub.efi),$(EFI:$(ROOT)/%=%)/stub.efi $(EFI:$(ROOT)/%=%)/esp.img)

clean:
	rm -rf $(OUT)

FORCE:
