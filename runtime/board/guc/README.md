# GuC board kit: the board's GuC firmware against gfxdev's model

`make` (clang, lld-link, python3, mkfs.fat) builds build/guc_board.efi, an x86-64 UEFI application, and
build/esp.img, a FAT ESP with /EFI/BOOT/BOOTX64.EFI. No firmware is in the kit: you copy the board's own blob.
The image runs the GuC sequence of gfxdev's test guest (GuC load, CT, one copy-engine context) with the real
blob, prints the blob's CSS header (GUCCSS), the load status (GUCSTATUS) and only the lines where the GuC
message trace differs from gfxdev's (GUCTRACE, guc_trace.exp). Output: the firmware console and COM1.
The load follows Linux 7.4 for this device: RP0 requested for the load (GUCFREQ), the ADS as Linux builds it
with the firmware's private data (GUCADS), the six GuC parameters (GUCPARAM), a wait of up to 20 s that prints
every GUC_STATUS change with the time (GUCWAIT) and Linux's load-failure lines (GUCLOAD).

It writes no display register, no GGTT entry outside its own range, no disk and no NVRAM. Before any GT write it prints BAR0, the GOP framebuffer,
plane 1A and the GuC/HuC/WOPCM status and waits for a key; it stops (`STOP ...`, nothing written) if the blob
is missing, if 0x04000000-0x051fffff or 0x05200000-0x05bfffff cannot be allocated, or if the GuC WOPCM is
already locked. At the end
it resets the GuC and the copy engine and restores what it changed. Secure Boot must be off.
**WOPCM rule.** A GuC load locks the WOPCM registers until reset, and a warm reboot may not clear them:
power off fully (wait 10 s) after Linux loaded the GuC and before booting the stick, and again after the run
before booting Linux.

Steps: (1) `make`; `sudo dd if=build/esp.img of=/dev/sdX bs=1M conv=fsync` (sdX = the stick, `lsblk`).
(2) On the board under Linux: `sudo dmesg | grep -i 'guc firmware'` (expect tgl_guc_70.bin 70.49.4); mount the
stick, `mkdir kraken`, copy /lib/firmware/i915/tgl_guc_70.bin (or `zstd -d` its .zst) to kraken/guc.bin; unmount;
optionally also the HuC, uncompressed: `zstd -d /lib/firmware/i915/tgl_huc.bin.zst -o kraken/huc.bin` (the
image uploads it before each GuC load, as Linux does; without it the run is the same as before);
`sudo poweroff`. (3) Wait 10 s, power on, boot the stick from the firmware boot menu; photograph the screen,
press a key; photograph all lines at the end; at "Press D to draw" press D (any other key skips), then
photograph the screen (blocks and the GUCDRAW legend) and press a key; press a key, power off fully.
**Drawing.** After the comparison the screen is cleared, the legend printed, and the copy engine fills nine
160x160 px blocks (red, green, blue / white, yellow, cyan / magenta, orange, grey, 32 px black gaps) at the
bottom centre of plane 1A through the GuC; nothing is printed until the key (the firmware console scrolls by
copying the screen). It writes
into the plane's pages through its own PPGTT mapping; `GUCDRAW` lines give the plane format, the byte order,
and per block x, y, w, h, the dword and the colour expected on screen. A CAT error prints the fault registers
and falls back to a CPU copy into the GOP framebuffer (`GUCDRAW FALLBACK`).
Pass line: `GUCBOARD GuC back in reset: GUC_STATUS ...` then `GUCBOARD DONE`. Differences and FAIL lines are
the result, not a failed run.

The sources are copies of tools/gfxdev's test/board/efi.c and test/guest/ files; the QEMU tests live there.
