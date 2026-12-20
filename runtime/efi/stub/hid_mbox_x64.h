/*
 * Kraken EFI stub, x86-64: the HID mailbox of the cursor test image
 * (BOARD_HID_MBOX=1, build.sh). Test code only: the xHCI test unit's HID
 * report lines ("usb: hidgo", "usb: hrep", "usb: hdat"), seen by
 * scc_rt_print, are published into one cell that the display's vblank
 * handler reads.
 *
 * The cell: pos = X sum mod 2^24 | Y sum mod 2^24 << 24 | buttons << 48 |
 * mouse reports mod 256 << 56, one OrdStore64 by the writer, one OrdLoad64
 * by the reader. Keys (press edges, usage | modifiers << 8) go into a ring
 * of kHidMboxKeys words: the writer stores the entry, then khead (both
 * OrdStore32); the reader loads khead, the entries, then khead again, and
 * drops (counts) every entry t with t + kHidMboxKeys <= the second khead,
 * since the writer may have begun overwriting it. So at most
 * kHidMboxKeys - 1 entries are delivered safely per read.
 *
 * One writer: HidMboxTap, from SccRtPrint (the unit's main thread is the
 * only caller in this image; a second caller is refused by a CasTry32 flag
 * and counted). Two readers, each with its own private state: the pointer
 * reader (the cursor's vblank handler: HidMboxMotion) and the one key reader
 * (the console: HidMboxKeyFrame once per frame, then HidMboxKey until 0).
 * Either may interrupt the writer on its CPU or run on another. Stores are not reordered with
 * other stores nor loads with other loads (Intel SDM Vol. 3A 11.2.2, as runtime_x64.cc cites), and
 * the ord routines are opaque NASM objects (no LTO), so the call order is
 * the access order.
 */
#ifndef KRAKEN_EFI_HID_MBOX_X64_H_
#define KRAKEN_EFI_HID_MBOX_X64_H_

#include <stdint.h>  // clang's own header

constexpr uint32_t kHidMboxKeys = 12;

// The writer: one scc_rt_print text (p, n bytes).
void HidMboxTap(const uint8_t* p, uint64_t n);
// True for a line SccRtPrint keeps off the screen in this image ("usb: hrep",
// "usb: hdat"); the serial frame keeps it.
bool HidMboxQuiet(const uint8_t* p, uint64_t n);
// The reader, once per vblank: the motion since the last call (from the
// sums) and the buttons now; 1 if a mouse report came since the last call.
uint32_t HidMboxMotion(int32_t* dx, int32_t* dy, uint32_t* buttons);
// The key reader, once per frame (KSTALL counts these), before HidMboxKey.
void HidMboxKeyFrame();
// The key reader: the next key (usage | modifiers << 8); 1 and *key, or 0
// when none is left this frame.
uint32_t HidMboxKey(uint32_t* key);
// The key reader: keys dropped so far (lapped in the ring).
uint32_t HidMboxKeyDrops();
// A key's US-layout character (usages 04h-38h, shift honoured), or 0.
uint32_t HidMboxKeyAscii(uint32_t key);
// The end line, at the unit's exit: "hidmbox: ..." with the counts.
void HidMboxReport();

#endif  // KRAKEN_EFI_HID_MBOX_X64_H_
