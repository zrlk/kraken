/*
 * Kraken EFI stub, x86-64: IMG-B, hash-checked blobs from the boot storage
 * (build.sh IMGB=1; tools/imgb/README.md). Without IMGB=1 nothing here is
 * compiled and the hooks below are empty, so no object changes.
 *
 * The runtime holds no table of blobs. A unit states each blob it needs as
 * a constant (NAME, H, n): an 8.3 file name under \EFI\KRAKEN, the file's
 * SHA-256 and its size. ImgbBlob compares them with what the capture
 * recorded and refuses on any difference. It never hashes and never loads
 * anyway.
 *
 * - ImgbCapture (InitPlatform's success path, before ExitBootServices, the
 *   boot CPU): the stub's own LoadedImage, its device's SimpleFileSystem,
 *   \EFI\KRAKEN. For each entry, in the directory's order: "." and ".."
 *   skipped; a subdirectory or a name that is not plain 8.3 refused (C2);
 *   the size from the directory entry checked against IMGB_MAX_FILES and
 *   IMGB_MAX_BYTES before any allocation (C1; over either, the rest of the
 *   set is refused too); an empty file refused; EfiLoaderData pages for
 *   exactly the size; Read; a short read refused (C3); then the bytes hashed
 *   once. The index (name, size, digest, frames) lives in its own
 *   EfiLoaderData page, allocated before the files. A failure is never
 *   fatal: one screen line, and the files not captured are "missing".
 * - ImgbSeal (Handoff, after MirrorLowerHalf and SetWriteProtect, before
 *   MapRuntimeStartImage and WakeupAPs): every captured page and the index
 *   made read-only at its own address, and execute-disable on a CPU with NX
 *   (SetPageReadOnlyNoExecute: a 4 KB leaf, a firmware large page around it
 *   split with its flags kept, the translation and the memory type left as
 *   the firmware's). CR0.WP is set, so CPL 0 code cannot write it. If any of
 *   these pages is not mapped, no leaf changes and the check refuses it.
 *   Then the check: every leaf present, read-only and mapping its page, the
 *   same through all eight colour aliases, no page in the device-memory
 *   pool, every page EfiLoaderData in the memory map. If all pass, the
 *   post-seal re-hash: every captured file hashed again through its now
 *   read-only identity address and compared with its capture digest ("imgb:
 *   seal refused: <NAME> changed since capture, ..." for each that differs;
 *   one totals line with the tsc ticks). Only if that passes too is the
 *   sealed flag set; until then, or if any fails (one line, "imgb: seal
 *   refused: <page> <why>"), ImgbBlob refuses everything as "unsealed".
 * - ImgbApCheck (every AP, at start-up): CR0.WP set and CR3 the root the
 *   boot CPU sealed under. The APs share that root, so its leaves are the
 *   ones the seal checked; the first AP to get here walks them once more.
 *   Any failure is one line and the flag back to 0 for good. ImgbBlob
 *   serves nothing until every started AP has passed (gCpuCount - 1 of
 *   them; on one CPU, none).
 *
 * No PANIC or assert: every failure is a refusal line.
 */
#ifndef KRAKEN_EFI_IMGB_X64_H_
#define KRAKEN_EFI_IMGB_X64_H_

#if defined(KRAKEN_IMGB) && KRAKEN_IMGB
#include <efi.h>
#include <stdint.h>  // clang's own header

/* Captures \EFI\KRAKEN (above). Pre-ExitBootServices, the boot CPU, once. */
void ImgbCapture(EFI_SYSTEM_TABLE* system_table);
/* Seals the captured pages and the index (above). Handoff, the boot CPU, once. */
void ImgbSeal();
/* The AP side of the seal check (above). Each AP at start-up. */
void ImgbApCheck();
/* Whether every started AP has run ImgbApCheck, passed or not. Any CPU. */
bool ImgbApsChecked();
/* The n bytes of the captured file NAME if its size is n and its digest h,
   read-only, at their identity address; otherwise nullptr after one line,
   "imgb: <NAME> refused: <unsealed|missing|size|hash>, want <sha8> got
   <sha8>". Any CPU, after ImgbSeal. */
const uint8_t* ImgbBlob(const char* name, const uint8_t h[32], uint64_t n);
#if defined(KRAKEN_IMGB_SELFTEST) && KRAKEN_IMGB_SELFTEST
/* The index's first page and the first captured file's first page (0 if
   none): for the self-test's stores (imgb_selftest_x64.cc). */
void ImgbTestPages(uint64_t* index_page, uint64_t* file_page);
/* The self-test (imgb_selftest_x64.cc): on the boot CPU before the unit
   (with the virtio-net function handed out, if any, for the DMA row), and
   on the AP that runs ImgbApCheck. */
struct VirtioNetFn;
void ImgbSelfTest(bool have_nic, const VirtioNetFn* nic);
void ImgbSelfTestAp();
#define KRAKEN_IMGB_TEST(have_nic, nic) ImgbSelfTest((have_nic), &(nic));
#else
#define KRAKEN_IMGB_TEST(have_nic, nic)
#endif
#define KRAKEN_IMGB_CAPTURE(st) ImgbCapture(st);
#define KRAKEN_IMGB_SEAL() ImgbSeal();
#define KRAKEN_IMGB_AP() ImgbApCheck();
#else
#define KRAKEN_IMGB_CAPTURE(st)
#define KRAKEN_IMGB_SEAL()
#define KRAKEN_IMGB_AP()
#define KRAKEN_IMGB_TEST(have_nic, nic)
#endif

#endif  // KRAKEN_EFI_IMGB_X64_H_
