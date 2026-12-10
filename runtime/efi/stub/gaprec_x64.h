// The kernel-side gap and cost recorder (GAP_REC=1 for build.sh; untrusted,
// a timing build; x64 only).
//
// What it measures, per device (the owner index of the lendable buffer, bits
// 3-5 of its state word, devmem_x64.h): the take_back calls of a driver are
// its service points, so
//   h1   the gap between successive take_backs;
//   h2'  T(devmap_o) - T(take_back) - print ticks in between: a reply's
//        receive-to-transmit-ready cost (take_back, the frame checks, the
//        reply built in place), with no wait in it;
//   h2   T(lend back) - T(take_back) - print ticks in between, for frames
//        that did not park in between (those are counted);
// and for the unit: h3 the cost of each print and h4 the wake latency,
// T(park returns) - T(the last unpark). Each is a count, a sum, the least,
// the largest (with the take_back count at the time) and 64 log2 buckets
// (bucket b counts the values v with bsr(v | 1) = b). Counts: take_backs,
// devmap_os, lend-backs by the leaf entry and by the full entry, frames that
// parked between take_back and lend back, prints, parks, unparks.
//
// Where: the leaf entries of slots 22, 23 and 20 (devmem_x64.cc) splice in
// the assembler text KRAKEN_GAPREC_ASM_22/23/20 after their state store, and
// slot 4's entry (unpark, runtime_x64.cc) KRAKEN_GAPREC_ASM_4 before its store;
// the full routines, SccRtPrint, SccRtPark, SccRtUnpark and the unit's exit
// call the functions below through KRAKEN_GAPREC_HOOK(...), appended to lines
// that exist without them. Without GAP_REC=1 build.sh defines the hook macro
// empty and the three texts as "", and does not include this header, so the
// objects (and their __LINE__ strings) are those of a runtime without them.
//
// The leaf texts use rax, rcx, rdx and r11 (rdtsc writes rdx; unpark's text
// only rax and rdx, so it stays fit for handler context), never the
// argument registers, the stack or the TCB: rdx is caller-saved at every
// call site of a unit (the full entries return in rax and rdx). A unit has
// one driver thread today, so the "current frame" that print and park
// charge, and the last unpark stamp, are single globals; with two drivers
// they become per CPU and per thread (L4).
#pragma once
#include <stdint.h>

// The record of one device: word offsets used by the leaf texts.
//   0 last take_back TSC, 1 the open frame's take_back TSC (0: none),
//   2 print ticks inside the open frame, 3 flags (bit 0: devmap_o sampled,
//   bit 1: parked), 4 take_backs, 5 devmap_os, 6 leaf lend-backs,
//   7 full lend-backs, 8 frames that parked, 9-15 spare; then the
//   histograms h1 at byte 128, h2' at 704, h2 at 1280 (72 words each).
struct GapHist {
  uint64_t count, sum, not_least, largest, largest_at;
  uint64_t bucket[64];
  uint64_t pad[3];
};
struct GapDev {
  uint64_t last, open, inside, flags, takes, devmaps, lend_leaf, lend_full, parked;
  uint64_t spare[7];
  GapHist h1, h2c, h2;
  uint64_t pad2[24];
};
static_assert(sizeof(GapHist) == 576 && sizeof(GapDev) == 2048, "the leaf texts' layout");
constexpr int kGapDevices = 8;
extern "C" GapDev gGapRec[kGapDevices];
extern "C" GapDev* gGapRecCur;
// The last unpark's TSC and the unpark count (slot 4's entry writes them).
extern "C" uint64_t gGapLastUnpark, gGapUnparks;

// Full-entry counterparts of the leaf texts (q: the buffer's cells).
void GapRecTakeBack(uint64_t q);
void GapRecDevmapO(uint64_t q);
void GapRecLend(uint64_t q);
// SccRtPrint: the TSC at entry, then the print's end.
uint64_t GapRecNow();
void GapRecPrint(uint64_t t0);
void GapRecParkEntry();
void GapRecWake();
void GapRecUnpark();
// At the unit's exit (ExitOnKernelStack): the screen rows.
void GapRecReport();

// The leaf texts. GAPREC_REC: rcx := &gGapRec[(rax & 56) >> 3], from the
// state word just stored; GAPREC_NOW: rax := TSC; GAPREC_HIST(off): the value
// in rax into the histogram at byte off of the record in rcx.
#define GAPREC_S2(x) #x
#define GAPREC_S(x) GAPREC_S2(x)
#define GAPREC_REC \
  "  andl $56, %eax\n  shlq $8, %rax\n  leaq gGapRec(%rip), %rcx\n  addq %rax, %rcx\n"
#define GAPREC_NOW "  rdtsc\n  shlq $32, %rdx\n  orq %rdx, %rax\n"
#define GAPREC_HIST(off)                                                          \
  "  incq " GAPREC_S(off) "(%rcx)\n  addq %rax, " GAPREC_S(off) "+8(%rcx)\n"      \
  "  movq %rax, %rdx\n  notq %rdx\n  cmpq " GAPREC_S(off) "+16(%rcx), %rdx\n"     \
  "  jbe 71f\n  movq %rdx, " GAPREC_S(off) "+16(%rcx)\n71:\n"                     \
  "  cmpq " GAPREC_S(off) "+24(%rcx), %rax\n  jbe 72f\n"                          \
  "  movq %rax, " GAPREC_S(off) "+24(%rcx)\n  movq 32(%rcx), %rdx\n"              \
  "  movq %rdx, " GAPREC_S(off) "+32(%rcx)\n72:\n"                                \
  "  movq %rax, %rdx\n  orq $1, %rdx\n  bsrq %rdx, %rdx\n"                        \
  "  incq " GAPREC_S(off) "+40(%rcx,%rdx,8)\n"
// take_back: gap since the last one (none for the first), a new open frame.
#define KRAKEN_GAPREC_ASM_22                                                      \
  GAPREC_REC "  movq %rcx, gGapRecCur(%rip)\n" GAPREC_NOW                         \
  "  movq (%rcx), %rdx\n  movq %rax, (%rcx)\n  movq %rax, 8(%rcx)\n"              \
  "  movq $0, 16(%rcx)\n  movq $0, 24(%rcx)\n  incq 32(%rcx)\n"                   \
  "  testq %rdx, %rdx\n  jz 79f\n  subq %rdx, %rax\n" GAPREC_HIST(128) "79:\n"
// devmap_o: the open frame's first devmap_o gives h2'.
#define KRAKEN_GAPREC_ASM_23                                                      \
  GAPREC_REC GAPREC_NOW "  incq 40(%rcx)\n  cmpq $0, 8(%rcx)\n  je 79f\n"         \
  "  btsq $0, 24(%rcx)\n  jc 79f\n  subq 8(%rcx), %rax\n  subq 16(%rcx), %rax\n"  \
  GAPREC_HIST(704) "79:\n"
// unpark (slot 4, also from handlers): the stamp and the count, nothing else.
#define KRAKEN_GAPREC_ASM_4 \
  GAPREC_NOW "  movq %rax, gGapLastUnpark(%rip)\n  incq gGapUnparks(%rip)\n"
// lend (leaf): the open frame ends; h2 unless it parked.
#define KRAKEN_GAPREC_ASM_20                                                      \
  GAPREC_REC GAPREC_NOW "  incq 48(%rcx)\n  cmpq $0, 8(%rcx)\n  je 79f\n"         \
  "  btq $1, 24(%rcx)\n  jnc 78f\n  incq 64(%rcx)\n  jmp 77f\n78:\n"              \
  "  subq 8(%rcx), %rax\n  subq 16(%rcx), %rax\n" GAPREC_HIST(1280)               \
  "77:\n  movq $0, 8(%rcx)\n79:\n"
