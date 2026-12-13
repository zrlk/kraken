/*
 * Kraken EFI stub, AArch64 part (see stub.cc): InitPlatform, the
 * framebuffer's Normal Non-cacheable mapping and the final halt.
 */
#include "start.h"  // compiled for its layout checks; not used yet
#include "stub.h"
#include "debug.h"

#define READ_SYSREG(name)                              \
  ({                                                   \
    uint64_t v_;                                       \
    __asm__ volatile("mrs %0, " #name : "=r"(v_));     \
    v_;                                                \
  })

/* NASM has no AArch64 target: the halt loop is inline asm. */
void halt_forever() {
  __asm__ volatile("msr daifset, #0xf" ::: "memory");
  for (;;) __asm__ volatile("wfi" ::: "memory");
}

/* No MMU setup on AArch64 yet. */
EFI_STATUS InitMMU([[maybe_unused]] EFI_MEMORY_DESCRIPTOR* map,
                   [[maybe_unused]] UINTN memory_map_size,
                   [[maybe_unused]] UINTN descriptor_size,
                   [[maybe_unused]] uint64_t bootstrap_length) {
  return EFI_SUCCESS;
}

/* The platform requirement for 16-byte atomic accesses: FEAT_LSE2,
   ID_AA64MMFR2_EL1.AT (bits 35:32) nonzero, under which a 16-byte aligned
   LDP/STP is single-copy atomic. Refused before ExitBootServices, while the
   firmware console still prints. */
static EFI_STATUS CheckAtomic16(EFI_SYSTEM_TABLE* st) {
  if (((READ_SYSREG(id_aa64mmfr2_el1) >> 32) & 0xF) == 0) {
    EFIConOut(st, u"CPU refused: no FEAT_LSE2 (16-byte atomic accesses are required)\r\n");
    return EFI_UNSUPPORTED;
  }
  return EFI_SUCCESS;
}

EFI_STATUS InitPlatform(EFI_SYSTEM_TABLE* st, uint64_t* bootstrap_length) {
  *bootstrap_length = 0;
  auto s16 = CheckAtomic16(st);
  if (EFI_ERROR(s16)) {
    return s16;
  }
#ifdef KRAKEN_FB_SELFTEST
  /* After ExitBootServices this image has no serial output: what
     runtime/efi/qemu_fbtest.py needs to find and check the mapping. */
  EFIConOut(st, u"fbtest a64 base ");
  EFIConOut(st, reinterpret_cast<uint64_t>(video_base));
  EFIConOut(st, u" size ");
  EFIConOut(st, video_size);
  EFIConOut(st, u" ttbr0 ");
  EFIConOut(st, READ_SYSREG(ttbr0_el1));
  EFIConOut(st, u" tcr ");
  EFIConOut(st, READ_SYSREG(tcr_el1));
  EFIConOut(st, u" mair ");
  EFIConOut(st, READ_SYSREG(mair_el1));
  EFIConOut(st, u"\r\n");
#endif
  return EFI_SUCCESS;
}

/* Normal memory, Inner and Outer Non-cacheable: the MAIR attribute byte
   0b0100'0100 (Arm ARM D24.2.126, MAIR_EL1.Attr<n>). */
constexpr uint64_t kMairNormalNc = 0x44;
/* Stage 1 descriptor fields, 4 KB granule (Arm ARM D8.3): the output
   address bits 47:12, bit 0 valid, bit 1 table (levels 0-2) or page
   (level 3; a level 1 or 2 descriptor with bit 1 clear is a block),
   AttrIndx (4:2). */
constexpr uint64_t kOutputAddress = 0x0000FFFFFFFFF000ULL;
constexpr uint64_t kAttrIndxMask = 7ULL << 2;

/* The leaf descriptor (page or block) that maps va in the firmware's
   TTBR0_EL1 tables, and the size it maps; nullptr if va is not mapped. */
static uint64_t* LeafDescriptor(uint64_t va, uint64_t tcr, uint64_t* size) {
  uint64_t t0sz = tcr & 63;
  int level = t0sz <= 24 ? 0 : t0sz <= 33 ? 1 : 2;  // 4 KB granule
  auto* table = reinterpret_cast<uint64_t*>(READ_SYSREG(ttbr0_el1) & kOutputAddress);
  for (;; ++level) {
    uint64_t* d = &table[(va >> (12 + 9 * (3 - level))) & 511];
    *size = 1ULL << (12 + 9 * (3 - level));
    if ((*d & 1) == 0) return nullptr;
    if (level == 3) return (*d & 2) ? d : nullptr;
    if ((*d & 2) == 0) return level == 0 ? nullptr : d;  // a block
    table = reinterpret_cast<uint64_t*>(*d & kOutputAddress);
  }
}

/* Remaps the framebuffer Normal Non-cacheable (the AArch64 counterpart of
   x64's write-combining: stores may merge, nothing is cached), in place,
   in the firmware's tables, which this CPU, the only one running, keeps
   using. Refuses (panics) unless: EL1 with the MMU on, a 4 KB TTBR0
   granule, a MAIR_EL1 attribute that already is Normal Non-cacheable
   (changing MAIR could change the type of existing mappings), and the
   framebuffer identity-mapped by pages, or by blocks that lie entirely
   inside it (a block that also maps other memory would have to be split,
   by break-before-make on the whole block, which may hold this code or its
   stack: refused).

   Each descriptor changes by the break-before-make sequence of Arm ARM
   D8.17.1 (rule RDDMVT), required for a change of memory type: invalid
   entry, DSB, broadcast TLB invalidation by VA, DSB, new entry, DSB; then
   ISB. Lines the firmware left in the caches through the old Normal
   Write-Back mapping are then cleaned and invalidated by VA to the point
   of coherency; VA-based cache maintenance acts on the caches whatever the
   memory type of the mapping used (Arm ARM D7.5.9.14). */
static void MapFramebufferNonCacheable() {
  if (READ_SYSREG(CurrentEL) != (1 << 2)) PANIC("not at EL1");
  if ((READ_SYSREG(sctlr_el1) & 1) == 0) PANIC("MMU off");
  uint64_t tcr = READ_SYSREG(tcr_el1);
  if (((tcr >> 14) & 3) != 0) PANIC("TTBR0 granule is not 4 KB");
  uint64_t mair = READ_SYSREG(mair_el1);
  uint64_t nc = 8;
  for (uint64_t i = 0; i < 8; ++i) {
    if (((mair >> (8 * i)) & 0xFF) == kMairNormalNc) {
      nc = i;
      break;
    }
  }
  if (nc == 8) PANIC("MAIR_EL1 has no Normal Non-cacheable attribute");
  uint64_t first = reinterpret_cast<uint64_t>(video_base) & ~0xFFFULL;
  uint64_t end = (reinterpret_cast<uint64_t>(video_base) + video_size + 0xFFF) & ~0xFFFULL;
  if (end > (1ULL << (64 - (tcr & 63)))) PANIC("framebuffer outside TTBR0");
  uint64_t size;
  for (uint64_t va = first; va < end; va += size) {
    uint64_t* d = LeafDescriptor(va, tcr, &size);
    if (d == nullptr) PANIC("framebuffer page not mapped");
    if ((va & (size - 1)) != 0 || va + size > end) {
      PANIC("framebuffer shares a block mapping with other memory");
    }
    if ((*d & kOutputAddress & ~(size - 1)) != va) {
      PANIC("framebuffer not identity-mapped");
    }
  }
  for (uint64_t va = first; va < end; va += size) {
    uint64_t* d = LeafDescriptor(va, tcr, &size);
    uint64_t old = *d;
    *d = 0;                                             // 1
    __asm__ volatile("dsb ishst" ::: "memory");         // 2
    __asm__ volatile("tlbi vaae1is, %0" ::"r"(va >> 12) : "memory");  // 3
    __asm__ volatile("dsb ish" ::: "memory");           // 4
    *d = (old & ~kAttrIndxMask) | (nc << 2);            // 5
    __asm__ volatile("dsb ishst" ::: "memory");         // 6
  }
  __asm__ volatile("isb" ::: "memory");
  /* CTR_EL0.DminLine: log2 of the smallest data cache line, in words. */
  uint64_t line = 4ULL << ((READ_SYSREG(ctr_el0) >> 16) & 0xF);
  for (uint64_t a = first; a < end; a += line) {
    __asm__ volatile("dc civac, %0" ::"r"(a) : "memory");
  }
  __asm__ volatile("dsb sy" ::: "memory");
}

void Handoff() {
  MapFramebufferNonCacheable();
#ifdef KRAKEN_FB_SELFTEST
  /* One CPU: it draws every row. */
  BeginSelfTest();
  DrawSelfTestRows(0, 1);
  EndSelfTest();
#endif
  halt_forever();
}