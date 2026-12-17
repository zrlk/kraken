#ifndef KRAKEN_EFI_MSI_MASK_X64_H_
#define KRAKEN_EFI_MSI_MASK_X64_H_
/* An MSI capability's per-vector mask, through configuration space only,
   free of the kernel so that a host test can check the write sequence
   (runtime/efi/test/msi_mask_test.sh). Cfg is anything with r16, w16, r32
   and w32 at a configuration-space offset: ConfigSpace in pci_x64.cc, a
   recording fake in the test. PCI Express Base Specification 6.0, 7.7.1.2 (Message
   Control) and 7.7.1.7 (Mask Bits). */
#include <stdint.h>

#include "pci.h"  // kPCIMSI64BitCapable, kPCIMSIPerVectorMasking, kPCIMSIEnable

/* The offset of the Mask Bits register of the MSI capability at cap, whose
   Message Control is `control`: after the 64-bit message address and the
   data, or after the 32-bit address and the data. */
inline uint32_t MsiMaskBitsAt(uint8_t cap, uint16_t control) {
  return cap + ((control & kPCIMSI64BitCapable) ? 0x10 : 0x0C);
}

/* Clears bit 0 of Mask Bits (the function's one vector), keeping the other
   bits, and reads it back, but only once MSI Enable reads 0: the next
   owner then starts from an unmasked vector, and no message can be sent
   between the unmask and its own MSI setup. `control` is Message Control
   as read back after MSI Enable was cleared. True when there is nothing to
   clear (no MSI capability, or no per-vector masking) or bit 0 reads back
   0; false, with nothing written, while MSI Enable still reads 1. */
template <class Cfg>
bool MsiVectorUnmasked(const Cfg& c, uint8_t cap, uint16_t control) {
  if (cap == 0 || (control & kPCIMSIPerVectorMasking) == 0) return true;
  if ((control & kPCIMSIEnable) != 0) return false;
  const uint32_t at = MsiMaskBitsAt(cap, control);
  c.w32(at, c.r32(at) & ~1u);
  return (c.r32(at) & 1u) == 0;  // the read completes the write (7.2.2)
}

/* MSI Enable cleared and read back, then, once it reads 0, the vector's
   mask bit cleared as MsiVectorUnmasked does: the undo of a re-arm that
   read TORN. Teardown's step 2b may already have run, so the undo must
   leave the function as 2b does (MSI off, the vector unmasked), not set
   the mask bit again: a later owner would inherit a masked vector. Both
   writes clear bits only, so the undo and 2b give the same state in any
   interleaving. True when MSI Enable and the mask bit read back 0. */
template <class Cfg>
bool MsiOffAndUnmasked(const Cfg& c, uint8_t cap) {
  if (cap == 0) return true;
  c.w16(cap + 2, c.r16(cap + 2) & ~kPCIMSIEnable);
  const uint16_t control = c.r16(cap + 2);  // the read completes the write (7.2.2)
  if (control & kPCIMSIEnable) return false;  // still on: the vector stays as it is
  return MsiVectorUnmasked(c, cap, control);
}

#endif  // KRAKEN_EFI_MSI_MASK_X64_H_
