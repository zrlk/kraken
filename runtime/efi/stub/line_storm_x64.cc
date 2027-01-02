// Kraken EFI stub, x86-64: K-MSI's part of the lines (line_x64.h): the
// storm bound of a line on an MSI function (LINE_STORM_LIMIT), and
// rebind's re-read of its device's TORN flag after the swap (DOMAINS K6).
// Built only with either (build.sh); nothing here names a device.

#include "line_x64.h"
#include "ord_x64.h"  // OrdMfence

#include "debug.h"
#include "devmem_x64.h"
#include "frame_alloc_x64.h"  // BootCarvePages: the storm records
#include "irq_x64.h"
#include "pci.h"
#include "pci_x64.h"
#include "x64.h"

extern "C" KRAKEN_SCC_ABI void LineEntry(uint64_t slot, uint64_t vector);  // entry.asm: a line's handler

#if defined(KRAKEN_LINE_STORM_LIMIT) && KRAKEN_LINE_STORM_LIMIT
#if !defined(KRAKEN_LINE_STORM_US) || !defined(KRAKEN_LINE_STORM_ENFORCE)
#error "build with runtime/efi/build.sh: LINE_STORM_LIMIT needs LINE_STORM_US and LINE_STORM"
#endif
extern uint64_t gTicksPerSecond;  // stub_x64.cc (CalibrateTicks)

namespace {

// One line's storm record. Written only on the line's CPU with interrupts
// masked (the count and the mask in IrqDispatch, the re-arm in rebind),
// and at boot by LineStormAttach.
struct LineStorm {
  LineSlot* slot;         // null: not attached
  PciFunctionId f;        // the line's function
  uint8_t cap;            // its MSI capability's offset
  bool masked;            // masked for a storm and not re-armed since
  bool masked_since;      // masked since the last rebind: bit 63 of its result
  bool reported;          // report mode: this line's report printed
  bool skip_one;          // the next delivery is rebind's wake: not counted
  uint64_t window_start;  // TSC
  uint64_t count;         // deliveries in the window
  uint64_t limit;         // kLineStormLimit, or lower (LineLowerStormLimit)
};

LineStorm* gLineStorm = nullptr;  // gLineStorm[i]: slot i's (LineStormSize)

// s's storm record, or null when s has none attached.
LineStorm* StormOf(const LineSlot* s) {
  LineStorm* st = &gLineStorm[LineIndex(s)];
  return st->slot == s ? st : nullptr;
}

uint64_t WindowTicks() { return gTicksPerSecond / 1000000 * KRAKEN_LINE_STORM_US; }

void SayLine(const LineStorm& st) {
  DisplayString("line ");
  DisplayUint64(st.slot->line);
}

}  // namespace

void LineStormSize(uint64_t n) {
  const uint64_t pages = (n * sizeof(LineStorm) + 4095) / 4096;
  gLineStorm = reinterpret_cast<LineStorm*>(BootCarvePages(pages != 0 ? pages : 1));  // zeroed
}

void LineStormAttach(LineSlot* s, const PciFunctionId& f, uint8_t msi_cap) {
  if (s == nullptr || msi_cap == 0) return;
  LineStorm* st = &gLineStorm[LineIndex(s)];
  // A keyed line's function set up again (LineCreateFor) starts a new record.
  if (st->slot != nullptr && !s->keyed) PANIC("line: LineStormAttach: the line has a storm record already");
  *st = {};
  st->f = f;
  st->cap = msi_cap;
  st->limit = kLineStormLimit;
  st->window_start = rdtsc();
  st->slot = s;
  SayLine(*st);
  DisplayString(": storm bound 0x");
  DisplayUint64(kLineStormLimit);
  DisplayString(" per window of 0x");
  DisplayUint64(KRAKEN_LINE_STORM_US);
  DisplayString(KRAKEN_LINE_STORM_ENFORCE ? " us, enforce\n" : " us, report-only\n");
}

bool LineLowerStormLimit(LineSlot* s, uint64_t n) {
  LineStorm* st = StormOf(s);
  if (st == nullptr || n == 0) return false;
#if !(defined(KRAKEN_KMSI_NEG_ALLOW_RAISE) && KRAKEN_KMSI_NEG_ALLOW_RAISE)
  if (n > st->limit) return false;  // only ever lowered
#endif
  st->limit = n;
  return true;
}

void LineStormCount(uint64_t vector) {
  // This CPU's entry for the vector (IrqDispatch's): a line's names its slot.
  const IrqVector& v = reinterpret_cast<const IrqVector*>(readgsqword(offsetof(Cpu, irq_table)))[vector & 0xFF];
  if (reinterpret_cast<uint64_t>(v.handler) != reinterpret_cast<uint64_t>(&LineEntry)) return;
  LineStorm* st = StormOf(reinterpret_cast<const LineSlot*>(v.env));
  if (st == nullptr) return; KRAKEN_LINE_STORM_MOVING(st->slot)
  if (st->skip_one) {  // rebind's wake (LineWake), not the function's
    st->skip_one = false;
    return;
  }
  const uint64_t now = rdtsc();
  if (now - st->window_start > WindowTicks()) {
    st->window_start = now;
    st->count = 0;
  }
  if (++st->count <= st->limit || st->masked) return;
  if (!KRAKEN_LINE_STORM_ENFORCE) {
    if (st->reported) return;
    st->reported = true;
    SayLine(*st);
    DisplayString(" storm: 0x");
    DisplayUint64(st->count);
    DisplayString(" in window (limit 0x");
    DisplayUint64(st->limit);
    DisplayString("), report-only\n");
    return;
  }
#if !(defined(KRAKEN_KMSI_NEG_NO_MASK) && KRAKEN_KMSI_NEG_NO_MASK)
  bool by_mask_bit;
  if (!MsiGate(st->f, st->cap, false, &by_mask_bit)) PANIC("line: the storm mask did not read back");
  st->masked = st->masked_since = true;
  SayLine(*st);
  DisplayString(" masked: storm (0x");
  DisplayUint64(st->count);
  DisplayString(" in window, limit 0x");
  DisplayUint64(st->limit);
  DisplayString(by_mask_bit ? ", by mask bit), command " : ", by MSI Enable), command ");
  DisplayHex(PciRead16(st->f, 4), 4);
  DisplayString(", MSI control ");
  DisplayHex(PciRead16(st->f, st->cap + 2), 4);
  DisplayString("\n");
#endif
}
#endif  // KRAKEN_LINE_STORM_LIMIT

bool LineAfterSwap(LineSlot* s, uint64_t code, LineClosure* old) {
  bool rearmed = false;
#if defined(KRAKEN_LINE_STORM_LIMIT) && KRAKEN_LINE_STORM_LIMIT
  LineStorm* st = StormOf(s);
  bool by_mask_bit = false;
  if (st != nullptr) {
    if (st->masked_since) {
      old->code |= kLineStormMaskedBit;
      st->masked_since = false;
    }
    if (code != 0 && st->masked) {
      if (!MsiGate(st->f, st->cap, true, &by_mask_bit)) PANIC("line: the re-arm did not read back");
      st->masked = false;
      rearmed = true;
    }
    if (code != 0) {
      st->window_start = rdtsc();
      st->count = 0;
    }
#if !(defined(KRAKEN_KMSI_NEG_COUNT_WAKE) && KRAKEN_KMSI_NEG_COUNT_WAKE)
    st->skip_one = true;  // rebind wakes the line next (LineWake)
#endif
  }
#else
  (void)code;
  (void)old;
#endif
#if defined(KRAKEN_DOMAINS_K6) && KRAKEN_DOMAINS_K6
  // The Message Control write (if any) and the closure's store before the
  // read of TORN: MFENCE, so that every load and store before it, the
  // uncached configuration write included, is globally visible before any
  // load or store after it (SDM Vol. 2B MFENCE; Vol. 3A 11.2.2: reads do not
  // pass an earlier MFENCE). Teardown's TORN store is an XCHG
  // (devmem_x64.cc, step 3): the store-buffering pair is ordered on both
  // sides. No C++ memory-model argument.
  OrdMfence();
  if (!DevMemLineTornNow(reinterpret_cast<uint64_t>(s))) return false;
#if defined(KRAKEN_LINE_STORM_LIMIT) && KRAKEN_LINE_STORM_LIMIT && \
    !(defined(KRAKEN_KMSI_NEG_REARM_NO_TORN) && KRAKEN_KMSI_NEG_REARM_NO_TORN)
  if (rearmed) {
    // MSI off and the vector unmasked, as step 2b leaves it: masking it
    // again (MsiGate) after 2b would pass a masked vector to the next owner.
    if (!MsiOffUnmasked(st->f, st->cap)) PANIC("line: the torn re-arm's undo did not read back");
    st->masked = true;
  }
#endif
#if !(defined(KRAKEN_KMSI_NEG_KEEP_CLOSURE) && KRAKEN_KMSI_NEG_KEEP_CLOSURE)
  uint64_t was[2];
  LineXchg(s->closure, 0, 0, was);  // the line runs nothing (LineEntry skips code 0)
#endif
  DisplayString("line ");
  DisplayUint64(s->line);
  DisplayString(": its device was torn down during the rebind: closure ");
  uint64_t cl[2]; Load16(reinterpret_cast<uint64_t>(s->closure), &cl[0], &cl[1]); DisplayUint64(cl[0]);
  DisplayString(", ");
  DisplayUint64(cl[1]);
#if defined(KRAKEN_LINE_STORM_LIMIT) && KRAKEN_LINE_STORM_LIMIT
  if (st != nullptr) {
    DisplayString(", MSI control ");
    DisplayHex(PciRead16(st->f, st->cap + 2), 4);
  }
#endif
  DisplayString(rearmed ? ", re-arm undone\n" : "\n");
  return true;
#else
  (void)s;
  (void)rearmed;
  return false;
#endif
}
