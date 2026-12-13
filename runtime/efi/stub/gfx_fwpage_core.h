/*
 * Kraken EFI stub: the GFX forcewake-page read-out's core
 * (BOARD_GFX_READOUT=2, build.sh; see gfx_fwpage_x64.cc). Header only, so
 * that runtime/efi/test/gfx_fwpage_test.cc compiles it for the host.
 *
 * It reads the GT registers that need the GT awake (the GuC status and
 * WOPCM registers, PAT, MOCS, RC control and state, the blitter's cache
 * control) between one GT forcewake request and its release. Those two
 * stores, to FORCEWAKE_GT, are the only writes: the Io has reads and one
 * writing member, ForcewakeGt(on), and no general write member
 * (gfxro::NoWriteApi refuses one at compile time).
 *
 * Store rule: no store unless 00:02.0 is an ADL-N GPU with memory decoding
 * on as found and the GT ack reads clear; once the request is made, the
 * release always follows it, whatever was read in between. So a run makes
 * either no store or exactly the request and then the release.
 *
 * Offsets: Linux 7.4 drivers/gpu/drm/i915, cited per constant as
 * file:line. All the GT reads are in GT forcewake ranges of the Gen12
 * table (intel_uncore.c:1371, :1394, :1396, :1418), none in RENDER's, so
 * only the GT domain is requested.
 */
#ifndef KRAKEN_EFI_GFX_FWPAGE_CORE_H_
#define KRAKEN_EFI_GFX_FWPAGE_CORE_H_

#include <stdint.h>

#include "gfx_readout_core.h"

namespace gfxfw {

using gfxro::Out;
using gfxro::Record;

// FORCEWAKE_GT_GEN9 (gt/intel_gt_regs.h:865). It is a shadowed register on
// Gen12 (intel_uncore.c:1058), so it takes a store while the GT sleeps.
constexpr uint32_t kFwReq = 0xA188;
constexpr uint32_t kFwAckGt = 0x130044;  // FORCEWAKE_ACK_GT_GEN9 (:1497); bit 0 FORCEWAKE_KERNEL (:1498)
constexpr uint32_t kFwAckRender = 0x0D84;  // FORCEWAKE_ACK_RENDER_GEN9 (:56): read only
// Masked writes (include/drm/intel/reg_bits.h:127-137): mask in 31:16,
// value in 15:0; the request sets bit 0 and the release clears it, as
// Linux's fw_set / fw_clear (intel_uncore.c:136-137). Other bits keep
// their value.
constexpr uint32_t kFwOn = 0x00010001u, kFwOff = 0x00010000u;
constexpr uint32_t kAckTimeoutMs = 50;  // FORCEWAKE_ACK_TIMEOUT_MS (intel_uncore.c:43)

constexpr uint32_t kGucStatus = 0xC000;    // gt/uc/intel_guc_reg.h:16
constexpr uint32_t kWopcmSize = 0xC050;    // :70; bit 0 GUC_WOPCM_SIZE_LOCKED (:71)
constexpr uint32_t kWopcmOffset = 0xC340;  // :56; bit 0 GUC_WOPCM_OFFSET_VALID (:57)
constexpr uint32_t kPat = 0x4800;          // GEN12_PAT_INDEX(i) 0x4800 + 4i (gt/intel_gt_regs.h:365)
constexpr uint32_t kMocs = 0x4000;         // GEN12_GLOBAL_MOCS(i) 0x4000 + 4i (:298)
constexpr uint32_t kRcControl = 0xA090;    // GEN6_RC_CONTROL (:835); 18 RC6 enable (:787), 31 HW enable (:793)
constexpr uint32_t kRcState = 0xA094;      // GEN6_RC_STATE (:836)
constexpr uint32_t kBlitCctl = 0x22204;    // BLIT_CCTL(BLT_RING_BASE 0x22000) (i915_reg.h:262; gt/intel_engine_regs.h:136)

// ADL-N device ids (include/drm/intel/pciids.h:690-695).
inline bool AdlN(uint32_t device) { return device >= 0x46D0 && device <= 0x46D4; }

// What the run did to the device, for the tests and the page.
struct Stores {
  int count = 0;
  uint32_t value[2] = {0, 0};
};

template <class Io>
void Store(Io& io, Stores* s, bool on) {
  io.ForcewakeGt(on);
  if (s->count < 2) s->value[s->count] = on ? kFwOn : kFwOff;
  ++s->count;
}

// Polls the GT ack's bit 0 until it equals `set`, at most kAckTimeoutMs.
template <class Io>
bool PollAck(Io& io, uint64_t bar0, bool set, uint32_t* polls, uint64_t* us) {
  uint64_t tps = io.TicksPerSecond(), t0 = io.Ticks();
  uint64_t limit = tps * kAckTimeoutMs / 1000;
  *polls = 0;
  for (;;) {
    uint32_t a = io.Mmio32(bar0 + kFwAckGt);
    ++*polls;
    uint64_t dt = io.Ticks() - t0;
    *us = tps == 0 ? 0 : dt * 1000000 / tps;
    if (((a & 1) != 0) == set) return true;
    if (dt > limit || *polls >= 1000000) return false;
  }
}

// The reads made with the GT awake: the WOPCM-lock gate first, and if the
// WOPCM registers are locked (a GuC was loaded since the last reset;
// Linux's rule, gt/intel_wopcm.c:202-214) nothing else.
template <class Io>
void ReadAwake(Io& io, uint64_t bar0, Record* r) {
  Out o(r, 0);
  uint32_t gs = io.Mmio32(bar0 + kGucStatus);
  // GUC_STATUS fields (intel_guc_reg.h:17-30).
  o.Start().S("guc_status ").H(gs, 8).S(" reset ").D(gs & 1).S(" bootrom ").H((gs >> 1) & 0x7F, 2)
      .S(" ukernel ").H((gs >> 8) & 0xFF, 2).S(" mia ").D((gs >> 16) & 7).S(" auth ").D((gs >> 30) & 3);
  uint32_t ws = io.Mmio32(bar0 + kWopcmSize), wo = io.Mmio32(bar0 + kWopcmOffset);
  bool locked = (ws & 1) && (wo & 1);
  o.Start().S("wopcm size ").H(ws, 8).S(" offset ").H(wo, 8).S(locked ? " LOCKED" : " unlocked");
  if (locked) {
    o.Start().S("WOPCM LOCKED (GuC loaded since reset): pat, mocs, rc, blit not read");
    return;
  }
  for (int i = 0; i < 8; i += 4) {
    o.Start().S("pat").D(i).S("-").D(i + 3);
    for (int k = i; k < i + 4; ++k) o.S(" ").H(io.Mmio32(bar0 + kPat + 4 * k), 8);
  }
  for (int i = 0; i < 64; i += 8) {
    o.Start().S("mocs").D(i / 10).D(i % 10);
    for (int k = i; k < i + 8; ++k) o.S(" ").H(io.Mmio32(bar0 + kMocs + 4 * k), 8);
  }
  uint32_t rc = io.Mmio32(bar0 + kRcControl), st = io.Mmio32(bar0 + kRcState);
  o.Start().S("rc_control ").H(rc, 8).S(((rc >> 18) & 1) ? " rc6-en" : " rc6-off").S(((rc >> 31) & 1) ? " hw-en" : " hw-off")
      .S(" rc_state ").H(st, 8);
  // BLIT_CCTL fields: dst MOCS 14:8, src MOCS 6:0 (gt/intel_engine_regs.h:137-138).
  uint32_t bc = io.Mmio32(bar0 + kBlitCctl);
  o.Start().S("blit_cctl ").H(bc, 8).S(" dst ").D((bc >> 8) & 0x7F).S(" src ").D(bc & 0x7F);
}

template <class Io>
Stores BuildFwRecord(Io& io, Record* r) {
  static_assert(gfxro::NoWriteApi<Io>::value, "the forcewake-page Io must have no general write member");
  *r = Record{};
  r->plane_line = -1;
  Stores s;
  Out o(r, 0);
  uint32_t id = io.Cfg32(0x00), cmd = io.Cfg32(0x04);
  uint64_t bar0 = (uint64_t{io.Cfg32(0x14)} << 32) | (io.Cfg32(0x10) & ~0xFu);
  o.Start().S("00:02.0 id ").H(id & 0xFFFF, 4).S(":").H(id >> 16, 4).S(" cmd ").H(cmd & 0xFFFF, 4).S(" bar0 ")
      .H(bar0, 12);
  // Configuration space is never written: memory decoding and bus mastering
  // stay as the firmware left them.
  if ((id & 0xFFFF) != 0x8086 || !AdlN(id >> 16)) {
    o.Start().S("not an ADL-N GPU at 00:02.0: no store, nothing read");
    return s;
  }
  if ((cmd & 2) == 0 || bar0 == 0) {
    o.Start().S((cmd & 2) == 0 ? "memory decoding off as found: no store (nothing set)" : "BAR0 has no address: no store");
    return s;
  }
  r->mmio = true;
  r->bar0 = bar0;
  uint32_t ack = io.Mmio32(bar0 + kFwAckGt), ackr = io.Mmio32(bar0 + kFwAckRender);
  o.Start().S("ack gt ").H(ack, 8).S(" render ").H(ackr, 8).S(" as found");
  if (ack == 0xFFFFFFFF) {
    o.Start().S("gt ack reads ffffffff: MMIO unreliable, no store");
    return s;
  }
  if (ack & 1) {
    o.Start().S("gt ack set as found: no store, nothing read");
    return s;
  }
  // From here the release follows the request on every path.
  Store(io, &s, true);
  uint32_t polls;
  uint64_t us;
  bool awake = PollAck(io, bar0, true, &polls, &us);
  o.Start().S("request a188=00010001 ").S(awake ? "ack set" : "fw timeout").S(" polls ").D(polls).S(" us ").D(us)
      .S(" ack ").H(io.Mmio32(bar0 + kFwAckGt), 8);
  if (awake) ReadAwake(io, bar0, r);
  else o.Start().S("fw timeout: nothing read in the GT range");
  Store(io, &s, false);
  bool clear = PollAck(io, bar0, false, &polls, &us);
  o.Start().S("release a188=00010000 ").S(clear ? "release ok" : "ACK STILL SET").S(" polls ").D(polls).S(" us ")
      .D(us);
  o.Start().S("ack gt ").H(io.Mmio32(bar0 + kFwAckGt), 8).S(" render ").H(io.Mmio32(bar0 + kFwAckRender), 8)
      .S(" after release");
  o.Start().S("stores ").D(static_cast<uint64_t>(s.count)).S(" (request, release); the ack, not a read of a188, decides");
  // The GT woke for this boot, so its RC6 state here is not comparable with
  // the zero-write read-out's (a separate boot).
  o.Start().S("rc values: this boot woke the gt; not comparable with GB-1's");
  return s;
}

}  // namespace gfxfw

#endif  // KRAKEN_EFI_GFX_FWPAGE_CORE_H_
