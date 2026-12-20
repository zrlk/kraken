/*
 * Kraken EFI stub, x86-64: the HID mailbox (hid_mbox_x64.h; BOARD_HID_MBOX=1,
 * build.sh). Test code only.
 *
 * HID_MBOX_TEST (build.sh) builds the negative controls: 1 the writer
 * publishes each report's own motion instead of the sums (coalesced
 * reports lose motion); 2 the reader skips the second khead load; 3 the
 * reader's lap bound is one short (t + kHidMboxKeys < the second khead);
 * 4 the tap ignores the hidgo protocols (every report is taken as a mouse's).
 * HID_MBOX_SELFTEST=1 runs the ring's self-test at the first line: the
 * writer is called between the reader's entry loads at every point, and
 * every key must come out in order and untorn or be counted as dropped.
 * HID_MBOX_KSTALL=N reads keys only every N vblanks (1: every one);
 * HID_MBOX_MSTALL=N takes motion only every N vblanks, so that several
 * reports pile up between takes (the sums must still deliver all motion).
 */
#include "hid_mbox_x64.h"

#include "debug.h"
#include "ord_x64.h"

#if !defined(KRAKEN_BOARD_HID_MBOX) || !KRAKEN_BOARD_HID_MBOX || !defined(KRAKEN_HID_MBOX_TEST) || \
    !defined(KRAKEN_HID_MBOX_SELFTEST) || !defined(KRAKEN_HID_MBOX_KSTALL) || !defined(KRAKEN_HID_MBOX_MSTALL)
#error "build with runtime/efi/build.sh BOARD_HID_MBOX=1"
#endif

namespace {

struct alignas(64) HidMbox {
  uint64_t pos;
  uint32_t khead;
  uint32_t pad;
  uint32_t key[kHidMboxKeys];
};
static_assert(sizeof(HidMbox) == 64, "one cache line");

HidMbox gHidMbox;

// ---------------------------------------------------------------- writer
// Private to HidMboxTap (the flag below admits one caller at a time).
uint32_t gTapBusy;   // CasTry32 0 -> 1 on entry, OrdStore32 0 on leaving
uint32_t gWriter2;   // callers refused by the flag (Xadd32)

struct TapState {
  uint8_t ports[8], protos[8][2], nprotos[8], nports;
  uint8_t pend_port, pend_j, pend, pend_len;  // the last hrep's port, interface, length
  uint8_t keys[6];                  // the last keyboard report's usages
  uint32_t x, y, nmouse, keyh;
  uint32_t mouse, kbd, keys_pushed, rollover, rej, unknown;
} gTap;

bool Starts(const uint8_t* p, uint64_t n, const char* s) {
  uint64_t i = 0;
  for (; s[i] != 0; ++i) {
    if (i >= n || p[i] != static_cast<uint8_t>(s[i])) return false;
  }
  return true;
}

// The n hex digits at p (lower case, as the unit prints); false on another byte.
bool Hex(const uint8_t* p, uint64_t n, uint64_t* v) {
  uint64_t r = 0;
  for (uint64_t i = 0; i < n; ++i) {
    uint8_t c = p[i];
    uint64_t d;
    if (c >= '0' && c <= '9') d = c - '0';
    else if (c >= 'a' && c <= 'f') d = c - 'a' + 10;
    else return false;
    r = (r << 4) | d;
  }
  *v = r;
  return true;
}

// "usb: <tag> <digits hex digits>\n": the value, else false.
bool Field(const uint8_t* p, uint64_t n, const char* tag, uint64_t digits, uint64_t* v) {
  uint64_t t = 0;
  while (tag[t] != 0) ++t;
  uint64_t at = 5 + t + 1;  // "usb: " + tag + " "
  if (n != at + digits + 1 || p[at - 1] != ' ' || p[n - 1] != '\n') return false;
  return Hex(p + at, digits, v);
}

void KeyPush(HidMbox* c, uint32_t* h, uint32_t v) {
  OrdStore32(&c->key[*h % kHidMboxKeys], v);
  *h += 1;
  OrdStore32(&c->khead, *h);
}

void Mouse(const uint8_t* b) {
  int32_t dx = static_cast<int8_t>(b[1]), dy = static_cast<int8_t>(b[2]);
  gTap.nmouse += 1;
#if KRAKEN_HID_MBOX_TEST == 1
  gTap.x = static_cast<uint32_t>(dx);  // NEG: the report's own motion, not the sum
  gTap.y = static_cast<uint32_t>(dy);
#else
  gTap.x += static_cast<uint32_t>(dx);
  gTap.y += static_cast<uint32_t>(dy);
#endif
  uint64_t p = (uint64_t{gTap.x} & 0xFFFFFF) | ((uint64_t{gTap.y} & 0xFFFFFF) << 24) |
               (uint64_t{b[0]} << 48) | (uint64_t{gTap.nmouse & 0xFF} << 56);
  OrdStore64(&gHidMbox.pos, p);
  gTap.mouse += 1;
}

void Keyboard(const uint8_t* b) {
  gTap.kbd += 1;
  for (int i = 2; i < 8; ++i) {
    if (b[i] == 1) {  // ErrorRollOver: no usages in this report
      gTap.rollover += 1;
      return;
    }
  }
  for (int i = 2; i < 8; ++i) {
    uint8_t u = b[i];
    if (u < 4 || u > 0xE7) continue;
    bool was = false;
    for (int k = 0; k < 6; ++k) was = was || gTap.keys[k] == u;
    if (!was) {
      KeyPush(&gHidMbox, &gTap.keyh, u | (uint32_t{b[0]} << 8));
      gTap.keys_pushed += 1;
    }
  }
  for (int k = 0; k < 6; ++k) gTap.keys[k] = b[k + 2];
}

int PortSlot(uint8_t port, bool add) {
  for (int i = 0; i < gTap.nports; ++i) {
    if (gTap.ports[i] == port) return i;
  }
  if (!add || gTap.nports >= 8) return -1;
  gTap.ports[gTap.nports] = port;
  gTap.nprotos[gTap.nports] = 0;
  return gTap.nports++;
}

void Line(const uint8_t* p, uint64_t n) {
  uint64_t v;
  if (!Starts(p, n, "usb: h")) return;
  if (Starts(p, n, "usb: hidgo ")) {
    if (!Field(p, n, "hidgo", 4, &v)) { gTap.rej += 1; return; }
    int s = PortSlot(static_cast<uint8_t>(v >> 8), true);
    if (s < 0 || gTap.nprotos[s] >= 2) { gTap.rej += 1; return; }
    gTap.protos[s][gTap.nprotos[s]++] = static_cast<uint8_t>(v);
  } else if (Starts(p, n, "usb: hrep ")) {
    if (!Field(p, n, "hrep", 8, &v)) { gTap.rej += 1; gTap.pend = 0; return; }
    gTap.pend_port = static_cast<uint8_t>(v >> 24);
    gTap.pend_j = static_cast<uint8_t>(v >> 16);
    gTap.pend_len = static_cast<uint8_t>(v);
    gTap.pend = 1;
  } else if (Starts(p, n, "usb: hdat ")) {
    bool ok = gTap.pend != 0 && Field(p, n, "hdat", 16, &v);
    gTap.pend = 0;
    if (!ok) { gTap.rej += 1; return; }
    int s = PortSlot(gTap.pend_port, false);
    if (s < 0 || gTap.pend_j >= gTap.nprotos[s]) { gTap.rej += 1; return; }
    uint8_t b[8];
    uint32_t lo = static_cast<uint32_t>(v >> 32), hi = static_cast<uint32_t>(v);
    for (int i = 0; i < 4; ++i) {
      b[i] = static_cast<uint8_t>(lo >> (8 * i));
      b[i + 4] = static_cast<uint8_t>(hi >> (8 * i));
    }
#if KRAKEN_HID_MBOX_TEST == 4
    uint8_t proto = 2;  // NEG: no protocol map, every report a mouse's
#else
    uint8_t proto = gTap.protos[s][gTap.pend_j];
#endif
    // A boot report is 3 bytes or more (mouse) or 8 (keyboard); a shorter one
    // would leave stale bytes in b.
    if (proto == 2 && gTap.pend_len >= 3) Mouse(b);
    else if (proto == 1 && gTap.pend_len >= 8) Keyboard(b);
    else if (proto == 1 || proto == 2) gTap.rej += 1;
    else gTap.unknown += 1;
  }
}

// ---------------------------------------------------------------- readers
// Each reader's state is private to it: gRd to the pointer reader (the
// cursor's vblank handler), gKr to the one key reader (the console). The
// key reader's counts for the end line are published in gKeyPub (its own
// words, OrdStore32 by the key reader, OrdLoad32 by the end line).
struct ReadState {
  uint32_t x, y, n, b, frames, last_fill;
  uint32_t tail, q[kHidMboxKeys], qn, qi;
  uint32_t delivered, kdrop;
} gRd, gKr;
struct KeyPub {
  uint32_t reader, delivered, kdrop;
} gKeyPub;

// One read of the ring c into r's queue (r->qn entries from r->qi = 0).
// between(i): called after the i-th entry load (the self-test's writer).
template <typename F>
void Fill(HidMbox* c, ReadState* r, F between) {
  uint32_t h = OrdLoad32(&c->khead);
  if (h - r->tail > kHidMboxKeys) {
    r->kdrop += h - r->tail - kHidMboxKeys;
    r->tail = h - kHidMboxKeys;
  }
  uint32_t got[kHidMboxKeys];
  uint32_t m = h - r->tail;
  for (uint32_t i = 0; i < m; ++i) {
    got[i] = OrdLoad32(&c->key[(r->tail + i) % kHidMboxKeys]);
    between(i);
  }
#if KRAKEN_HID_MBOX_TEST == 2
  uint32_t h2 = h;  // NEG: no second khead load
#else
  uint32_t h2 = OrdLoad32(&c->khead);
#endif
  r->qn = 0;
  r->qi = 0;
  for (uint32_t i = 0; i < m; ++i) {
    uint32_t t = r->tail + i;
#if KRAKEN_HID_MBOX_TEST == 3
    bool lapped = h2 - t > kHidMboxKeys;  // NEG: one short
#else
    bool lapped = h2 - t >= kHidMboxKeys;
#endif
    if (lapped) {
      r->kdrop += 1;
    } else {
      r->q[r->qn++] = got[i];
    }
  }
  r->tail = h;
}

#if KRAKEN_HID_MBOX_SELFTEST
// One case: s keys pushed and read; p more pushed; one read during which,
// after its k-th entry load, q keys are pushed and, with half, the key store
// of one more push (a writer stopped between its two stores; its khead store
// comes after the read); then three reads more. A key's value is its push
// index. Pass: the delivered keys strictly increase and are below the pushes,
// and delivered + dropped = pushed.
bool SelfTestCase(uint32_t s, uint32_t p, uint32_t k, uint32_t q, bool half) {
  static HidMbox c;
  c = HidMbox{};
  ReadState r = {};
  uint32_t h = 0, last = 0, delivered = 0;
  bool ok = true;
  auto take = [&]() {
    for (uint32_t i = 0; i < r.qn; ++i) {
      uint32_t v = r.q[i];
      if (v >= h || (delivered != 0 && v <= last)) ok = false;
      last = v;
      delivered += 1;
    }
  };
  for (uint32_t i = 0; i < s; ++i) KeyPush(&c, &h, h);
  Fill(&c, &r, [](uint32_t) {});
  take();
  for (uint32_t i = 0; i < p; ++i) KeyPush(&c, &h, h);
  Fill(&c, &r, [&](uint32_t i) {
    if (i != k) return;
    for (uint32_t j = 0; j < q; ++j) KeyPush(&c, &h, h);
    if (half) OrdStore32(&c.key[h % kHidMboxKeys], h);
  });
  if (half) {
    h += 1;
    OrdStore32(&c.khead, h);
  }
  take();
  for (int round = 0; round < 3; ++round) {
    Fill(&c, &r, [](uint32_t) {});
    take();
  }
  return ok && delivered + r.kdrop == h;
}

void SelfTest() {
  uint32_t cases = 0, fails = 0;
  for (uint32_t s = 0; s <= 5; s += 5)
    for (uint32_t p = 1; p <= kHidMboxKeys; ++p)
      for (uint32_t k = 0; k < p; ++k)
        for (uint32_t q = 0; q <= kHidMboxKeys + 1; ++q)
          for (uint32_t half = 0; half <= 1; ++half) {
            cases += 1;
            if (!SelfTestCase(s, p, k, q, half != 0)) fails += 1;
          }
  DisplayString("hidmbox: selftest cases ");
  DisplayUint64(cases);
  DisplayString(" fail ");
  DisplayUint64(fails);
  DisplayString(fails == 0 ? " PASS\n" : " FAIL\n");
}
uint32_t gSelfTestDone;
#endif

}  // namespace

void HidMboxTap(const uint8_t* p, uint64_t n) {
  if (CasTry32(&gTapBusy, 1) != 0) {
    Xadd32(&gWriter2, 1);
    return;
  }
#if KRAKEN_HID_MBOX_SELFTEST
  if (gSelfTestDone == 0) {
    gSelfTestDone = 1;
    SelfTest();
  }
#endif
  Line(p, n);
  OrdStore32(&gTapBusy, 0);
}

bool HidMboxQuiet(const uint8_t* p, uint64_t n) {
  return Starts(p, n, "usb: hrep ") || Starts(p, n, "usb: hdat ");
}

uint32_t HidMboxMotion(int32_t* dx, int32_t* dy, uint32_t* buttons) {
  gRd.frames += 1;
  if (KRAKEN_HID_MBOX_MSTALL > 1 && gRd.frames % KRAKEN_HID_MBOX_MSTALL != 0) {
    *dx = 0;  // not a take frame: nothing read, nothing advanced
    *dy = 0;
    *buttons = gRd.b;
    return 0;
  }
  uint64_t p = OrdLoad64(&gHidMbox.pos);
  uint32_t x = static_cast<uint32_t>(p) & 0xFFFFFF, y = static_cast<uint32_t>(p >> 24) & 0xFFFFFF;
  uint32_t n = static_cast<uint32_t>(p >> 56);
  uint32_t b = static_cast<uint32_t>(p >> 48) & 0xFF;
  // New input: the count moved, or (should 256 reports land in one frame)
  // the sums or the buttons did.
  uint32_t fresh = (n != gRd.n || x != gRd.x || y != gRd.y || b != gRd.b) ? 1 : 0;
#if KRAKEN_HID_MBOX_TEST == 1
  // NEG: the field is the last report's motion; taken once per new report.
  *dx = fresh ? static_cast<int32_t>(x << 8) >> 8 : 0;
  *dy = fresh ? static_cast<int32_t>(y << 8) >> 8 : 0;
#else
  *dx = static_cast<int32_t>(((x - gRd.x) & 0xFFFFFF) << 8) >> 8;
  *dy = static_cast<int32_t>(((y - gRd.y) & 0xFFFFFF) << 8) >> 8;
#endif
  *buttons = b;
  gRd.b = b;
  gRd.x = x;
  gRd.y = y;
  gRd.n = n;
  return fresh;
}

void HidMboxKeyFrame() {
  if (gKr.frames == 0) OrdStore32(&gKeyPub.reader, 1);
  gKr.frames += 1;
}

uint32_t HidMboxKey(uint32_t* key) {
  if (gKr.qi == gKr.qn) {
    if (gKr.frames == gKr.last_fill || gKr.frames - gKr.last_fill < KRAKEN_HID_MBOX_KSTALL) return 0;
    gKr.last_fill = gKr.frames;
    Fill(&gHidMbox, &gKr, [](uint32_t) {});
    OrdStore32(&gKeyPub.kdrop, gKr.kdrop);
    if (gKr.qn == 0) return 0;
  }
  *key = gKr.q[gKr.qi++];
  gKr.delivered += 1;
  OrdStore32(&gKeyPub.delivered, gKr.delivered);
  return 1;
}

uint32_t HidMboxKeyDrops() { return gKr.kdrop; }

uint32_t HidMboxKeyAscii(uint32_t key) {
  // US layout, boot usages 04h-38h; 0 for a key with no character.
  static const char kLower[] = "abcdefghijklmnopqrstuvwxyz1234567890\n\x1b\b\t -=[]\\#;'`,./";
  static const char kUpper[] = "ABCDEFGHIJKLMNOPQRSTUVWXYZ!@#$%^&*()\n\x1b\b\t _+{}|~:\"~<>?";
  static_assert(sizeof(kLower) == 0x38 - 0x04 + 2 && sizeof(kUpper) == sizeof(kLower), "one entry per usage 04h-38h");
  uint32_t u = key & 0xFF, mods = (key >> 8) & 0xFF;
  if (u < 0x04 || u > 0x38) return 0;
  bool shift = (mods & 0x22) != 0;  // left or right shift
  return static_cast<uint8_t>((shift ? kUpper : kLower)[u - 0x04]);
}

void HidMboxReport() {
  if (OrdLoad32(&gKeyPub.reader) == 0) {
    // No key reader ran (an image without the console window): the keys
    // still in the ring, read once into a state of its own (no reader's
    // state is touched here), older ones dropped.
    ReadState r = {};
    Fill(&gHidMbox, &r, [](uint32_t) {});
    DisplayString("hidmbox: ring");
    for (uint32_t i = 0; i < r.qn; ++i) {
      DisplayString(" ");
      DisplayHex(r.q[i], 4);
    }
    DisplayString("\n");
  }
  DisplayString("hidmbox: mouse ");
  DisplayUint64(gTap.mouse);
  DisplayString(" sum ");
  DisplayHex(gTap.x & 0xFFFFFF, 6);
  DisplayString(" ");
  DisplayHex(gTap.y & 0xFFFFFF, 6);
  DisplayString(" kbd ");
  DisplayUint64(gTap.kbd);
  DisplayString(" keys ");
  DisplayUint64(gTap.keys_pushed);
  DisplayString(" delivered ");
  DisplayUint64(OrdLoad32(&gKeyPub.delivered));
  DisplayString(" kdrop ");
  DisplayUint64(OrdLoad32(&gKeyPub.kdrop));
  DisplayString(" rollover ");
  DisplayUint64(gTap.rollover);
  DisplayString(" rej ");
  DisplayUint64(gTap.rej);
  DisplayString(" unknown ");
  DisplayUint64(gTap.unknown);
  DisplayString(" writer2 ");
  DisplayUint64(OrdLoad32(&gWriter2));
  DisplayString("\n");
}
