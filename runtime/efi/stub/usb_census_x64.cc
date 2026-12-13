/*
 * Kraken EFI stub, x86-64: the board USB census (build.sh,
 * BOARD_USB_CENSUS=1; see usb_census_x64.h). Test code for a machine with no
 * serial line: every result is a numbered screen line ("U1.nn ... c NN",
 * NN = the line's byte sum mod 97, so that a transcription is checked by
 * recomputing), in pages held with a countdown, each page with the FNV-1a
 * 64-bit digest of its lines ("fnv64"), the last page with the digest of
 * them all.
 *
 * Register names and bits are those of the eXtensible Host Controller
 * Interface specification, rev. 1.2 (section numbers below). What it
 * writes, in order, and nothing else:
 *   - USBLEGSUP's HC OS Owned Semaphore (7.1.1), once per controller that has
 *     the USB Legacy Support capability (the hand-off, 4.22.1);
 *   - after every read-only page has been shown and held, and the live port
 *     table has run: USBCMD Run/Stop = 0 and then HCRST (5.4.1) per
 *     controller.
 * It never writes a PORTSC register (the live table only reads, so a change
 * bit such as CSC stays set), never writes configuration space (a controller
 * whose memory decoding the firmware left off is skipped), and does not
 * turn bus mastering on. Port Power and Over-current Active are printed as
 * advisory only: a port may be powered from outside the machine.
 */
#include "usb_census_x64.h"

#include "acpi.h"
#include "debug.h"
#include "pci.h"
#include "pci_x64.h"

#if !defined(KRAKEN_BOARD_COUNTDOWN_S) || !defined(KRAKEN_BOARD_USB_LIVE_S)
#error "build with runtime/efi/build.sh: it sets the census's hold times"
#endif

void WaitMsec(uint64_t msecs);  // stub_x64.cc
extern MCFG* gMcfg;             // stub_x64.cc (GetACPITables)

namespace {

/* ----------------------------------------------------------------------
 * Text: lines built in fixed buffers, kept in pages
 * -------------------------------------------------------------------- */

constexpr int kCols = 120;  // characters per kept line, NUL included
constexpr int kRows = 60;   // record lines per page (1080 / 16 = 67 rows)
constexpr int kMaxPages = 8;

struct Buf {
  char s[kCols];
  int n = 0;
  Buf() { s[0] = 0; }
  void c(char ch) {
    if (n < kCols - 1) {
      s[n++] = ch;
      s[n] = 0;
    }
  }
  void str(const char* t) {
    while (*t) c(*t++);
  }
  void hex(uint64_t v, int digits) {
    for (int i = digits - 1; i >= 0; --i) c("0123456789abcdef"[(v >> (4 * i)) & 0xF]);
  }
  void dec(uint64_t v) {
    char t[21];
    int i = 20;
    t[i] = 0;
    do {
      t[--i] = static_cast<char>('0' + v % 10);
      v /= 10;
    } while (v != 0);
    str(t + i);
  }
};

struct Page {
  const char* title;
  char line[kRows][kCols];
  int n;
  uint64_t fnv;
};

Page gPages[kMaxPages];
int gPageCount = 0;
int gLineNo = 0;  // U1.<n>, counted over the whole run
uint64_t gRunFnv = 0xcbf29ce484222325ull;

uint64_t Fnv(uint64_t h, const char* s) {
  for (; *s; ++s) h = (h ^ static_cast<uint8_t>(*s)) * 0x100000001b3ull;
  return (h ^ '\n') * 0x100000001b3ull;
}

Page* NewPage(const char* title) {
  if (gPageCount == kMaxPages) return nullptr;
  Page* p = &gPages[gPageCount++];
  p->title = title;
  p->n = 0;
  p->fnv = 0xcbf29ce484222325ull;
  return p;
}

// Adds "U1.<n> <text> c NN" to the page (NN = the byte sum of everything
// before " c ", mod 97).
void Rec(Page* p, const Buf& b) {
  if (p == nullptr) return;
  Buf l;
  l.str("U1.");
  ++gLineNo;
  if (gLineNo < 10) l.c('0');
  l.dec(gLineNo);
  l.c(' ');
  l.str(b.s);
  uint32_t sum = 0;
  for (int i = 0; i < l.n; ++i) sum += static_cast<uint8_t>(l.s[i]);
  l.str(" c ");
  l.c(static_cast<char>('0' + sum % 97 / 10));
  l.c(static_cast<char>('0' + sum % 97 % 10));
  if (p->n == kRows) return;  // never: pages are sized below kRows
  for (int i = 0; i <= l.n; ++i) p->line[p->n][i] = l.s[i];
  ++p->n;
  p->fnv = Fnv(p->fnv, l.s);
  gRunFnv = Fnv(gRunFnv, l.s);
}

// Shows one page: its title, its lines, padded to the screen's height,
// and the countdown line "page k/n fnv64 <digest> next in NN s".
void ShowPage(int k, uint32_t seconds) {
  const Page& p = gPages[k];
  DisplayClear(1);
  DisplayString("KRAKEN USB CENSUS  ");
  DisplayString(p.title);
  DisplayString("\n");
  for (int i = 0; i < p.n; ++i) {
    DisplayString(p.line[i]);
    DisplayString("\n");
  }
  uint32_t rows = DisplayRows(1);
  for (uint32_t r = static_cast<uint32_t>(p.n) + 3; r < rows; ++r) DisplayString("\n");
  for (uint32_t left = seconds; left > 0; --left) {
    Buf b;
    b.str("\rpage ");
    b.dec(k + 1);
    b.c('/');
    b.dec(gPageCount);
    b.str(" fnv64 ");
    b.hex(p.fnv, 16);
    b.str(" next in ");
    b.c(static_cast<char>('0' + left / 10 % 10));
    b.c(static_cast<char>('0' + left % 10));
    b.str(" s ");
    DisplayString(b.s);
    WaitMsec(1000);
  }
}

/* ----------------------------------------------------------------------
 * Before ExitBootServices: device paths and the USB I/O handles
 * -------------------------------------------------------------------- */

// The UEFI USB I/O protocol (UEFI 2.10, 17.2.4; edk2
// MdePkg/Include/Protocol/UsbIo.h): only the members used are typed.
#pragma pack(push, 1)
struct UsbDeviceDescriptor {  // USB 2.0, 9.6.1 (edk2 IndustryStandard/Usb.h)
  uint8_t length, type;
  uint16_t bcd_usb;
  uint8_t cls, subclass, protocol, max_packet0;
  uint16_t vendor, product, bcd_device;
  uint8_t manufacturer, product_str, serial, configurations;
};
struct UsbInterfaceDescriptor {  // USB 2.0, 9.6.5
  uint8_t length, type, number, alternate, endpoints, cls, subclass, protocol, string;
};
#pragma pack(pop)

struct UsbIo;
typedef EFI_STATUS(EFIAPI* UsbGetDevice)(UsbIo* self, UsbDeviceDescriptor* d);
typedef EFI_STATUS(EFIAPI* UsbGetInterface)(UsbIo* self, UsbInterfaceDescriptor* d);
struct UsbIo {
  void* transfers[6];  // control, bulk, async/sync interrupt, isochronous x2
  UsbGetDevice get_device_descriptor;
  void* get_config_descriptor;
  UsbGetInterface get_interface_descriptor;
  // endpoint, string, languages, port reset: not used
};

EFI_GUID kUsbIoGuid = {0x2B2F68D6, 0x0CD2, 0x44cf, {0x8E, 0x8B, 0xBB, 0xA2, 0x0B, 0x1B, 0x5B, 0x75}};
EFI_GUID kDevicePathGuid = DEVICE_PATH_PROTOCOL;
EFI_GUID kLoadedImageGuid = LOADED_IMAGE_PROTOCOL;

// A device path in short form: "pci 14.0 / usb 3 / hd 1 gpt / file \EFI\BOOT\BOOTX64.EFI".
void PathText(Buf& b, const EFI_DEVICE_PATH_PROTOCOL* node) {
  if (node == nullptr) {
    b.str("(no device path)");
    return;
  }
  for (int i = 0; i < 16; ++i) {
    uint32_t len = node->Length[0] | uint32_t{node->Length[1]} << 8;
    if (node->Type == 0x7F || len < 4) return;  // end (or malformed)
    if (i > 0) b.str(" / ");
    const auto* raw = reinterpret_cast<const uint8_t*>(node);
    if (node->Type == HARDWARE_DEVICE_PATH && node->SubType == HW_PCI_DP && len >= 6) {
      b.str("pci ");
      b.hex(raw[5], 2);  // Device
      b.c('.');
      b.hex(raw[4], 1);  // Function
    } else if (node->Type == MESSAGING_DEVICE_PATH && node->SubType == MSG_USB_DP && len >= 6) {
      b.str("usb ");
      b.dec(raw[4]);  // parent port
      b.str(" if ");
      b.dec(raw[5]);  // interface
    } else if (node->Type == MEDIA_DEVICE_PATH && node->SubType == MEDIA_HARDDRIVE_DP && len >= 42) {
      b.str("hd ");
      b.dec(raw[4] | raw[5] << 8);
      b.str(raw[41] == 2 ? " gpt" : raw[41] == 1 ? " mbr" : " ?");
    } else if (node->Type == MEDIA_DEVICE_PATH && node->SubType == MEDIA_FILEPATH_DP) {
      b.str("file ");
      for (uint32_t j = 4; j + 1 < len && j < 4 + 2 * 40; j += 2) {
        uint8_t ch = raw[j];
        if (ch == 0) break;
        b.c(ch >= 0x20 && ch < 0x7F && raw[j + 1] == 0 ? static_cast<char>(ch) : '?');
      }
    } else if (node->Type == ACPI_DEVICE_PATH) {
      b.str("acpi");
    } else {
      b.c('t');
      b.hex(node->Type, 2);
      b.c('.');
      b.hex(node->SubType, 2);
    }
    node = reinterpret_cast<const EFI_DEVICE_PATH_PROTOCOL*>(raw + len);
  }
  b.str(" / ...");
}

EFI_DEVICE_PATH_PROTOCOL* PathOf(EFI_BOOT_SERVICES* bs, EFI_HANDLE h) {
  EFI_DEVICE_PATH_PROTOCOL* p = nullptr;
  if (EFI_ERROR(bs->HandleProtocol(h, &kDevicePathGuid, reinterpret_cast<VOID**>(&p)))) return nullptr;
  return p;
}

}  // namespace

void UsbCensusBeforeExit(EFI_HANDLE image, EFI_SYSTEM_TABLE* st) {
  EFI_BOOT_SERVICES* bs = st->BootServices;
  Page* p = NewPage("page 0: before ExitBootServices (firmware's view)");
  {
    Buf b;
    b.str("boot device: ");
    EFI_LOADED_IMAGE_PROTOCOL* li = nullptr;
    if (EFI_ERROR(bs->HandleProtocol(image, &kLoadedImageGuid, reinterpret_cast<VOID**>(&li))) ||
        li == nullptr) {
      b.str("(no loaded image protocol)");
    } else {
      PathText(b, PathOf(bs, li->DeviceHandle));
    }
    Rec(p, b);
  }
  UINTN count = 0;
  EFI_HANDLE* handles = nullptr;
  EFI_STATUS s = bs->LocateHandleBuffer(ByProtocol, &kUsbIoGuid, nullptr, &count, &handles);
  Buf head;
  head.str("USB I/O handles: ");
  if (EFI_ERROR(s)) {
    head.str("none (status ");
    head.hex(s, 16);
    head.c(')');
    count = 0;
  } else {
    head.dec(count);
  }
  Rec(p, head);
  uint64_t hubs = 0, shown = 0;
  for (UINTN i = 0; i < count && shown < 40; ++i) {
    UsbIo* io = nullptr;
    if (EFI_ERROR(bs->HandleProtocol(handles[i], &kUsbIoGuid, reinterpret_cast<VOID**>(&io))) ||
        io == nullptr) {
      continue;
    }
    UsbDeviceDescriptor d = {};
    UsbInterfaceDescriptor f = {};
    bool dok = !EFI_ERROR(io->get_device_descriptor(io, &d));
    bool fok = !EFI_ERROR(io->get_interface_descriptor(io, &f));
    Buf b;
    b.str("dev ");
    if (dok) {
      b.hex(d.vendor, 4);
      b.c(':');
      b.hex(d.product, 4);
      b.str(" class ");
      b.hex(d.cls, 2);
    } else {
      b.str("-:- class -");
    }
    b.str(" if ");
    if (fok) {
      b.hex(f.cls, 2);
      b.c('/');
      b.hex(f.subclass, 2);
      b.c('/');
      b.hex(f.protocol, 2);
    } else {
      b.str("-/-/-");
    }
    b.str(" at ");
    PathText(b, PathOf(bs, handles[i]));
    bool hub = (dok && d.cls == 0x09) || (fok && f.cls == 0x09);
    if (hub) {
      b.str(" HUB: unsupported");
      ++hubs;
    } else if ((dok && d.cls == 0xE0) || (fok && f.cls == 0xE0)) {
      b.str(" (wireless: ignored)");
    }
    Rec(p, b);
    ++shown;
  }
  if (handles != nullptr) bs->FreePool(handles);
  Buf t;
  t.str("hubs: ");
  t.dec(hubs);
  if (count > shown) {
    t.str(" (list cut at ");
    t.dec(shown);
    t.c(')');
  }
  Rec(p, t);
}

/* ----------------------------------------------------------------------
 * After ExitBootServices: the controllers
 * -------------------------------------------------------------------- */

namespace {

constexpr uint64_t kWindow = 0x10000;  // registers read lie in BAR0's first 64 KiB
constexpr int kMaxCtl = 4;
constexpr int kMaxPorts = 32;

struct Ctl {
  PciFunctionId id;
  uint16_t vendor, device, command;
  uint64_t bar;
  bool usable;  // memory decoding on and a BAR the firmware assigned
  uint64_t op, rt, db;
  uint32_t max_ports;
  uint64_t legacy;  // offset of USB Legacy Support, or 0
  char proto[kMaxPorts + 1];  // per port: '2', '3' or '?'
  uint32_t last[kMaxPorts];   // last PORTSC seen by the live table
  bool reset_ok;
  const char* handoff;
};

Ctl gCtl[kMaxCtl];
int gCtlCount = 0;

uint32_t Rd32(const Ctl& c, uint64_t o) { return *reinterpret_cast<volatile uint32_t*>(c.bar + o); }
void Wr32(const Ctl& c, uint64_t o, uint32_t v) { *reinterpret_cast<volatile uint32_t*>(c.bar + o) = v; }
uint32_t Cfg32(const PciFunctionId& f, uint32_t o) {
  return *reinterpret_cast<volatile uint32_t*>(EcamFunction(f.segment, f.bus, f.dev, f.fn) + o);
}

template <typename F>
bool WaitFor(F done, uint64_t ms) {
  for (uint64_t i = 0; i <= ms; ++i) {
    if (done()) return true;
    WaitMsec(1);
  }
  return false;
}

void Bdf(Buf& b, const PciFunctionId& f) {
  b.hex(f.bus, 2);
  b.c(':');
  b.hex(f.dev, 2);
  b.c('.');
  b.hex(f.fn, 1);
}

// Every class 0C0330h function (xHCI, PCI code and ID 22.0), in bus order.
// Configuration reads only (the ECAM the board check's walk mapped).
void FindControllers() {
  uint64_t records = (gMcfg->header.length - sizeof(MCFG)) / sizeof(MCFGRecord);
  const auto* record = reinterpret_cast<const MCFGRecord*>(gMcfg + 1);
  for (uint64_t i = 0; i < records; ++i) {
    for (uint64_t bus = record[i].start_bus_number; bus <= record[i].end_bus_number; ++bus) {
      for (uint64_t dev = 0; dev < 32; ++dev) {
        for (uint64_t fn = 0; fn < 8; ++fn) {
          PciFunctionId id = {record[i].pci_segment_group, static_cast<uint8_t>(bus),
                              static_cast<uint8_t>(dev), static_cast<uint8_t>(fn)};
          uint32_t vd = Cfg32(id, 0x00);
          if ((vd & 0xFFFF) == 0xFFFF) {
            if (fn == 0) break;
            continue;
          }
          uint32_t cls = Cfg32(id, 0x08) >> 8;
          if (cls == 0x0C0330 && gCtlCount < kMaxCtl) {
            Ctl& c = gCtl[gCtlCount++];
            c = {};
            c.id = id;
            c.vendor = static_cast<uint16_t>(vd);
            c.device = static_cast<uint16_t>(vd >> 16);
            c.command = static_cast<uint16_t>(Cfg32(id, 0x04));
            uint32_t lo = Cfg32(id, 0x10);
            c.bar = lo & ~0xFull;
            if ((lo & 0x6) == 0x4) c.bar |= uint64_t{Cfg32(id, 0x14)} << 32;
            c.usable = (lo & 1) == 0 && c.bar != 0 && (c.command & kPCICommandMemoryEnable) != 0;
          }
          if (fn == 0 && ((Cfg32(id, 0x0C) >> 16) & 0x80) == 0) break;
        }
      }
    }
  }
}

// One port row: PORTSC (5.4.8) raw and decoded.
void PortRow(Page* p, const Ctl& c, uint32_t port, uint32_t v) {
  Buf b;
  b.str("  port ");
  if (port < 10) b.c(' ');
  b.dec(port);
  b.str(" usb");
  b.c(c.proto[port - 1]);
  b.str(" PORTSC ");
  b.hex(v, 8);
  b.str(" CCS ");
  b.dec(v & 1);                 // bit 0
  b.str(" PED ");
  b.dec(v >> 1 & 1);            // bit 1
  b.str(" PR ");
  b.dec(v >> 4 & 1);            // bit 4
  b.str(" PLS ");
  b.dec(v >> 5 & 0xF);          // 8:5
  b.str(" speed ");
  b.dec(v >> 10 & 0xF);         // 13:10 (7.2.2.1.1: 1 FS, 2 LS, 3 HS, 4 SS)
  b.str(" CSC ");
  b.dec(v >> 17 & 1);           // bit 17
  b.str(" | PP ");
  b.dec(v >> 9 & 1);            // bit 9
  b.str(" OCA ");
  b.dec(v >> 3 & 1);            // bit 3
  b.str(" OCC ");
  b.dec(v >> 20 & 1);           // bit 20
  b.str(" advisory");
  Rec(p, b);
}

uint32_t PortSc(const Ctl& c, uint32_t port) { return Rd32(c, c.op + 0x400 + 0x10 * (port - 1)); }

// The controller's page: capability registers (5.3), the extended
// capability list (7), the protocol ranges (7.2), the operational state,
// the hand-off (4.22.1, 7.1), the port table.
void ControllerPage(Ctl& c, int index) {
  static const char* kTitles[kMaxCtl] = {"controller 1", "controller 2", "controller 3", "controller 4"};
  Page* p = NewPage(kTitles[index]);
  Buf b;
  b.str("xHCI ");
  Bdf(b, c.id);
  b.c(' ');
  b.hex(c.vendor, 4);
  b.c(':');
  b.hex(c.device, 4);
  b.str(" command ");
  b.hex(c.command, 4);
  b.str(" BAR0 ");
  b.hex(c.bar, 12);
  Rec(p, b);
  if (!c.usable) {
    Buf s;
    s.str("memory decoding off or no BAR as found: skipped (nothing written)");
    Rec(p, s);
    c.handoff = "skipped";
    return;
  }
  MapDeviceRegisters(c.bar, c.bar + kWindow);
  uint32_t cap0 = Rd32(c, 0x00), hcs1 = Rd32(c, 0x04), hcs2 = Rd32(c, 0x08), hcs3 = Rd32(c, 0x0C);
  uint32_t hcc1 = Rd32(c, 0x10), dboff = Rd32(c, 0x14), rtsoff = Rd32(c, 0x18), hcc2 = Rd32(c, 0x1C);
  c.op = cap0 & 0xFF;          // CAPLENGTH (5.3.1)
  c.db = dboff & ~3u;          // 5.3.7
  c.rt = rtsoff & ~0x1Fu;      // 5.3.8
  c.max_ports = hcs1 >> 24;    // MaxPorts (5.3.3)
  {
    Buf s;
    s.str("CAPLENGTH ");
    s.hex(cap0 & 0xFF, 2);
    s.str(" HCIVERSION ");
    s.hex(cap0 >> 16, 4);
    s.str(" HCSPARAMS1-3 ");
    s.hex(hcs1, 8);
    s.c(' ');
    s.hex(hcs2, 8);
    s.c(' ');
    s.hex(hcs3, 8);
    Rec(p, s);
  }
  {
    Buf s;
    s.str("MaxSlots ");
    s.dec(hcs1 & 0xFF);
    s.str(" MaxIntrs ");
    s.dec(hcs1 >> 8 & 0x7FF);
    s.str(" MaxPorts ");
    s.dec(c.max_ports);
    s.str(" scratchpads ");
    s.dec((hcs2 >> 27 & 0x1F) | (hcs2 >> 21 & 0x1F) << 5);  // 5.3.4: Lo 31:27, Hi 25:21
    s.str(" ERSTMax ");
    s.dec(hcs2 >> 4 & 0xF);
    Rec(p, s);
  }
  {
    Buf s;
    s.str("HCCPARAMS1 ");
    s.hex(hcc1, 8);
    s.str(" (AC64 ");
    s.dec(hcc1 & 1);
    s.str(" CSZ ");
    s.dec(hcc1 >> 2 & 1);
    s.str(" PPC ");
    s.dec(hcc1 >> 3 & 1);
    s.str(") HCCPARAMS2 ");
    s.hex(hcc2, 8);
    s.str(" DBOFF ");
    s.hex(dboff, 8);
    s.str(" RTSOFF ");
    s.hex(rtsoff, 8);
    Rec(p, s);
  }
  if (c.max_ports > kMaxPorts || c.op + 0x400 + 0x10 * kMaxPorts > kWindow) {
    Buf s;
    s.str("MaxPorts or operational registers out of range: skipped");
    Rec(p, s);
    c.usable = false;
    c.handoff = "skipped";
    return;
  }
  for (uint32_t i = 0; i < c.max_ports; ++i) c.proto[i] = '?';
  // The extended capabilities (5.3.6 xECP, 7: ID 7:0, next 15:8 in dwords).
  uint64_t at = uint64_t{hcc1 >> 16} << 2;
  Buf list;
  list.str("xECP:");
  for (int n = 0; at != 0 && at + 16 <= kWindow && n < 64; ++n) {
    uint32_t cap = Rd32(c, at);
    uint32_t id = cap & 0xFF;
    if (list.n < 100) {
      list.c(' ');
      list.hex(id, 2);
      list.c('@');
      list.hex(at, 4);
    }
    if (id == 1 && c.legacy == 0) c.legacy = at;
    if (id == 2) {  // Supported Protocol (7.2)
      uint32_t name = Rd32(c, at + 4), ports = Rd32(c, at + 8);
      uint32_t offset = ports & 0xFF, count = ports >> 8 & 0xFF;
      Buf s;
      s.str("protocol ");
      for (int k = 0; k < 4; ++k) {
        char ch = static_cast<char>(name >> (8 * k));
        s.c(ch >= 0x20 && ch < 0x7F ? ch : '?');
      }
      s.c(' ');
      s.hex(cap >> 24, 2);
      s.c('.');
      s.hex(cap >> 16 & 0xFF, 2);
      s.str(" ports ");
      s.dec(offset);
      s.str("..");
      s.dec(offset + count - 1);
      s.str(" PSIC ");
      s.dec(ports >> 28);
      Rec(p, s);
      for (uint32_t q = offset; q < offset + count && q >= 1 && q <= c.max_ports; ++q) {
        c.proto[q - 1] = (cap >> 24) >= 3 ? '3' : '2';
      }
    }
    uint32_t next = cap >> 8 & 0xFF;
    at = next == 0 ? 0 : at + 4 * uint64_t{next};
  }
  Rec(p, list);
  {
    Buf s;
    s.str("before: USBCMD ");
    s.hex(Rd32(c, c.op), 8);
    s.str(" USBSTS ");
    s.hex(Rd32(c, c.op + 4), 8);
    if (c.legacy != 0) {
      s.str(" USBLEGSUP ");
      s.hex(Rd32(c, c.legacy), 8);
      s.str(" USBLEGCTLSTS ");
      s.hex(Rd32(c, c.legacy + 4), 8);
    }
    Rec(p, s);
  }
  // The hand-off (4.22.1): set HC OS Owned (bit 24), wait up to 1 s for the
  // firmware to clear HC BIOS Owned (bit 16).
  if (c.legacy == 0) {
    c.handoff = "no legacy support capability";
  } else {
    Wr32(c, c.legacy, Rd32(c, c.legacy) | (1u << 24));
    bool released = WaitFor([&] { return (Rd32(c, c.legacy) & (1u << 16)) == 0; }, 1000);
    c.handoff = released ? "released by the firmware" : "FIRMWARE KEEPS IT";
  }
  {
    Buf s;
    s.str("hand-off: ");
    s.str(c.handoff);
    Rec(p, s);
  }
  {
    Buf s;
    s.str("after:  USBCMD ");
    s.hex(Rd32(c, c.op), 8);
    s.str(" USBSTS ");
    s.hex(Rd32(c, c.op + 4), 8);
    if (c.legacy != 0) {
      s.str(" USBLEGSUP ");
      s.hex(Rd32(c, c.legacy), 8);
      s.str(" USBLEGCTLSTS ");
      s.hex(Rd32(c, c.legacy + 4), 8);
    }
    Rec(p, s);
  }
  for (uint32_t q = 1; q <= c.max_ports; ++q) {
    c.last[q - 1] = PortSc(c, q);
    PortRow(p, c, q, c.last[q - 1]);
  }
}

// The live port table: every port of every usable controller, read every
// 50 ms; a change of CCS or speed is an event. Ends after
// KRAKEN_BOARD_USB_LIVE_S seconds with no change (at most 15 minutes).
// Only reads. Shown in place; its final state and the events are the page.
struct Event {
  uint8_t ctl, port, ccs, speed;
  uint32_t t;  // seconds since the table started
};
Event gEvents[40];
int gEventCount = 0;
bool gLogFull = false;

void DrawLive(uint32_t t, uint32_t quiet) {
  DisplayClear(1);
  DisplayString("KRAKEN USB CENSUS  live port table: plug now (one device at a time)\n");
  for (int i = 0; i < gCtlCount; ++i) {
    const Ctl& c = gCtl[i];
    if (!c.usable) continue;
    Buf b;
    b.str("ctl ");
    b.dec(i + 1);
    b.c(' ');
    Bdf(b, c.id);
    b.str(":");
    for (uint32_t q = 1; q <= c.max_ports; ++q) {
      uint32_t v = c.last[q - 1];
      b.c(' ');
      b.dec(q);
      b.c('=');
      b.c((v & 1) ? static_cast<char>('0' + (v >> 10 & 0xF)) : '-');
    }
    DisplayString(b.s);
    DisplayString("\n");
  }
  for (int e = 0; e < gEventCount; e += 4) {
    Buf b;
    for (int k = e; k < e + 4 && k < gEventCount; ++k) {
      b.str(" e");
      b.dec(k + 1);
      b.c(' ');
      b.dec(gEvents[k].ctl);
      b.c('.');
      b.dec(gEvents[k].port);
      b.str(gEvents[k].ccs ? " in s" : " out s");
      b.dec(gEvents[k].speed);
      b.str(" t");
      b.dec(gEvents[k].t);
    }
    DisplayString(b.s);
    DisplayString("\n");
  }
  if (gLogFull) DisplayString("log full\n");
  Buf b;
  b.str("events ");
  b.dec(gEventCount);
  b.str("  t ");
  b.dec(t);
  b.str(" s  quiet ");
  b.dec(quiet);
  b.c('/');
  b.dec(KRAKEN_BOARD_USB_LIVE_S);
  b.str(" s\n");
  DisplayString(b.s);
}

void LiveTable() {
  uint32_t quiet_ms = 0, t_ms = 0;
  uint32_t drawn_s = ~0u;
  bool changed = true;
  while (quiet_ms < KRAKEN_BOARD_USB_LIVE_S * 1000u && t_ms < 15u * 60 * 1000) {
    for (int i = 0; i < gCtlCount; ++i) {
      Ctl& c = gCtl[i];
      if (!c.usable) continue;
      for (uint32_t q = 1; q <= c.max_ports; ++q) {
        uint32_t v = PortSc(c, q);
        uint32_t was = c.last[q - 1];
        if (((v ^ was) & 1) != 0 || ((v & 1) && ((v ^ was) >> 10 & 0xF) != 0)) {
          if (gEventCount < 40) {
            gEvents[gEventCount++] = {static_cast<uint8_t>(i + 1), static_cast<uint8_t>(q),
                                      static_cast<uint8_t>(v & 1),
                                      static_cast<uint8_t>(v >> 10 & 0xF), t_ms / 1000};
          } else {
            gLogFull = true;
          }
          changed = true;
        }
        c.last[q - 1] = v;
      }
    }
    if (changed) quiet_ms = 0;
    if (changed || t_ms / 1000 != drawn_s) {
      DrawLive(t_ms / 1000, quiet_ms / 1000);
      drawn_s = t_ms / 1000;
      changed = false;
    }
    WaitMsec(50);
    t_ms += 50;
    quiet_ms += 50;
  }
  Page* p = NewPage("live port table (final state and events)");
  for (int i = 0; i < gCtlCount; ++i) {
    const Ctl& c = gCtl[i];
    if (!c.usable) continue;
    Buf b;
    b.str("ctl ");
    b.dec(i + 1);
    b.str(" final:");
    for (uint32_t q = 1; q <= c.max_ports; ++q) {
      uint32_t v = c.last[q - 1];
      b.c(' ');
      b.dec(q);
      b.c('=');
      b.c((v & 1) ? static_cast<char>('0' + (v >> 10 & 0xF)) : '-');
    }
    Rec(p, b);
  }
  for (int e = 0; e < gEventCount; e += 4) {
    Buf b;
    b.str("events");
    for (int k = e; k < e + 4 && k < gEventCount; ++k) {
      b.str(" e");
      b.dec(k + 1);
      b.c(' ');
      b.dec(gEvents[k].ctl);
      b.c('.');
      b.dec(gEvents[k].port);
      b.str(gEvents[k].ccs ? " in s" : " out s");
      b.dec(gEvents[k].speed);
      b.str(" t");
      b.dec(gEvents[k].t);
    }
    Rec(p, b);
  }
  Buf b;
  b.str("events ");
  b.dec(gEventCount);
  b.str(gLogFull ? " (log full)" : "");
  b.str(" over ");
  b.dec(t_ms / 1000);
  b.str(" s");
  Rec(p, b);
}

// After everything read-only: stop and reset each controller (5.4.1:
// HCRST only while halted, which must happen within 16 ms; the first
// register access 1 ms after HCRST is set, as Linux does for Intel
// controllers), then show its ports again; the census's result.
void ResetPage() {
  Page* p = NewPage("after the controllers' reset; B-U1 result");
  bool all = true;
  for (int i = 0; i < gCtlCount; ++i) {
    Ctl& c = gCtl[i];
    Buf b;
    b.str("ctl ");
    b.dec(i + 1);
    b.c(' ');
    Bdf(b, c.id);
    if (!c.usable) {
      b.str(": skipped");
      Rec(p, b);
      continue;
    }
    Wr32(c, c.op, Rd32(c, c.op) & ~1u);
    bool halted = WaitFor([&] { return (Rd32(c, c.op + 4) & 1) != 0; }, 20);
    bool reset = false;
    if (halted) {
      Wr32(c, c.op, 2u);  // HCRST
      WaitMsec(1);
      reset = WaitFor([&] { return (Rd32(c, c.op) & 2u) == 0 && (Rd32(c, c.op + 4) & (1u << 11)) == 0; },
                      1000);
    }
    c.reset_ok = reset;
    all = all && reset && c.handoff[0] != 'F';
    b.str(!halted ? ": DID NOT HALT" : reset ? ": reset done" : ": RESET DID NOT COMPLETE");
    b.str(" USBSTS ");
    b.hex(Rd32(c, c.op + 4), 8);
    Rec(p, b);
    for (uint32_t q = 1; q <= c.max_ports; q += 4) {
      Buf r;
      r.str("  ports");
      for (uint32_t k = q; k < q + 4 && k <= c.max_ports; ++k) {
        r.c(' ');
        r.dec(k);
        r.c('=');
        r.hex(PortSc(c, k), 8);
      }
      Rec(p, r);
    }
  }
  Buf r;
  r.str("B-U1 RESULT: ");
  if (gCtlCount == 0) {
    r.str("FAIL: no xHCI controller");
  } else {
    r.str(all ? "PASS" : "FAIL: a hand-off or a reset did not complete");
  }
  r.str(" controllers ");
  r.dec(gCtlCount);
  Rec(p, r);
  Buf d;
  d.str("run fnv64 (all census lines so far) ");
  d.hex(gRunFnv, 16);
  Rec(p, d);
}

}  // namespace

void UsbCensus() {
  if (gPageCount == 0) {  // page 0 needs boot services: missing only if the hook did not run
    Page* p = NewPage("page 0: before ExitBootServices (firmware's view)");
    Buf b;
    b.str("not recorded");
    Rec(p, b);
  }
  FindControllers();
  for (int i = 0; i < gCtlCount; ++i) ControllerPage(gCtl[i], i);
  if (gCtlCount == 0) {
    Page* p = NewPage("no controller");
    Buf b;
    b.str("no class 0C0330 function");
    Rec(p, b);
  }
  // The read-only pages (and the hand-off results), twice round, then the
  // live table, then the resets.
  int read_only = gPageCount;
  for (int cycle = 0; cycle < 2; ++cycle) {
    for (int k = 0; k < read_only; ++k) ShowPage(k, KRAKEN_BOARD_COUNTDOWN_S);
  }
  LiveTable();
  ResetPage();
  // The last two pages (the live table's record and the result) held as
  // the others.
  for (int k = read_only; k < gPageCount; ++k) ShowPage(k, KRAKEN_BOARD_COUNTDOWN_S);
  DisplayClear(1);
}
