/*
 * Kraken EFI stub, x86-64: the fault entries of a non-domain unit's routine table, and the list of
 * the slots they fill (DOMAINS images; trusted, tools/runtime_trusted.txt).
 *
 * A unit whose GC maps are version 3 with F bit 0 clear is not a domain unit: its maps carry no
 * pair records, so it must hold no domain record pointer, so it must reach no domain routine. Every
 * slot that this image's gKabi fills with a real routine but that a non-DOMAINS image built with
 * the same other knobs leaves absent is, for such a unit, an entry whose routine ends the unit with
 * a fault frame naming the slot: today 24-37, 39-48 with DOMAINS_OPASS, and 52 with ALARM_SLOTS.
 * Slot 38 (the heal leaf) is the exception. KabiNoDomEntry names the entry for each listed slot;
 * the reach check (gctab_x64.cc, SccGcReachCheck) requires the loaded table to hold exactly these
 * words in those slots. The table's fill (runtime_x64.cc, KabiNoDomRoutine) is untrusted.
 *
 * What stays untrusted here: the entries' text comes from KRAKEN_KABI_ENTRY_CALL (runtime_x64.h,
 * the guard every slot entry has), and the routines end in UnitFault (runtime_x64.cc). Both only
 * end the unit; neither reaches a domain routine.
 */
#include "runtime_x64.h"

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#if defined(KRAKEN_DOMAINS_OPASS) && KRAKEN_DOMAINS_OPASS
constexpr bool kNoDomOpass = true;
#define KRAKEN_NODOM_PASS(X)                                                                   \
  X(39, SccKabiNoDomEntry39, SccRtNoDom39) X(40, SccKabiNoDomEntry40, SccRtNoDom40)            \
  X(41, SccKabiNoDomEntry41, SccRtNoDom41) X(42, SccKabiNoDomEntry42, SccRtNoDom42)            \
  X(43, SccKabiNoDomEntry43, SccRtNoDom43) X(44, SccKabiNoDomEntry44, SccRtNoDom44)            \
  X(45, SccKabiNoDomEntry45, SccRtNoDom45) X(46, SccKabiNoDomEntry46, SccRtNoDom46)            \
  X(47, SccKabiNoDomEntry47, SccRtNoDom47) X(48, SccKabiNoDomEntry48, SccRtNoDom48)
#else
constexpr bool kNoDomOpass = false;
#define KRAKEN_NODOM_PASS(X)
#endif
#if defined(KRAKEN_ALARM_SLOTS) && KRAKEN_ALARM_SLOTS
constexpr bool kNoDomAlarm = true;
#define KRAKEN_NODOM_ALARM(X) X(52, SccKabiNoDomEntry52, SccRtNoDom52)
#else
constexpr bool kNoDomAlarm = false;
#define KRAKEN_NODOM_ALARM(X)
#endif
#if defined(KRAKEN_COLOURS) && KRAKEN_COLOURS
constexpr bool kNoDomColours = true;
#else
constexpr bool kNoDomColours = false;
#endif
/* The list the entries are generated from: (slot, its entry, its routine), the names spelled out
   (no token paste, as in runtime_x64.cc). */
#define KRAKEN_NODOM_ABSENT(X)                                                                 \
  X(24, SccKabiNoDomEntry24, SccRtNoDom24) X(25, SccKabiNoDomEntry25, SccRtNoDom25)            \
  X(26, SccKabiNoDomEntry26, SccRtNoDom26) X(27, SccKabiNoDomEntry27, SccRtNoDom27)            \
  X(28, SccKabiNoDomEntry28, SccRtNoDom28) X(29, SccKabiNoDomEntry29, SccRtNoDom29)            \
  X(30, SccKabiNoDomEntry30, SccRtNoDom30) X(31, SccKabiNoDomEntry31, SccRtNoDom31)            \
  X(32, SccKabiNoDomEntry32, SccRtNoDom32) X(33, SccKabiNoDomEntry33, SccRtNoDom33)            \
  X(34, SccKabiNoDomEntry34, SccRtNoDom34) X(35, SccKabiNoDomEntry35, SccRtNoDom35)            \
  X(36, SccKabiNoDomEntry36, SccRtNoDom36) X(37, SccKabiNoDomEntry37, SccRtNoDom37)            \
  KRAKEN_NODOM_PASS(X) KRAKEN_NODOM_ALARM(X)
/* The slot kinds it must equal, from the same knobs: real in this image's gKabi (0-38, 39-48
   with DOMAINS_OPASS, 51-54 with ALARM_SLOTS: KABI_ALARM_SLOTS in runtime_x64.cc), and absent in a
   non-DOMAINS image (KRAKEN_ABSENT_DOM: 24-37, and 38 without COLOURS; KRAKEN_ABSENT_PASS: 39-48;
   KRAKEN_ABSENT_ALARM: 49, 50 and 52 with ALARM_SLOTS, else 49-54). */
constexpr bool KabiRealWithDomains(uint64_t i) {
  return i < 39 || (kNoDomOpass && i < 49) || (kNoDomAlarm && i >= 51 && i < kSccKabiSlotCount);
}
constexpr bool KabiAbsentWithoutDomains(uint64_t i) {
  return (i >= 24 && i < 38) || (i == 38 && !kNoDomColours) || (i >= 39 && i < 49) ||
         (kNoDomAlarm ? (i == 49 || i == 50 || i == 52) : (i >= 49 && i < kSccKabiSlotCount));
}
constexpr bool KabiNoDomAbsent(uint64_t i) {
  return KabiAbsentWithoutDomains(i) && i != 38 && KabiRealWithDomains(i);
}
constexpr bool NoDomListOk() {
  bool in[kSccKabiSlotCount] = {};
#define KRAKEN_NODOM_MARK(n, e, f) in[n] = true;
  KRAKEN_NODOM_ABSENT(KRAKEN_NODOM_MARK)
#undef KRAKEN_NODOM_MARK
  for (uint64_t i = 0; i < kSccKabiSlotCount; ++i) {
    if (in[i] != KabiNoDomAbsent(i)) return false;
  }
  return true;
}
static_assert(NoDomListOk(), "KRAKEN_NODOM_ABSENT must list exactly the slots real here and absent without DOMAINS, 38 excepted");
#define KRAKEN_NODOM_DEF(n, e, f)                                                             \
  extern "C" [[noreturn]] KRAKEN_SCC_ABI void f() {                                           \
    UnitFault(n, UnitReturnAddress(), "slot " #n " is not provided to a unit that is not a domain unit"); \
  }
KRAKEN_NODOM_ABSENT(KRAKEN_NODOM_DEF)
#undef KRAKEN_NODOM_DEF
#define KRAKEN_NODOM_DECL(n, e, f) void e();
extern "C" {
KRAKEN_NODOM_ABSENT(KRAKEN_NODOM_DECL)
}
#undef KRAKEN_NODOM_DECL
// The entries, guarded as every slot entry (KRAKEN_KABI_ENTRY_CALL), each calling its routine.
#define KRAKEN_NODOM_ENTRY(n, e, f) KRAKEN_KABI_ENTRY_CALL(#e, n, #f)
__asm__(".text\n" KRAKEN_NODOM_ABSENT(KRAKEN_NODOM_ENTRY));
#undef KRAKEN_NODOM_ENTRY

/* Slot i's fault entry (runtime_x64.h), or nullptr when slot i is not listed. */
const void* KabiNoDomEntry(uint64_t i) {
  switch (i) {
#define KRAKEN_NODOM_CASE(n, e, f) \
  case n:                          \
    return reinterpret_cast<const void*>(&e);
    KRAKEN_NODOM_ABSENT(KRAKEN_NODOM_CASE)
#undef KRAKEN_NODOM_CASE
    default:
      return nullptr;
  }
}
#endif  // KRAKEN_DOMAINS
