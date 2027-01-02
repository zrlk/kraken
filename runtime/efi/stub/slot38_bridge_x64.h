/*
 * Kraken EFI stub, x86-64: slots 24-38 of gKabi and gSccKabiTarget without DOMAINS
 * (runtime_x64.cc, which includes this once). With DOMAINS they are the domain routines and
 * KRAKEN_ABSENT_DOM is empty. Without DOMAINS each is an absent-slot fault entry
 * (KRAKEN_ABSENT_DOM), except slot 38 under COLOURS=1: the E11 bridge.
 *
 * The E11 bridge: a COLOURS=1 image without DOMAINS gives every
 * unit slot 38, the heal leaf (heal_x64.cc), with no marker section. There the leaf has count
 * mode only, except in the marker's non-DOMAINS test image (GC_MARKER_TEST=2, KRAKEN_HEAL_MARK: the
 * trusted heal_mark_x64, whose cycle is the only mark cycle HealCycleBegin admits); with no cycle
 * published a heal call is slot 38's UnitFault. build.sh refuses the bridge with GC_MARKER_TEST=1
 * and GC_MARKER=1 needs DOMAINS, so the bridge never meets it. Slots 24-37 stay absent.
 * KRAKEN_SLOT38_BRIDGE is slot 38's word in gSccKabiTarget and in gKabi: the leaf itself, no
 * slot entry (a leaf runs on the unit's stack).
 */
#ifndef KRAKEN_EFI_SLOT38_BRIDGE_X64_H_
#define KRAKEN_EFI_SLOT38_BRIDGE_X64_H_

#if defined(KRAKEN_DOMAINS) && KRAKEN_DOMAINS
#define KRAKEN_ABSENT_DOM(X)
#define KRAKEN_SLOT38_BRIDGE
#elif defined(KRAKEN_COLOURS) && KRAKEN_COLOURS
extern "C" void SccKabiLeaf38();  // heal_x64.cc
#define KRAKEN_ABSENT_DOM(X) \
  X(24) X(25) X(26) X(27) X(28) X(29) X(30) X(31) X(32) X(33) X(34) X(35) X(36) X(37)
#define KRAKEN_SLOT38_BRIDGE KABI(SccKabiLeaf38),
#else
#define KRAKEN_ABSENT_DOM(X) \
  X(24) X(25) X(26) X(27) X(28) X(29) X(30) X(31) X(32) X(33) X(34) X(35) X(36) X(37) X(38)
#define KRAKEN_SLOT38_BRIDGE
#endif

#endif  // KRAKEN_EFI_SLOT38_BRIDGE_X64_H_
