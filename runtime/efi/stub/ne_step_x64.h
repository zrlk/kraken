/*
 * Kraken EFI stub, x86-64: the name-edge step driver (ne_step_x64.cc; build.sh NE_STEP, the DOMAINS marker image
 * only). Untrusted, test-image code. Its hooks are macros defined at the ends of mark_x64.h (the flipper's points
 * and the walk log, in marker_roots_x64.cc), dom_k10_x64.h (the gate, in SccRtDomIsdeadp) and thread_x64.h (the
 * actor's placement, in SccRtSpawn), each used on an existing line and empty without NE_STEP.
 */
#ifndef KRAKEN_EFI_NE_STEP_X64_H_
#define KRAKEN_EFI_NE_STEP_X64_H_

#include <stdint.h>  // clang's own header

#if defined(KRAKEN_NE_STEP) && KRAKEN_NE_STEP
struct SccTcb;
struct SpawnInit;
// SccRtDomIsdeadp's head (the calling thread, at its routine call): an actor's gate.
void NeStepGate(uint64_t name, uint64_t target);
// After MarkThreadRoots (masked): t was walked in gen, by its checkpoint (path 0) or the stopped sweep (1).
void NeStepWalk(const SccTcb* t, uint64_t gen, uint64_t path);
// The flipper: MarkFlip's end; before MarkFlipDone's loop; after the term.
void NeStepFlip(uint64_t gen);
void NeStepFlipDone(uint64_t gen);
void NeStepTerm(uint64_t gen);
// SccRtSpawn's placement (masked): to, or for a unit spawn the CPU its actor index gives.
uint32_t NeStepPlace(SccTcb* t, const SpawnInit* in, uint32_t to);
#endif

#endif  // KRAKEN_EFI_NE_STEP_X64_H_
