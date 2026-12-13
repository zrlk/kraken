/*
 * Kraken EFI stub: the image's identity (build.sh: KRAKEN_IMAGE_*). One line,
 *   image: rt <commit>[+dirty] unit <sha256 prefix> env <build-env hash>
 * printed before the unit's terminal frame (runtime_x64.cc), in PANIC
 * (debug.cc) and at the diagnostic halts, so that a screenshot of a run's last screen ties the
 * run to the build the board sheet expects.
 */
#ifndef KRAKEN_EFI_IMAGE_ID_H_
#define KRAKEN_EFI_IMAGE_ID_H_

#include "debug.h"  // DisplayString

#if !defined(KRAKEN_IMAGE_REV) || !defined(KRAKEN_IMAGE_DIRTY) || \
    !defined(KRAKEN_IMAGE_UNIT) || !defined(KRAKEN_IMAGE_ENV)
#error "build with runtime/efi/build.sh: it says what the image is"
#endif

inline void PrintImageIdentity() {
  DisplayString("image: rt " KRAKEN_IMAGE_REV);
  if (KRAKEN_IMAGE_DIRTY) DisplayString("+dirty");
  DisplayString(" unit " KRAKEN_IMAGE_UNIT " env " KRAKEN_IMAGE_ENV "\n");
}

#endif  // KRAKEN_EFI_IMAGE_ID_H_
