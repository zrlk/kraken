// volatile_check.py --self-test: each line ending in "// hit" is a compound
// assignment or ++/-- on a volatile object, which the check must find; no
// other line may be found. Only parsed (clang -fsyntax-only), never built.
#include <stdint.h>

typedef volatile uint32_t Reg32;
struct Regs {
  uint32_t ctl;
  uint64_t count;
};

volatile uint32_t v;
Reg32 r;
volatile Regs regs;
volatile uint32_t* p;
uint32_t* volatile q;
volatile uint32_t a[4];
uint32_t plain;

void Cases(volatile uint32_t* mmio) {
  ++v;  // hit
  --v;  // hit
  v++;  // hit
  v--;  // hit
  v |= 1;  // hit
  v += 2;  // hit
  r++;  // hit
  r &= 3;  // hit
  regs.ctl++;  // hit
  regs.count -= 1;  // hit
  a[1]--;  // hit
  (*p)++;  // hit
  mmio[2]++;  // hit
  ++mmio[3];  // hit
  mmio[4] ^= 5;  // hit
  q++;  // hit
  q += 1;  // hit
  // Not hits: a pointer to volatile is not volatile; a plain object; the
  // explicit read and then write the fix uses.
  p++;
  ++p;
  p += 2;
  mmio++;
  plain++;
  plain |= 1;
  v = v + 1;
  mmio[2] = mmio[2] | 1;
  uint32_t x = v;
  x++;
  (void)x;
}
