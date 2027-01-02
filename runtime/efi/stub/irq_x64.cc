// Kraken EFI stub, x86-64: the interrupt vector registry (irq_x64.h).

#include "irq_x64.h"

#include <stddef.h>  // clang's own header: offsetof

#include "debug.h"
#include "x64.h"
#include "ord_x64.h"
#include "thread_x64.h"  // CpuCall: a space written on its CPU
#include "frame_alloc_x64.h"  // BootCarvePages: the APs' registries

IrqVector gIrqVectors[256];

extern Cpu gCpus[kMaxCpus];  // stub_x64.cc
extern "C" uint32_t gCpuCount;  // stub_x64.cc: the CPUs started
extern volatile uint64_t gAwakeCpus;  // stub_x64.cc: CPUs awake (WakeupAPs)

namespace {
// CPU 0's space (gIrqVectors), and every CPU's until IrqSpacesSplit;
// the APs' spaces, each written by its own CPU once it runs.
IrqSpace gIrqShared = {gIrqVectors, {0, 0, 0}, 0, 0};
IrqSpace gIrqSpaces[kMaxCpus];

IrqSpace& SpaceOf(uint32_t cpu) { return *gCpus[cpu].irq_space; }

void Reserve(IrqSpace& sp, uint32_t vector) {
  const uint32_t i = vector - kIrqFirstDeviceVector;
  if ((sp.taken[i / 64] >> (i % 64) & 1) == 0) {
    sp.taken[i / 64] |= uint64_t{1} << (i % 64);
    ++sp.used;
  }
}

// On the space's writer (or the BSP before the CPUs run).
uint32_t AllocateHere(IrqSpace& sp, IrqHandler handler, uint64_t env, const char* name) {
  for (uint32_t w = 0; w < 3; ++w) {
    const uint64_t free = ~sp.taken[w] & (w == 2 ? (uint64_t{1} << (kIrqDeviceVectors - 128)) - 1 : ~uint64_t{0});
    if (free == 0) continue;
    const uint32_t i = w * 64 + static_cast<uint32_t>(__builtin_ctzll(free));
    sp.taken[w] |= uint64_t{1} << (i % 64);
    ++sp.used;
    const uint32_t vector = kIrqFirstDeviceVector + i;
    IrqVector& v = sp.table[vector];
    v.env = env;
    v.count = 0;
    v.name = name;
    // Published last: IrqDispatch reads env only after it sees the handler.
    OrdStore64(reinterpret_cast<uint64_t*>(&v.handler), reinterpret_cast<uint64_t>(handler));
    return vector;
  }
  return 0;
}

void FreeHere(IrqSpace& sp, uint32_t vector) {
  if (vector < kIrqFirstDeviceVector || vector > kIrqLastDeviceVector) PANIC("IrqFree: not a device vector");
  const uint32_t i = vector - kIrqFirstDeviceVector;
  if ((sp.taken[i / 64] >> (i % 64) & 1) == 0) PANIC("IrqFree: the vector is not taken");
  OrdStore64(reinterpret_cast<uint64_t*>(&sp.table[vector].handler), 0);  // cleared first
  sp.table[vector].name = nullptr;
  sp.taken[i / 64] &= ~(uint64_t{1} << (i % 64));
  --sp.used;
}

// A CpuCall's in: {cpu, &AllocIn or vector, 0}; out[0]: the vector.
struct AllocIn {
  IrqHandler handler;
  uint64_t env;
  const char* name;
};
void AllocateFn(const uint64_t in[3], uint64_t out[3]) {
  const AllocIn& a = *reinterpret_cast<const AllocIn*>(in[1]);
  out[0] = AllocateHere(SpaceOf(static_cast<uint32_t>(in[0])), a.handler, a.env, a.name);
}
void FreeFn(const uint64_t in[3], uint64_t[3]) {
  FreeHere(SpaceOf(static_cast<uint32_t>(in[0])), static_cast<uint32_t>(in[1]));
}

// Whether this CPU may write cpu's space now (else a CpuCall on its writer):
// its writer, or the BSP while no AP is awake.
bool WritesHere(uint32_t cpu) { return gAwakeCpus <= 1 || SpaceOf(cpu).writer == ThisCpuIndex(); }
}  // namespace

void IrqSpacesInit() {
  for (uint32_t c = 0; c < kMaxCpus; ++c) {
    gCpus[c].irq_space = &gIrqShared;
    gCpus[c].irq_table = gIrqShared.table;
  }
#if KRAKEN_IRQ_SELFTEST
  Reserve(gIrqShared, 0x50);  // IrqSelfTest's vector (stub_x64.cc)
  Reserve(gIrqShared, 0x51);  // InterruptStub's deep-stack and fault vectors
  Reserve(gIrqShared, 0x52);
#endif
#if defined(KRAKEN_RSEQ_SELFTEST) && KRAKEN_RSEQ_SELFTEST
  Reserve(gIrqShared, 0xE0);  // kRseqTestIntVector (rseq_selftest_x64.h)
#endif
}

void IrqSpacesSplit() {
  for (uint32_t c = 1; c < gCpuCount; ++c) {
    IrqSpace& sp = gIrqSpaces[c];
    // Zeroed, identity-mapped boot-carve pages: no handler registered.
    // Only the fixed users' taken bits are copied, not their entries:
    // each fixed user registers by IrqAllocate on its own CPU after this
    // split, so no AP's vector is registered in gIrqShared before it.
    sp.table = reinterpret_cast<IrqVector*>(BootCarvePages((256 * sizeof(IrqVector) + 4095) / 4096));
    for (uint32_t w = 0; w < 3; ++w) sp.taken[w] = gIrqShared.taken[w];  // the fixed users' reservations
    sp.used = gIrqShared.used;
    sp.writer = c;
    gCpus[c].irq_space = &sp;
    gCpus[c].irq_table = sp.table;
  }
  uint32_t set = 0;
  for (uint32_t c = 0; c < gCpuCount; ++c) set += gCpus[c].irq_table != nullptr ? 1 : 0;
  DisplayString("irq: a vector space per CPU: ");
  DisplayUint64(gCpuCount);
  DisplayString(" spaces, registries set ");
  DisplayUint64(set);
  DisplayString("\n");
}

uint32_t IrqAllocate(uint32_t cpu, IrqHandler handler, uint64_t env, const char* name) {
  if (WritesHere(cpu)) return AllocateHere(SpaceOf(cpu), handler, env, name);
  const AllocIn a{handler, env, name};
  uint64_t out[3] = {0, 0, 0};
  CpuCall(SpaceOf(cpu).writer, &AllocateFn, cpu, reinterpret_cast<uint64_t>(&a), 0, out);
  return static_cast<uint32_t>(out[0]);
}

void IrqFree(uint32_t cpu, uint32_t vector) {
  if (WritesHere(cpu)) {
    FreeHere(SpaceOf(cpu), vector);
    return;
  }
  uint64_t out[3];
  CpuCall(SpaceOf(cpu).writer, &FreeFn, cpu, vector, 0, out);
}

const IrqVector& IrqEntry(uint32_t cpu, uint32_t vector) { return SpaceOf(cpu).table[vector & 0xFF]; }

void IrqAddCount(uint32_t cpu, uint32_t vector, uint64_t n) {
  uint64_t* c = &SpaceOf(cpu).table[vector & 0xFF].count;
  OrdStore64(c, OrdLoad64(c) + n);
}

uint32_t IrqUsed(uint32_t cpu) { return OrdLoad32(&SpaceOf(cpu).used); }

// IrqDispatch is NASM (entry.asm), which reads these offsets.
static_assert(sizeof(IrqVector) == 32 && offsetof(IrqVector, handler) == 0 &&
                  offsetof(IrqVector, env) == 8 && offsetof(IrqVector, count) == 16,
              "entry.asm IrqDispatch: the registry entry's layout");
static_assert(offsetof(Cpu, irq_table) == 792, "entry.asm IRQ_TABLE: the CPU's registry, in idle's line");

void IrqPrintCounts() {
  auto lapic = reinterpret_cast<volatile uint32_t*>(readgsqword(offsetof(Cpu, lapic)));
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    const IrqSpace* sp = gCpus[c].irq_space;
    bool seen = false;  // a space shared by several CPUs is printed once
    for (uint32_t d = 0; d < c && !seen; ++d) seen = gCpus[d].irq_space == sp;
    if (seen) continue;
    for (uint32_t vector = kIrqFirstDeviceVector; vector <= kIrqLastDeviceVector; ++vector) {
      const IrqVector& v = sp->table[vector];
      if (OrdLoad64(reinterpret_cast<const uint64_t*>(&v.handler)) == 0 || v.name == nullptr) continue;
      DisplayString("irq: ");
      DisplayString(v.name);
      DisplayString(", vector ");
      DisplayUint64(vector);
      DisplayString(": interrupts taken ");
      DisplayUint64(OrdLoad64(&v.count));
      // The vector's bit in this CPU's IRR: accepted by the local APIC and not
      // yet dispatched (SDM Vol. 3A 13.8.4, p. 13-31). With IF clear at the
      // unit's end such an interrupt is held, not lost (7.8.1, p. 7-7), and
      // never counted. Only read.
      DisplayString(", pending at exit ");
      DisplayUint64((ApicRead(lapic, kLapicIrr0 + 4 * (vector / 32)) >> (vector % 32)) & 1);
      DisplayString("\n");
    }
  }
  for (uint32_t c = 0; c < gCpuCount; ++c) {
    const uint64_t full = OrdLoad64(&gCpus[c].line_moves_full);
    if (full == 0) continue;
    DisplayString("irq: CPU ");
    DisplayUint64(c);
    DisplayString(": device vectors used ");
    DisplayUint64(IrqUsed(c));
    DisplayString(" of ");
    DisplayUint64(kIrqDeviceVectors);
    DisplayString(", moves kept on the owner (target full) ");
    DisplayUint64(full);
    DisplayString("\n");
  }
}

void IrqPrintCpuFeatures() {
  uint32_t a, b, c, d;
  __cpuid(1, a, b, c, d);
  DisplayString((c >> 28) & 1 ? "cpu: AVX yes: aligned 16-byte loads and stores are atomic\n"
                              : "cpu: AVX no: W16 violated (CheckW16 should have refused the boot)\n");
  DisplayString(gHaveNx ? "cpu: NX yes: execute-disable used\n"
                        : "cpu: NX no: execute-disable not used (data pages are executable)\n");
}
