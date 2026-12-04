/* Bare-metal kit: CPUID facts (Intel SDM Vol. 1 ch. 21, CPUID leaves). */
#include "bm.h"

void cpu_features(struct cpu_feat *f)
{
    u32 r[4];
    memset(f, 0, sizeof *f);
    bm_cpuid(0, 0, r);
    f->max_leaf = r[0];
    memcpy(f->vendor, &r[1], 4); memcpy(f->vendor + 4, &r[3], 4); memcpy(f->vendor + 8, &r[2], 4);
    bm_cpuid(1, 0, r);
    f->stepping = r[0] & 15;
    f->model = (r[0] >> 4 & 15) | ((r[0] >> 16 & 15) << 4);
    f->family = (r[0] >> 8 & 15) + (((r[0] >> 8 & 15) == 15) ? (r[0] >> 20 & 0xFF) : 0);
    f->sse2 = r[3] >> 26 & 1;
    f->pat = r[3] >> 16 & 1;
    f->mtrr = r[3] >> 12 & 1;
    f->self_snoop = r[3] >> 27 & 1;
    f->cx16 = r[2] >> 13 & 1;
    f->x2apic = r[2] >> 21 & 1;
    f->avx = r[2] >> 28 & 1;
    if (f->max_leaf >= 7) {
        bm_cpuid(7, 0, r);
        f->tsc_adjust = r[1] >> 1 & 1;
        f->clflushopt = r[1] >> 23 & 1;
        f->la57_cpu = r[2] >> 16 & 1;
        f->hybrid = r[3] >> 15 & 1;     /* CPUID.07H:EDX[15] HYBRID */
        f->core_caps = r[3] >> 30 & 1;  /* CPUID.07H:EDX[30] IA32_CORE_CAPABILITIES */
        u32 nsub = r[0];
        if (nsub >= 2) {
            bm_cpuid(7, 2, r);
            f->uc_lock_cpuid = r[3] >> 6 & 1; /* CPUID.07H.02H:EDX[6] (SDM 11.1.2.3) */
        }
    }
    if (f->max_leaf >= 0x15) {
        bm_cpuid(0x15, 0, r);
        if (r[0] && r[1] && r[2]) f->tsc_hz = (u64)r[2] * r[1] / r[0];
        else if (r[0] && r[1] && f->max_leaf >= 0x16) {
            u32 q[4];
            bm_cpuid(0x16, 0, q);
            f->tsc_hz = (u64)(q[0] & 0xFFFF) * 1000000ULL;
        }
    }
    bm_cpuid(0x80000000, 0, r);
    f->max_ext = r[0];
    if (f->max_ext >= 0x80000001) {
        bm_cpuid(0x80000001, 0, r);
        f->rdtscp = r[3] >> 27 & 1;
    }
    if (f->max_ext >= 0x80000004) {
        for (u32 i = 0; i < 3; i++) {
            bm_cpuid(0x80000002 + i, 0, r);
            memcpy(f->brand + 16 * i, r, 16);
        }
        f->brand[48] = 0;
    }
    if (f->max_ext >= 0x80000007) {
        bm_cpuid(0x80000007, 0, r);
        f->invariant_tsc = r[3] >> 8 & 1; /* CPUID.80000007H:EDX[8] TSC_INVARIANT */
    }
}

u32 cpu_apic_id(void)
{
    u32 r[4];
    bm_cpuid(0, 0, r);
    if (r[0] >= 0x0B) {
        bm_cpuid(0x0B, 0, r);
        if (r[1] != 0) return r[3]; /* x2APIC ID */
    }
    bm_cpuid(1, 0, r);
    return r[1] >> 24;
}

u32 cpu_core_type(void)
{
    u32 r[4];
    bm_cpuid(0, 0, r);
    if (r[0] < 0x1A) return 0;
    bm_cpuid(7, 0, r);
    if (!(r[3] >> 15 & 1)) return 0;
    bm_cpuid(0x1A, 0, r);
    return r[0] >> 24; /* 20H Atom, 40H Core (SDM Table 21-63) */
}

/*
 * Guarded RDMSR. An MSR that CPUID enumerates may still fault (an emulator, a
 * firmware that hides it); in firmware context a #GP would stop the machine.
 * msr_guard_on loads a copy of this CPU's IDT whose vector 13 skips the
 * faulting RDMSR (2 bytes) and sets R8 to 1; msr_guard_off loads the
 * original IDT again. Interrupts must be off in between.
 */
struct idtr { u16 limit; u64 base; } __attribute__((packed));
static struct idtr guard_saved[BM_MAXCPU];
static u8 guard_idt[BM_MAXCPU][4096] __attribute__((aligned(16)));
extern void bm_gp_skip_rdmsr(void);
__asm__(".text\n"
        ".globl bm_gp_skip_rdmsr\n"
        "bm_gp_skip_rdmsr:\n"
        "  addq $2, 8(%rsp)\n"
        "  movl $1, %r8d\n"
        "  addq $8, %rsp\n"
        "  iretq\n");

void msr_guard_on(int slot)
{
    struct idtr cur, mine;
    u16 cs;
    __asm__ volatile("sidt %0" : "=m"(cur));
    __asm__ volatile("mov %%cs,%0" : "=r"(cs));
    guard_saved[slot] = cur;
    u64 n = (u64)cur.limit + 1;
    if (n > 4096) n = 4096;
    memset(guard_idt[slot], 0, 4096);
    memcpy(guard_idt[slot], (void *)cur.base, n);
    u64 h = (u64)&bm_gp_skip_rdmsr;
    u8 *e = guard_idt[slot] + 13 * 16;
    e[0] = (u8)h; e[1] = (u8)(h >> 8);
    e[2] = (u8)cs; e[3] = (u8)(cs >> 8);
    e[4] = 0; e[5] = 0x8E;
    e[6] = (u8)(h >> 16); e[7] = (u8)(h >> 24);
    e[8] = (u8)(h >> 32); e[9] = (u8)(h >> 40); e[10] = (u8)(h >> 48); e[11] = (u8)(h >> 56);
    e[12] = e[13] = e[14] = e[15] = 0;
    mine.limit = 4095;
    mine.base = (u64)guard_idt[slot];
    __asm__ volatile("lidt %0" ::"m"(mine) : "memory");
}

void msr_guard_off(int slot)
{
    __asm__ volatile("lidt %0" ::"m"(guard_saved[slot]) : "memory");
}

int rdmsr_safe(u32 m, u64 *v)
{
    u32 a, d;
    u64 f;
    __asm__ volatile("xorl %%r8d, %%r8d\n\txorl %%eax, %%eax\n\txorl %%edx, %%edx\n\trdmsr\n\tmovq %%r8, %2"
                     : "=&a"(a), "=&d"(d), "=r"(f) : "c"(m) : "r8", "memory");
    *v = ((u64)d << 32) | a;
    return f == 0;
}
