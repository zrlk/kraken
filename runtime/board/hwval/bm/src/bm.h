/*
 * Bare-metal memory-model kit: shared declarations.
 *
 * Freestanding C for a UEFI application (clang --target=x86_64-w64-windows-gnu,
 * gnu-efi headers only, no gnu-efi library). Everything runs before
 * ExitBootServices: the firmware's file protocol writes the results to the
 * stick the image was booted from, and EFI_MP_SERVICES_PROTOCOL starts the
 * other CPUs.
 */
#ifndef BM_H
#define BM_H

#include <efi.h>
#include <efimp.h>

typedef unsigned char u8;
typedef unsigned short u16;
typedef unsigned int u32;
typedef unsigned long long u64;
typedef long long i64;

#define BM_MAXCPU 64

extern EFI_SYSTEM_TABLE *ST;
extern EFI_BOOT_SERVICES *BS;
extern EFI_HANDLE IMG;

void *memset(void *d, int c, unsigned long long n);
void *memcpy(void *d, const void *s, unsigned long long n);
int memcmp(const void *a, const void *b, unsigned long long n);
u64 bm_strlen(const char *s);

/* ---- CPU helpers ---- */
static inline void bm_cpuid(u32 leaf, u32 sub, u32 r[4])
{
    __asm__ volatile("cpuid" : "=a"(r[0]), "=b"(r[1]), "=c"(r[2]), "=d"(r[3]) : "a"(leaf), "c"(sub));
}
static inline u64 rdmsr(u32 m)
{
    u32 a, d;
    __asm__ volatile("rdmsr" : "=a"(a), "=d"(d) : "c"(m));
    return ((u64)d << 32) | a;
}
static inline void wrmsr(u32 m, u64 v)
{
    __asm__ volatile("wrmsr" ::"c"(m), "a"((u32)v), "d"((u32)(v >> 32)) : "memory");
}
static inline u64 rdtsc(void)
{
    u32 a, d;
    __asm__ volatile("rdtsc" : "=a"(a), "=d"(d));
    return ((u64)d << 32) | a;
}
/* RDTSC after all earlier loads and stores (MFENCE; LFENCE), before later ones. */
static inline u64 rdtsc_ordered(void)
{
    u32 a, d;
    __asm__ volatile("mfence; lfence; rdtsc; lfence" : "=a"(a), "=d"(d)::"memory");
    return ((u64)d << 32) | a;
}
static inline u64 rdcr0(void) { u64 v; __asm__ volatile("mov %%cr0,%0" : "=r"(v)); return v; }
static inline u64 rdcr3(void) { u64 v; __asm__ volatile("mov %%cr3,%0" : "=r"(v)); return v; }
static inline u64 rdcr4(void) { u64 v; __asm__ volatile("mov %%cr4,%0" : "=r"(v)); return v; }
static inline void wrcr3(u64 v) { __asm__ volatile("mov %0,%%cr3" ::"r"(v) : "memory"); }
static inline void wrcr4(u64 v) { __asm__ volatile("mov %0,%%cr4" ::"r"(v) : "memory"); }
static inline void wbinvd(void) { __asm__ volatile("wbinvd" ::: "memory"); }
static inline void cpu_relax(void) { __asm__ volatile("pause" ::: "memory"); }
static inline u64 rflags(void) { u64 f; __asm__ volatile("pushfq; pop %0" : "=r"(f)); return f; }
static inline void cli(void) { __asm__ volatile("cli" ::: "memory"); }
static inline void sti(void) { __asm__ volatile("sti" ::: "memory"); }
static inline u32 mmio_r32(u64 a) { return *(volatile u32 *)a; }
static inline u64 mmio_r64(u64 a) { return *(volatile u64 *)a; }
static inline u8 mmio_r8(u64 a) { return *(volatile u8 *)a; }
static inline void mmio_w8(u64 a, u8 v) { *(volatile u8 *)a = v; }
static inline void mmio_w32(u64 a, u32 v) { *(volatile u32 *)a = v; }

/* CPUID facts the kit needs on every CPU (cpu.c). */
struct cpu_feat {
    u32 max_leaf, max_ext, family, model, stepping;
    char vendor[13], brand[49];
    int pat, mtrr, invariant_tsc, tsc_adjust, hybrid, core_caps, la57_cpu, x2apic;
    int sse2, avx, cx16, clflushopt, rdtscp, self_snoop, uc_lock_cpuid;
    u64 tsc_hz;              /* from CPUID 15H/16H, 0 if not given */
};
void cpu_features(struct cpu_feat *f);
u32 cpu_apic_id(void);          /* x2APIC ID from leaf 0BH if present, else CPUID.01H:EBX[31:24] */
u32 cpu_core_type(void);
void msr_guard_on(int slot);       /* IDT copy whose #GP skips a faulting RDMSR */
void msr_guard_off(int slot);
int rdmsr_safe(u32 m, u64 *v);     /* 1 if read, 0 if it faulted (needs msr_guard_on) */        /* CPUID.1AH:EAX[31:24], 0 if not a hybrid part */

/* ---- text ---- */
struct tbuf {
    char *p;
    u64 n, cap;
};
void tb_init(struct tbuf *t, char *mem, u64 cap);
void tb_c(struct tbuf *t, char c);
void tb_s(struct tbuf *t, const char *s);
void tb_u(struct tbuf *t, u64 v);
void tb_i(struct tbuf *t, i64 v);
void tb_x(struct tbuf *t, u64 v, int digits); /* "0x" and exactly `digits` hex digits */
void tb_h(struct tbuf *t, u64 v, int digits); /* hex digits only */
void tb_kv(struct tbuf *t, const char *k, u64 v);   /* "k: v\n" decimal */
void tb_kx(struct tbuf *t, const char *k, u64 v);   /* "k: 0x...\n" 16 digits */
void tb_ks(struct tbuf *t, const char *k, const char *v);

/* ---- console (ConOut) and keys ---- */
void con_s(const char *s);
void con_flush_tb(const struct tbuf *t, u64 from);
/* Waits for a key; timeout_s 0 = forever. Returns the unicode char, 0x1b for Esc,
   0 for another non-character key, -1 on timeout. */
int wait_key(u64 timeout_s);
void drain_keys(void);

/* ---- files on the boot stick ---- */
EFI_STATUS bm_open_root(EFI_FILE_HANDLE *root);
EFI_STATUS bm_mkdir(EFI_FILE_HANDLE parent, const CHAR16 *name, EFI_FILE_HANDLE *dir);
EFI_STATUS bm_write_file(EFI_FILE_HANDLE dir, const CHAR16 *name, const void *buf, u64 n);
EFI_STATUS bm_read_file(EFI_FILE_HANDLE dir, const CHAR16 *name, void *buf, u64 cap, u64 *n);
void ascii_to_c16(CHAR16 *dst, const char *src, u64 cap);
/* `\kraken\bm-<stamp>` (made if missing); `stamp` gets the name. */
EFI_STATUS bm_results_dir(EFI_FILE_HANDLE *dir, char *stamp, u64 cap);
u32 crc32(const void *buf, u64 n);

/* ---- large-font screen digest (GOP) ---- */
void dg_reset(void);
void dg_line(const char *s);    /* up to 40 characters; lower case is shown as upper case */
int dg_show(void);              /* 1 if drawn, 0 without GOP */
u64 dg_text(char *out, u64 cap);/* the digest as text, one line per row */

/* ---- memory ---- */
u64 bm_alloc_pages(u64 n);      /* zeroed, EfiLoaderData, below nothing in particular; 0 on failure */

/* ---- MP services (mp.c) ---- */
typedef void (*bm_job)(int slot, void *arg);
struct mp_info {
    int present, nonblocking, stuck;
    u64 total, enabled;
    u64 status_get, status_start;
    struct {
        u64 proc_id;
        u32 flags, pkg, core, thread;
    } proc[BM_MAXCPU];
};
extern struct mp_info MP;
extern volatile u32 mp_nslots;      /* CPUs in the kit's loop, the BSP included (slot 0) */
int mp_init(void);                  /* locate the protocol and read the processor list */
int mp_launch(void);                /* StartupAllAPs, non-blocking: APs enter the job loop */
void mp_run(bm_job f, void *arg, u64 slot_mask); /* run f on the slots in the mask (bit 0 = BSP), wait */
int mp_run_until(bm_job f, void *arg, u64 slot_mask, u64 tsc_deadline); /* 0 if the APs did not finish */
void mp_stop(void);                 /* APs return to the firmware; waits for them */
extern volatile u32 mp_slot_apic[BM_MAXCPU];

/* ---- ACPI (acpi.c) ---- */
struct acpi_info {
    int have_xsdt;
    u64 madt, hpet_tbl, mcfg;
    u32 lapic_enabled, lapic_total, x2apic_entries;
    u32 n_ioapic;
    struct { u32 id, gsi; u64 addr; } ioapic[8];
    u64 hpet_base;
    u32 n_mcfg;
    struct { u64 base; u16 seg; u8 bus0, bus1; } mcfg_ent[8];
};
extern struct acpi_info ACPI;
void acpi_scan(void);

/* ---- paging and memory types (paging.c) ---- */
#define BM_PAT_KRAKEN 0x0007010600070406ULL /* runtime/efi/stub/x64.h kKrakenPat */
enum { MT_WB = 0, MT_WT = 1, MT_UC = 2, MT_WC = 3, MT_N = 4 };
extern const char *mt_name[MT_N];
struct mtrr_state {
    int present, enabled, fixed_enabled;
    u64 cap, def_type;
    u64 fixed[11];
    u32 nvar;
    u64 var_base[32], var_mask[32];
};
void mtrr_read(struct mtrr_state *m);
int mtrr_type_of(const struct mtrr_state *m, u64 pa);   /* MTRR type byte, or -1 conflicting */
const char *mtrr_type_name(int t);
struct bm_window {
    int ok;
    const char *refusal;     /* why not, when !ok */
    u64 phys;                /* 2 MiB aligned physical window */
    u64 alias;               /* virtual base of the typed alias: 128 pages per type */
    u64 cr3_kit;
    u64 pat_fw;
};
extern struct bm_window WIN;
int win_build(const struct mtrr_state *m);   /* tables + checks; WIN.ok */
u64 win_type_base(int mt);                   /* virtual address of the 512 KiB of type mt */
u64 win_map_device(u64 phys_page);           /* strong-UC alias of a device page (before entering) */
void win_enter_this_cpu(int slot);              /* cli; caches written back; kit PAT and CR3 */
void win_leave_this_cpu(int slot);              /* the CPU's own CR3 and PAT back */
extern volatile u64 win_saved_cr3[BM_MAXCPU], win_saved_pat[BM_MAXCPU];

#endif
