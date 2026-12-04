/*
 * Bare-metal kit: MTRRs (read only), the kit's page tables and IA32_PAT.
 *
 * The test window is 2 MiB of RAM the kit allocates. In the kit's tables (a
 * copy of the firmware's, made from the BSP's CR3) the window's identity
 * mapping is removed, and the same physical pages are mapped once more at a
 * free PML4 slot, 4 KiB pages, 128 pages per memory type:
 *   WB = PAT entry 0 (PAT=0 PCD=0 PWT=0), WT = entry 1 (PWT), UC = entry 3
 *   (PCD PWT), WC = entry 5 (PAT PWT), under IA32_PAT = kKrakenPat
 *   (runtime/efi/stub/x64.h: PA0..PA7 = WB WT UC- UC WB WC UC- UC).
 * No physical page is mapped with two types at once (Intel SDM Vol. 3A
 * 14.12.4, p. 14-36). Every CPU switches to these tables and PAT, with
 * WBINVD before and after, and switches back the same way.
 */
#include "bm.h"

struct bm_window WIN;
static u64 *dev_pt;
static int dev_n;
volatile u64 win_saved_cr3[BM_MAXCPU], win_saved_pat[BM_MAXCPU];
static volatile u64 win_saved_if[BM_MAXCPU];
const char *mt_name[MT_N] = {"wb", "wt", "uc", "wc"};

#define PTE_ADDR 0x000FFFFFFFFFF000ULL
#define PTE_P 0x1ULL
#define PTE_PS 0x80ULL
#define PTE_PAT4K 0x80ULL
#define PTE_PATL 0x1000ULL
#define PTE_PWT 0x8ULL
#define PTE_PCD 0x10ULL
#define CR4_PGE 0x80ULL
#define CR4_LA57 0x1000ULL
#define CR4_PCIDE 0x20000ULL

static const u64 mt_bits[MT_N] = {0, PTE_PWT, PTE_PCD | PTE_PWT, PTE_PAT4K | PTE_PWT};

/* ---- MTRRs (SDM Vol. 3A 14.11) ---- */
void mtrr_read(struct mtrr_state *m)
{
    static const u32 fixed_msr[11] = {0x250, 0x258, 0x259, 0x268, 0x269, 0x26A, 0x26B, 0x26C, 0x26D, 0x26E, 0x26F};
    u32 r[4];
    memset(m, 0, sizeof *m);
    bm_cpuid(1, 0, r);
    if (!(r[3] >> 12 & 1)) return;
    m->present = 1;
    m->cap = rdmsr(0xFE);
    m->def_type = rdmsr(0x2FF);
    m->enabled = (int)(m->def_type >> 11 & 1);
    m->fixed_enabled = (int)(m->def_type >> 10 & 1) && (m->cap >> 8 & 1);
    if (m->cap >> 8 & 1)
        for (int i = 0; i < 11; i++) m->fixed[i] = rdmsr(fixed_msr[i]);
    m->nvar = (u32)(m->cap & 0xFF);
    if (m->nvar > 32) m->nvar = 32;
    for (u32 n = 0; n < m->nvar; n++) {
        m->var_base[n] = rdmsr(0x200 + 2 * n);
        m->var_mask[n] = rdmsr(0x201 + 2 * n);
    }
}

const char *mtrr_type_name(int t)
{
    switch (t) {
    case 0: return "UC";
    case 1: return "WC";
    case 4: return "WT";
    case 5: return "WP";
    case 6: return "WB";
    case -1: return "conflict";
    default: return "reserved";
    }
}

static u64 phys_mask(void)
{
    u32 r[4];
    u64 bits = 36;
    bm_cpuid(0x80000000, 0, r);
    if (r[0] >= 0x80000008) { bm_cpuid(0x80000008, 0, r); bits = r[0] & 0xFF; }
    return ((1ULL << bits) - 1) & ~0xFFFULL;
}

int mtrr_type_of(const struct mtrr_state *m, u64 pa)
{
    if (!m->present) return 6;      /* no MTRRs: the PAT alone decides */
    if (!m->enabled) return 0;      /* MTRRs disabled: UC */
    if (m->fixed_enabled && pa < 0x100000) {
        u64 idx, sub;
        if (pa < 0x80000) { idx = 0; sub = pa >> 16; }
        else if (pa < 0xC0000) { idx = 1 + ((pa - 0x80000) >> 17); sub = ((pa - 0x80000) >> 14) & 7; }
        else { idx = 3 + ((pa - 0xC0000) >> 15); sub = ((pa - 0xC0000) >> 12) & 7; }
        return (int)(m->fixed[idx] >> (8 * sub) & 0xFF);
    }
    u64 pm = phys_mask();
    int found = 0, any_uc = 0, any_wt = 0, any_wb = 0, other = -2;
    for (u32 n = 0; n < m->nvar; n++) {
        if (!(m->var_mask[n] >> 11 & 1)) continue;
        u64 mask = m->var_mask[n] & pm, base = m->var_base[n] & pm;
        if ((pa & mask) != (base & mask)) continue;
        int t = (int)(m->var_base[n] & 0xFF);
        found = 1;
        if (t == 0) any_uc = 1;
        else if (t == 4) any_wt = 1;
        else if (t == 6) any_wb = 1;
        else if (other == -2 || other == t) other = t;
        else other = -1;
    }
    if (!found) return (int)(m->def_type & 0xFF);
    if (any_uc) return 0;                                   /* UC wins (14.11.4.1) */
    if (other == -2) return any_wt ? 4 : 6;                 /* WT and WB give WT */
    if (!any_wt && !any_wb && other >= 0) return other;     /* one type */
    return -1;                                              /* undefined overlap */
}

/* ---- the firmware's tables: which PAT entries do present leaves select? ---- */
static unsigned pat_index(u64 e, int large)
{
    unsigned pat = (unsigned)((e & (large ? PTE_PATL : PTE_PAT4K)) != 0);
    return pat << 2 | (unsigned)((e >> 4) & 1) << 1 | (unsigned)((e >> 3) & 1);
}
static u32 pat_users(u64 cr3)
{
    u32 used = 0;
    u64 *l4 = (u64 *)(cr3 & PTE_ADDR);
    for (int a = 0; a < 512; a++) {
        if (!(l4[a] & PTE_P)) continue;
        u64 *l3 = (u64 *)(l4[a] & PTE_ADDR);
        for (int b = 0; b < 512; b++) {
            u64 e3 = l3[b];
            if (!(e3 & PTE_P)) continue;
            if (e3 & PTE_PS) { used |= 1u << pat_index(e3, 1); continue; }
            u64 *l2 = (u64 *)(e3 & PTE_ADDR);
            for (int c = 0; c < 512; c++) {
                u64 e2 = l2[c];
                if (!(e2 & PTE_P)) continue;
                if (e2 & PTE_PS) { used |= 1u << pat_index(e2, 1); continue; }
                u64 *l1 = (u64 *)(e2 & PTE_ADDR);
                for (int d = 0; d < 512; d++)
                    if (l1[d] & PTE_P) used |= 1u << pat_index(l1[d], 0);
            }
        }
    }
    return used;
}

int win_build(const struct mtrr_state *m)
{
    u32 r[4];
    memset(&WIN, 0, sizeof WIN);
    WIN.refusal = "not tried";
    bm_cpuid(1, 0, r);
    if (!(r[3] >> 16 & 1)) { WIN.refusal = "no PAT (CPUID.01H:EDX[16] clear)"; return 0; }
    u64 cr4 = rdcr4();
    if (cr4 & CR4_LA57) { WIN.refusal = "5-level paging (CR4.LA57) is on"; return 0; }
    if (cr4 & CR4_PCIDE) { WIN.refusal = "PCIDs (CR4.PCIDE) are on"; return 0; }
    WIN.pat_fw = rdmsr(0x277);
    u32 changed = 0;
    for (int i = 0; i < 8; i++)
        if (((WIN.pat_fw ^ BM_PAT_KRAKEN) >> (8 * i)) & 0xFF) changed |= 1u << i;
    u64 cr3 = rdcr3();
    u32 used = pat_users(cr3);
    if (used & changed) {
        WIN.refusal = "a firmware mapping selects a PAT entry whose type would change";
        return 0;
    }
    u64 raw = bm_alloc_pages(1024);
    if (!raw) { WIN.refusal = "no 4 MiB of memory"; return 0; }
    u64 w = (raw + 0x1FFFFF) & ~0x1FFFFFULL;
    for (u64 pa = w; pa < w + 0x200000; pa += 4096)
        if (mtrr_type_of(m, pa) != 6) { WIN.refusal = "the window's MTRR type is not WB"; return 0; }
    u64 *pml4 = (u64 *)bm_alloc_pages(1);
    u64 *pdpt = (u64 *)bm_alloc_pages(1);
    u64 *pd = (u64 *)bm_alloc_pages(1);
    u64 *apdpt = (u64 *)bm_alloc_pages(1), *apd = (u64 *)bm_alloc_pages(1), *apt = (u64 *)bm_alloc_pages(1);
    dev_pt = (u64 *)bm_alloc_pages(1);
    dev_n = 0;
    if (!pml4 || !pdpt || !pd || !apdpt || !apd || !apt || !dev_pt) { WIN.refusal = "no memory for page tables"; return 0; }
    memcpy(pml4, (void *)(cr3 & PTE_ADDR), 4096);
    int i4 = (int)(w >> 39 & 511), i3 = (int)(w >> 30 & 511), i2 = (int)(w >> 21 & 511);
    if (!(pml4[i4] & PTE_P)) { WIN.refusal = "the window is not mapped by the firmware"; return 0; }
    memcpy(pdpt, (void *)(pml4[i4] & PTE_ADDR), 4096);
    pml4[i4] = (u64)pdpt | (pml4[i4] & ~PTE_ADDR);
    u64 e3 = pdpt[i3];
    if (!(e3 & PTE_P)) { WIN.refusal = "the window is not mapped by the firmware"; return 0; }
    if (e3 & PTE_PS) {
        /* A 1 GiB page: the same translations as 2 MiB pages (PAT bit 12 in both). */
        u64 base = e3 & 0x000FFFFFC0000000ULL, flags = e3 & ~0x000FFFFFC0000000ULL;
        for (int j = 0; j < 512; j++) pd[j] = flags | (base + ((u64)j << 21));
        pdpt[i3] = (u64)pd | PTE_P | 0x2 | (e3 & 0x8000000000000004ULL);
    } else {
        memcpy(pd, (void *)(e3 & PTE_ADDR), 4096);
        pdpt[i3] = (u64)pd | (e3 & ~PTE_ADDR);
    }
    pd[i2] = 0; /* no identity mapping of the window in the kit's tables */
    int ia = -1;
    for (int k = 255; k > 0; k--)
        if (!(pml4[k] & PTE_P)) { ia = k; break; }
    if (ia < 0) { WIN.refusal = "no free PML4 slot in the lower half"; return 0; }
    pml4[ia] = (u64)apdpt | 3;
    apdpt[0] = (u64)apd | 3;
    apd[0] = (u64)apt | 3;
    apd[1] = (u64)dev_pt | 3; /* device pages, mapped later by win_map_device */
    for (int k = 0; k < 512; k++) apt[k] = (w + (u64)k * 4096) | 3 | mt_bits[k / 128];
    WIN.phys = w;
    WIN.alias = (u64)ia << 39;
    WIN.cr3_kit = (u64)pml4 | (cr3 & 0x18); /* keep CR3.PWT and CR3.PCD */
    WIN.ok = 1;
    WIN.refusal = "";
    return 1;
}

/* Maps one 4 KiB page of device registers at the next free page after the
   window's alias, strong UC (PCD and PWT: PAT entry 3, UC under every MTRR
   type, Intel SDM Table 14-7). Before any CPU enters the kit's tables. */
u64 win_map_device(u64 phys_page)
{
    if (!WIN.ok || dev_n >= 512) return 0;
    dev_pt[dev_n] = (phys_page & PTE_ADDR) | 3 | PTE_PCD | PTE_PWT;
    return WIN.alias + 0x200000 + 4096 * (u64)dev_n++;
}

u64 win_type_base(int mt) { return WIN.alias + (u64)mt * 128 * 4096; }

static void flush_tlb_all(void)
{
    u64 c4 = rdcr4();
    if (c4 & CR4_PGE) { wrcr4(c4 & ~CR4_PGE); wrcr4(c4); }
    else wrcr3(rdcr3());
}

void win_enter_this_cpu(int slot)
{
    win_saved_if[slot] = rflags() & 0x200;
    cli();
    win_saved_cr3[slot] = rdcr3();
    win_saved_pat[slot] = rdmsr(0x277);
    wbinvd();
    wrmsr(0x277, BM_PAT_KRAKEN);
    wrcr3(WIN.cr3_kit);
    flush_tlb_all();
    wbinvd();
}

void win_leave_this_cpu(int slot)
{
    wbinvd();
    wrcr3(win_saved_cr3[slot]);
    wrmsr(0x277, win_saved_pat[slot]);
    flush_tlb_all();
    wbinvd();
    if (win_saved_if[slot]) sti();
}
