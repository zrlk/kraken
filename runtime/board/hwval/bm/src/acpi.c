/* Bare-metal kit: the ACPI tables the kit reads (MADT, HPET, MCFG), from the
   firmware's configuration table (ACPI 2.0+ RSDP -> XSDT). Read only. */
#include "bm.h"

struct acpi_info ACPI;

static int sig(u64 t, const char *s) { return memcmp((void *)t, s, 4) == 0; }
static u32 r32(u64 a) { u32 v; memcpy(&v, (void *)a, 4); return v; }
static u64 r64(u64 a) { u64 v; memcpy(&v, (void *)a, 8); return v; }

void acpi_scan(void)
{
    EFI_GUID g20 = ACPI_20_TABLE_GUID;
    u64 rsdp = 0;
    memset(&ACPI, 0, sizeof ACPI);
    for (UINTN i = 0; i < ST->NumberOfTableEntries; i++) {
        EFI_CONFIGURATION_TABLE *c = &ST->ConfigurationTable[i];
        if (memcmp(&c->VendorGuid, &g20, sizeof g20) == 0) rsdp = (u64)c->VendorTable;
    }
    if (!rsdp || memcmp((void *)rsdp, "RSD PTR ", 8) != 0 || *(u8 *)(rsdp + 15) < 2) return;
    u64 xsdt = r64(rsdp + 24);
    if (!xsdt || !sig(xsdt, "XSDT")) return;
    ACPI.have_xsdt = 1;
    u32 len = r32(xsdt + 4);
    for (u64 p = xsdt + 36; p + 8 <= xsdt + len; p += 8) {
        u64 t = r64(p);
        if (!t) continue;
        if (sig(t, "APIC")) ACPI.madt = t;
        else if (sig(t, "HPET")) ACPI.hpet_tbl = t;
        else if (sig(t, "MCFG")) ACPI.mcfg = t;
    }
    if (ACPI.madt) {
        u32 l = r32(ACPI.madt + 4);
        for (u64 p = ACPI.madt + 44; p + 2 <= ACPI.madt + l;) {
            u8 type = *(u8 *)p, rl = *(u8 *)(p + 1);
            if (rl < 2) break;
            if (type == 0) {             /* Processor Local APIC: flags at +4 */
                ACPI.lapic_total++;
                if (r32(p + 4) & 1) ACPI.lapic_enabled++;
            } else if (type == 9) {      /* Processor Local x2APIC */
                ACPI.x2apic_entries++;
            } else if (type == 1 && ACPI.n_ioapic < 8) { /* I/O APIC: id +2, address +4, GSI base +8 */
                ACPI.ioapic[ACPI.n_ioapic].id = *(u8 *)(p + 2);
                ACPI.ioapic[ACPI.n_ioapic].addr = r32(p + 4);
                ACPI.ioapic[ACPI.n_ioapic].gsi = r32(p + 8);
                ACPI.n_ioapic++;
            }
            p += rl;
        }
    }
    if (ACPI.hpet_tbl && r32(ACPI.hpet_tbl + 4) >= 56 && *(u8 *)(ACPI.hpet_tbl + 40) == 0)
        ACPI.hpet_base = r64(ACPI.hpet_tbl + 44); /* Base Address: GAS at +40, system memory, address at +44 */
    if (ACPI.mcfg) {
        u32 l = r32(ACPI.mcfg + 4);
        for (u64 p = ACPI.mcfg + 44; p + 16 <= ACPI.mcfg + l && ACPI.n_mcfg < 8; p += 16) {
            ACPI.mcfg_ent[ACPI.n_mcfg].base = r64(p);
            ACPI.mcfg_ent[ACPI.n_mcfg].seg = *(u16 *)(p + 8);
            ACPI.mcfg_ent[ACPI.n_mcfg].bus0 = *(u8 *)(p + 10);
            ACPI.mcfg_ent[ACPI.n_mcfg].bus1 = *(u8 *)(p + 11);
            ACPI.n_mcfg++;
        }
    }
}
