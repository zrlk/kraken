/* Bare-metal kit, P0 entry point: bm_facts.efi (see facts.c). */
#include "bm.h"
#include "facts.h"

static char rb_mem[256 * 1024], dg_mem[4096];

EFI_STATUS EFIAPI efi_main(EFI_HANDLE image, EFI_SYSTEM_TABLE *systab)
{
    char line[64], stamp[40] = "";
    struct tbuf L;
    EFI_FILE_HANDLE dir = NULL;
    EFI_STATUS s_dir, s_w1 = EFI_NOT_STARTED, s_w2 = EFI_NOT_STARTED, s_r = EFI_NOT_STARTED, s_dg = EFI_NOT_STARTED;
    int rb_ok = 0;

    ST = systab; BS = systab->BootServices; IMG = image;
    BS->SetWatchdogTimer(0, 0, 0, NULL);
    ST->ConOut->ClearScreen(ST->ConOut);
    con_s("Kraken bare-metal kit: P0 board facts (bm_facts)\n\n"
          "Reads CPU, MTRR and ACPI facts on every CPU, measures TSC offsets,\n"
          "switches briefly to its own page tables and PAT to time WB/WT/UC/WC\n"
          "accesses to its own memory, and writes \\kraken\\bm-<time>\\facts.txt\n"
          "on THIS stick only. No device register, MTRR or NVRAM is written.\n\n"
          "Press any key to start (Esc: exit without doing anything).\n");
    drain_keys();
    if (wait_key(0) == 0x1b) return EFI_ABORTED;
    con_s("BMFACTS START\n");

    facts_begin();
    struct tbuf *TT = facts_tb();
    /* Write test 1, early: the facts read so far. */
    s_dir = bm_results_dir(&dir, stamp, sizeof stamp);
    tb_ks(TT, "results.dir", stamp[0] ? stamp : "(none)");
    facts_status("results.mkdir", s_dir);
    if (!EFI_ERROR(s_dir)) s_w1 = bm_write_file(dir, L"facts.txt", TT->p, TT->n);
    facts_status("results.write_early", s_w1);
    con_s("BMFACTS facts read; early write done\n");

    facts_mp();
    facts_run();
    mp_stop();

    /* Write test 2: the whole file, read back and compared. */
    if (!EFI_ERROR(s_dir)) {
        s_w2 = bm_write_file(dir, L"facts.txt", TT->p, TT->n);
        u64 n = 0;
        s_r = bm_read_file(dir, L"facts.txt", rb_mem, sizeof rb_mem, &n);
        rb_ok = !EFI_ERROR(s_w2) && !EFI_ERROR(s_r) && n == TT->n && memcmp(rb_mem, TT->p, n) == 0;
    }
    u32 crc = crc32(TT->p, TT->n);

    dg_reset();
    dg_line("KRAKEN BM P0 FACTS");
    facts_digest();
    tb_init(&L, line, sizeof line); tb_s(&L, "FILE ");
    tb_s(&L, EFI_ERROR(s_dir) ? "NO DIR" : rb_ok ? "WRITE OK READBACK OK" : EFI_ERROR(s_w2) ? "WRITE FAILED" : "READBACK FAILED"); dg_line(line);
    tb_init(&L, line, sizeof line); tb_s(&L, stamp[0] ? stamp : "NO STAMP"); dg_line(line);
    tb_init(&L, line, sizeof line); tb_s(&L, "CRC "); tb_h(&L, crc, 8); tb_s(&L, " LEN "); tb_u(&L, TT->n); dg_line(line);
    dg_line("PRESS A KEY TO POWER OFF");
    u64 dn = dg_text(dg_mem, sizeof dg_mem);
    if (!EFI_ERROR(s_dir)) { s_dg = bm_write_file(dir, L"DIGEST.TXT", dg_mem, dn); dir->Close(dir); }

    con_s("\n");
    con_s(dg_mem);
    con_s(rb_ok ? "BMFACTS FILE OK\n" : "BMFACTS FILE FAILED\n");
    con_s(EFI_ERROR(s_dg) ? "BMFACTS DIGEST FILE FAILED\n" : "BMFACTS DIGEST FILE OK\n");
    con_s("BMFACTS DONE: PRESS A KEY TO POWER OFF\n");
    ST->ConOut->ClearScreen(ST->ConOut);
    dg_show();
    drain_keys();
    wait_key(900);
    ST->RuntimeServices->ResetSystem(EfiResetShutdown, EFI_SUCCESS, 0, NULL);
    return EFI_SUCCESS;
}
