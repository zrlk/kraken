/*
 * Bare-metal kit: bm.efi, the litmus runs (M1 and P2).
 *
 * Menu: 1 M1 quick, 2 M1 full, 3/4/5 every test for about 15 min, 1 h or 3 h,
 * W the page-walk test (awalk.c), F facts only. Records the board facts
 * (facts.c), then runs the tests of the generated table on each memory type
 * they list, all CPUs on the kit's page tables and PAT, and writes on the boot
 * stick:
 *   \kraken\bm-<time>\facts.txt          the machine record (as bm_facts.efi)
 *   \kraken\bm-<time>\logs\bm-<type>.log litmus7-format logs, one per base type
 *   \kraken\bm-<time>\MANIFEST.json      the tests per log (compare.py reads it)
 *   \kraken\bm-<time>\run_info.txt, DIGEST.TXT
 * The logs are rewritten after each memory type and about every minute (a
 * checkpoint), so a hang loses little.
 */
#include "bm.h"
#include "facts.h"
#include "xrun.h"
#include "devices.h"
#include "gpu.h"
#include "awalk.h"

#define MAXT 512
#define LOGCAP (4u << 20)
extern const char bm_skipped[];
static char man_mem[256 * 1024], info_mem[16384], dg_mem[4096];
static struct tbuf LOG[MT_N];
static struct bm_result R;
static struct { u8 ran, hung; u64 pos, iters, outside; } sum[MAXT][MT_N];
static const CHAR16 *log_name[MT_N] = {L"bm-wb.log", L"bm-wt.log", L"bm-uc.log", L"bm-wc.log"};
static int sel_m1;

static int selected(const struct bm_xtest *t) { return !sel_m1 || (t->flags & XF_M1); }

static void count6(struct tbuf *o, u64 v, int mark)
{
    char b[16];
    struct tbuf t;
    tb_init(&t, b, sizeof b);
    if (v < 10000) tb_u(&t, v);
    else if (v < 10000000) { tb_u(&t, v / 1000); tb_c(&t, 'K'); }
    else { tb_u(&t, v / 1000000); tb_c(&t, 'M'); }
    if (mark) tb_c(&t, '!');
    for (u64 k = t.n; k < 6; k++) tb_c(o, ' ');
    tb_s(o, b);
}

static void manifest(struct tbuf *m, const char *mode, const char *stamp)
{
    tb_init(m, man_mem, sizeof man_mem);
    tb_s(m, "{\n \"kit\": \"x86_64-bm\",\n \"mode\": \""); tb_s(m, mode);
    tb_s(m, "\",\n \"stamp\": \""); tb_s(m, stamp); tb_s(m, "\",\n \"corpora\": {\n");
    for (int mt = 0; mt < MT_N; mt++) {
        tb_s(m, "  \"bm-"); tb_s(m, mt_name[mt]); tb_s(m, "\": {\"tests\": [");
        int first = 1;
        for (int i = 0; i < bm_nxtests; i++) {
            const struct bm_xtest *t = bm_xtests[i];
            if (!(t->types >> mt & 1) || !selected(t)) continue;
            if (!first) tb_s(m, ", ");
            first = 0;
            tb_c(m, '"'); bm_log_prefix(m, t, mt); tb_s(m, t->path); tb_c(m, '"');
        }
        tb_s(m, "], \"refused\": {}}");
        tb_s(m, mt + 1 < MT_N ? ",\n" : "\n");
    }
    tb_s(m, " }\n}\n");
}

static EFI_STATUS write_logs(EFI_FILE_HANDLE dir, EFI_FILE_HANDLE logs, const char *mode, const char *stamp)
{
    struct tbuf m;
    EFI_STATUS s = EFI_SUCCESS, s2;
    for (int mt = 0; mt < MT_N; mt++) {
        s2 = bm_write_file(logs, log_name[mt], LOG[mt].p, LOG[mt].n);
        if (EFI_ERROR(s2)) s = s2;
    }
    manifest(&m, mode, stamp);
    s2 = bm_write_file(dir, L"MANIFEST.json", m.p, m.n);
    if (!EFI_ERROR(s2) && bm_skipped[0]) s2 = bm_write_file(dir, L"skipped.txt", bm_skipped, bm_strlen(bm_skipped));
    return EFI_ERROR(s2) ? s2 : s;
}

static int is_m1_row(const struct bm_xtest *t) { return (t->flags & XF_M1) && !t->label[0]; }

EFI_STATUS EFIAPI efi_main(EFI_HANDLE image, EFI_SYSTEM_TABLE *systab)
{
    char stamp[40] = "", line[64];
    struct tbuf L, I;
    EFI_FILE_HANDLE dir = NULL, logs = NULL;
    EFI_STATUS s_dir, s_logs = EFI_NOT_STARTED, s_w = EFI_NOT_STARTED;

    ST = systab; BS = systab->BootServices; IMG = image;
    BS->SetWatchdogTimer(0, 0, 0, NULL);
    ST->ConOut->ClearScreen(ST->ConOut);
    con_s("Kraken states embedded: "); con_s(bm_states_source); con_s("\n\n");
    con_s("Kraken bare-metal kit: litmus tests on WB, WT, UC and WC memory (bm.efi)\n\n"
          "Starts every CPU through the firmware's MP services, maps the kit's own\n"
          "RAM with each memory type in its own page tables (PAT), runs the litmus\n"
          "tests, and writes \\kraken\\bm-<time>\\ on THIS stick only.\n"
          "No MTRR or NVRAM is written; device registers only by D and G, listed first.\n\n"
          "  1  M1 tests, quick (about 1 minute)\n"
          "  2  M1 tests, full (about 15 minutes)\n"
          "  3  all tests, about 15 minutes\n"
          "  4  all tests, about 1 hour\n"
          "  5  all tests, about 3 hours\n"
          "  S  all tests, 50 ms each (about 1 minute: checks that everything runs)\n"
          "  D  device tests (I/O APIC, HPET, a PCI function's Interrupt Line; about 1 minute)\n"
          "  G  GPU register tests (GuC scratch registers; opt-in, read the warning)\n"
          "  W  page-walk test (A-WALK: page walks against a page-table writer; about 16 min)\n"
          "  F  board facts only\n"
          "  Esc  exit without doing anything\n\n"
          "Press 1, 2, 3, 4, 5, S, D, G, W or F.\n");
    drain_keys();
    int key;
    for (;;) {
        key = wait_key(0);
        if (key == 0x1b) return EFI_ABORTED;
        if ((key >= '1' && key <= '5') || key == 's' || key == 'S' || key == 'd' || key == 'D' || key == 'g' || key == 'G' || key == 'w' || key == 'W' || key == 'f' || key == 'F') break;
    }
    static const char *const modes[] = {"m1-quick", "m1-full", "all-15min", "all-1h", "all-3h"};
    const char *mode = (key >= '1' && key <= '5') ? modes[key - '1'] : (key == 's' || key == 'S') ? "all-smoke" : (key == 'd' || key == 'D') ? "devices" : (key == 'g' || key == 'G') ? "gpu" : (key == 'w' || key == 'W') ? "awalk" : "facts";
    sel_m1 = key == '1' || key == '2';
    u64 total_ms = key == '3' ? 15 * 60000ULL : key == '4' ? 60 * 60000ULL : key == '5' ? 180 * 60000ULL : 0;
    u64 per_ms = key == '1' ? 400 : key == '2' ? 20000 : (key == 's' || key == 'S') ? 50 : 0;
    con_s("BM START "); con_s(mode); con_s("\n");

    facts_begin();
    struct tbuf *FT = facts_tb();
    s_dir = bm_results_dir(&dir, stamp, sizeof stamp);
    tb_ks(FT, "results.dir", stamp[0] ? stamp : "(none)");
    tb_ks(FT, "run.mode", mode);
    tb_ks(FT, "run.states_source", bm_states_source);
    facts_status("results.mkdir", s_dir);
    if (!EFI_ERROR(s_dir)) {
        bm_write_file(dir, L"facts.txt", FT->p, FT->n);
        s_logs = bm_mkdir(dir, L"logs", &logs);
    }
    facts_status("results.logs_dir", s_logs);
    facts_mp();
    facts_run();
    u64 hz = F.tsc_hz;
    if (hz < 100000000ULL) { u64 t = rdtsc(); BS->Stall(50000); hz = (rdtsc() - t) * 20; }
    tb_kv(FT, "run.tsc_hz", hz);
    int hyp = bm_under_hypervisor();
    int types_ok = win && (win_all_wb || hyp);
    int split_on = facts_split_lock_on(), uclock_on = facts_uc_lock_on();
    tb_kv(FT, "run.hypervisor", (u64)hyp);
    tb_kv(FT, "run.types_ok", (u64)types_ok);
    if (win && !win_all_wb && hyp) tb_s(FT, "run.warning: the window is not WB by every CPU's MTRRs (accepted under a hypervisor)\n");

    /* The (test, type) pairs to run, and the time for each. */
    u64 npairs = 0;
    for (int i = 0; i < bm_nxtests && i < MAXT; i++)
        for (int mt = 0; mt < MT_N; mt++)
            if ((bm_xtests[i]->types >> mt & 1) && selected(bm_xtests[i])) npairs++;
    if (total_ms && npairs) per_ms = total_ms / npairs;
    if (per_ms && per_ms < 50) per_ms = 50;
    tb_kv(FT, "run.pairs", npairs);
    tb_kv(FT, "run.ms_per_pair", per_ms);
    tb_kv(FT, "run.tests_generated", (u64)bm_nxtests);

    int bufs = 1;
    for (int mt = 0; mt < MT_N; mt++) {
        char *p = (char *)bm_alloc_pages(LOGCAP / 4096);
        if (!p) bufs = 0;
        tb_init(&LOG[mt], p ? p : info_mem, p ? LOGCAP : 1);
    }
    u64 forbidden_wb = 0, outside_other = 0, ran = 0, skipped_lock = 0;
    int findings_listed = 0;
    char findings[4][41];
    if (per_ms && types_ok && bufs && bm_harness_init()) {
        u64 budget = hz / 1000 * per_ms, hang = hz * 10, last_cp = rdtsc();
        if (!EFI_ERROR(s_dir)) bm_write_file(dir, L"facts.txt", FT->p, FT->n);
        EFI_TPL old = BS->RaiseTPL(TPL_HIGH_LEVEL);
        mp_run(job_enter, NULL, all);
        for (int mt = 0; mt < MT_N && !bm_hung; mt++) {
            for (int i = 0; i < bm_nxtests && i < MAXT; i++) {
                const struct bm_xtest *t = bm_xtests[i];
                if (!(t->types >> mt & 1) || !selected(t)) continue;
                if ((t->flags & XF_SPLITLOCK) && split_on) {
                    memset(&R, 0, sizeof R); R.why_not = "split-lock disable is on (MSR_MEMORY_CTRL[29])"; skipped_lock++;
                } else if ((t->flags & XF_LOCKED) && (mt != MT_WB || (t->flags & XF_MIXED)) && uclock_on) {
                    memset(&R, 0, sizeof R); R.why_not = "UC-lock disable is on (MSR_MEMORY_CTRL[28])"; skipped_lock++;
                } else {
                    bm_run_test(t, mt, budget, hang, &R);
                }
                bm_log_result(&LOG[mt], t, mt, &R);
                sum[i][mt].ran = (u8)(R.ran && !R.hung);
                sum[i][mt].hung = (u8)R.hung;
                sum[i][mt].pos = R.pos; sum[i][mt].iters = R.iters; sum[i][mt].outside = R.outside;
                if (R.ran && !R.hung) ran++;
                if (mt == MT_WB && !t->label[0] && R.outside) {
                    forbidden_wb += R.outside;
                    if (findings_listed < 4) {
                        u64 k = 0;
                        for (; t->name[k] && k < 40; k++) findings[findings_listed][k] = t->name[k];
                        findings[findings_listed][k] = 0;
                        findings_listed++;
                    }
                } else {
                    outside_other += R.outside;
                }
                if (bm_hung) break;
                /* A checkpoint about every minute. */
                if (rdtsc() - last_cp > hz * 60) {
                    win_leave_this_cpu(0);
                    BS->RestoreTPL(old);
                    if (!EFI_ERROR(s_logs)) s_w = write_logs(dir, logs, mode, stamp);
                    old = BS->RaiseTPL(TPL_HIGH_LEVEL);
                    win_enter_this_cpu(0);
                    last_cp = rdtsc();
                }
            }
            /* Checkpoint after each type: the BSP leaves the kit's tables for the
               firmware's file protocol; the APs wait on their job word meanwhile. */
            win_leave_this_cpu(0);
            BS->RestoreTPL(old);
            if (!EFI_ERROR(s_logs)) s_w = write_logs(dir, logs, mode, stamp);
            con_s("BM done with type "); con_s(mt_name[mt]); con_s(EFI_ERROR(s_w) ? " (write FAILED)\n" : " (written)\n");
            old = BS->RaiseTPL(TPL_HIGH_LEVEL);
            win_enter_this_cpu(0);
        }
        if (!bm_hung) mp_run(job_leave, NULL, all);
        else win_leave_this_cpu(0);
        BS->RestoreTPL(old);
    } else if (per_ms) {
        tb_s(FT, "run.refused: ");
        tb_s(FT, !win ? WIN.refusal : !types_ok ? "the window is not WB by every CPU's MTRRs" : "no memory for the harness");
        tb_c(FT, '\n');
    }
    /* P3a: the device tests, after a screen that says what they touch. */
    int devmode = key == 'd' || key == 'D';
    static struct tbuf DL;
    EFI_STATUS s_dev = EFI_NOT_STARTED;
    if (devmode && types_ok) {
        char *p = (char *)bm_alloc_pages(64);
        tb_init(&DL, p ? p : info_mem, p ? 64 * 4096 : 1);
        dev_prepare(&DL, &M);
        tb_s(FT, DL.p);
        con_s("\nThe device tests will touch only these registers (strong UC mappings):\n");
        con_flush_tb(&DL, 0);
        con_s("Every written register is restored and read back at the end.\n"
              "Press D again to run them (any other key: skip).\n");
        drain_keys();
        int k2 = wait_key(0);
        if (k2 == 'd' || k2 == 'D') {
            EFI_TPL old = BS->RaiseTPL(TPL_HIGH_LEVEL);
            mp_run(job_enter, NULL, all);
            dev_run(&DL, hz, 1);
            mp_run(job_leave, NULL, all);
            BS->RestoreTPL(old);
        } else {
            tb_s(&DL, "DEVSKIP all: the user skipped the device tests at the prompt\n");
        }
        if (!EFI_ERROR(s_logs)) s_dev = bm_write_file(logs, L"bm-dev.log", DL.p, DL.n);
    } else if (devmode) {
        tb_s(FT, "run.refused: the kit's page tables are not usable (see window.*)\n");
    }
    /* P3b: the GPU register tests, opt-in behind a warning screen. */
    int gpumode = key == 'g' || key == 'G';
    static struct tbuf GL;
    EFI_STATUS s_gpu = EFI_NOT_STARTED;
    if (gpumode && types_ok) {
        char *p = (char *)bm_alloc_pages(16);
        tb_init(&GL, p ? p : info_mem, p ? 16 * 4096 : 1);
        con_s("\nWARNING: GPU register tests. They write two GuC scratch registers of the\n"
              "integrated GPU and its GT forcewake request, as the GuC kit does with the GuC\n"
              "in reset. Only after a FULL POWER-OFF (not a reboot) and with no OS booted\n"
              "since. Reading first (nothing written yet):\n");
        int g_ok = gpu_prepare(&GL, &M);
        tb_s(FT, GL.p);
        con_flush_tb(&GL, 0);
        if (g_ok) {
            con_s("Every written register is restored and read back at the end.\n"
                  "Press G again to run them (any other key: skip).\n");
            drain_keys();
            int k2 = wait_key(0);
            if (k2 == 'g' || k2 == 'G') {
                EFI_TPL old = BS->RaiseTPL(TPL_HIGH_LEVEL);
                mp_run(job_enter, NULL, all);
                gpu_run(&GL, hz, 1);
                mp_run(job_leave, NULL, all);
                BS->RestoreTPL(old);
            } else {
                tb_s(&GL, "DEVSKIP GPU: the user skipped the GPU tests at the prompt\n");
            }
        } else {
            tb_s(&GL, "DEVSKIP GPU: "); tb_s(&GL, gpu_why()); tb_s(&GL, "\ngpu.writes: none\n");
            con_s("The GPU tests cannot run (nothing was written). Press any key.\n");
            drain_keys();
            (void)wait_key(0);
        }
        if (!EFI_ERROR(s_logs)) s_gpu = bm_write_file(logs, L"bm-gpu.log", GL.p, GL.n);
    } else if (gpumode) {
        tb_s(FT, "run.refused: the kit's page tables are not usable (see window.*)\n");
    }
    /* A-WALK: the page-walk test (awalk.c), after a screen that gives its length. */
    int awmode = key == 'w' || key == 'W';
    static struct tbuf AL;
    EFI_STATUS s_aw = EFI_NOT_STARTED;
    int aw_ran = 0;
    const char *aw_len = "normal";
    if (awmode && types_ok) {
        char *p = (char *)bm_alloc_pages(64);
        tb_init(&AL, p ? p : info_mem, p ? 64 * 4096 : 1);
        int a_ok = awalk_prepare(&AL);
        con_s("\n");
        con_flush_tb(&AL, 0);
        if (a_ok) {
            con_s("The test maps and unmaps pages in unused slots of the kit's own page tables\n"
                  "only; no device register is touched. Choose its length:\n"
                  "  W  normal: each of the 8 variants for about 2 minutes (about 16 minutes)\n"
                  "  S  smoke: 50 ms per step (under a minute: checks that it runs)\n"
                  "  L  long: each variant for about 10 minutes (about 80 minutes)\n"
                  "(any other key: skip).\n");
            drain_keys();
            int k2 = wait_key(0);
            u64 combo_ms = 0;
            if (k2 == 'w' || k2 == 'W') { aw_len = "normal"; combo_ms = 120000; }
            else if (k2 == 's' || k2 == 'S') { aw_len = "smoke"; combo_ms = 0; }
            else if (k2 == 'l' || k2 == 'L') { aw_len = "long"; combo_ms = 600000; }
            else aw_len = "skipped";
            if (k2 == 'w' || k2 == 'W' || k2 == 's' || k2 == 'S' || k2 == 'l' || k2 == 'L') {
                EFI_TPL old = BS->RaiseTPL(TPL_HIGH_LEVEL);
                mp_run(job_enter, NULL, all);
                awalk_run(&AL, hz, aw_len, combo_ms);
                if (!awalk_stuck()) mp_run(job_leave, NULL, all);
                else win_leave_this_cpu(0);
                BS->RestoreTPL(old);
                aw_ran = 1;
            } else {
                tb_s(&AL, "awalk.skipped: not run, another key at the length prompt\n");
            }
        }
        awalk_finish();
        if (!EFI_ERROR(s_logs)) s_aw = bm_write_file(logs, L"bm-awalk.log", AL.p, AL.n);
    } else if (awmode) {
        tb_s(FT, "run.refused: the kit's page tables are not usable (see window.*)\n");
    }
    mp_stop();
    tb_kv(FT, "run.hung", (u64)bm_hung);
    tb_kv(FT, "run.aps_left_stuck", (u64)MP.stuck);

    /* Final files. */
    tb_init(&I, info_mem, sizeof info_mem);
    tb_ks(&I, "kit", "x86_64-bm");
    tb_ks(&I, "mode", mode);
    tb_ks(&I, "stamp", stamp);
    tb_ks(&I, "states_source", bm_states_source);
    tb_kv(&I, "ms_per_test_and_type", per_ms);
    tb_kv(&I, "pairs", npairs);
    tb_kv(&I, "pairs_run", ran);
    tb_kv(&I, "pairs_skipped_lock_controls", skipped_lock);
    tb_kv(&I, "hung", (u64)bm_hung);
    tb_kv(&I, "kraken_forbidden_wb_iterations", forbidden_wb);
    tb_kv(&I, "outside_kraken_other_iterations", outside_other);
    tb_s(&I, "generator_skipped:\n"); tb_s(&I, bm_skipped);
    EFI_STATUS s_f = EFI_NOT_STARTED;
    if (!EFI_ERROR(s_dir)) {
        s_f = bm_write_file(dir, L"facts.txt", FT->p, FT->n);
        bm_write_file(dir, L"run_info.txt", I.p, I.n);
        if (per_ms && !EFI_ERROR(s_logs) && types_ok) s_w = write_logs(dir, logs, mode, stamp);
    }

    dg_reset();
    tb_init(&L, line, sizeof line); tb_s(&L, "KRAKEN BM "); tb_s(&L, mode); if (bm_hung) tb_s(&L, " HUNG"); dg_line(line);
    if (per_ms && types_ok && sel_m1) {
        dg_line("TEST                WB    WT    UC    WC");
        for (int i = 0; i < bm_nxtests && i < MAXT; i++) {
            const struct bm_xtest *t = bm_xtests[i];
            if (!is_m1_row(t)) continue;
            tb_init(&L, line, sizeof line);
            int ended = 0;
            for (int c = 0; c < 16; c++) { if (!t->name[c]) ended = 1; tb_c(&L, ended ? ' ' : t->name[c]); }
            for (int mt = 0; mt < MT_N; mt++) {
                if (!(t->types >> mt & 1) || !sum[i][mt].ran) { tb_s(&L, "     -"); continue; }
                count6(&L, sum[i][mt].pos, sum[i][mt].outside != 0);
            }
            dg_line(line);
        }
    } else if (per_ms && types_ok) {
        dg_line("TYPE  PAIRS   RUN  OUTSIDE-KRAKEN  SB-REL");
        for (int mt = 0; mt < MT_N; mt++) {
            u64 np = 0, nr = 0, out = 0, sb = 0;
            for (int i = 0; i < bm_nxtests && i < MAXT; i++) {
                const struct bm_xtest *t = bm_xtests[i];
                if (!(t->types >> mt & 1) || !selected(t)) continue;
                np++;
                nr += sum[i][mt].ran;
                out += sum[i][mt].outside ? 1 : 0;
                if (!t->label[0] && !memcmp(t->path, "corpus/x86_64/SB.litmus", 24)) sb = sum[i][mt].pos;
            }
            tb_init(&L, line, sizeof line); tb_s(&L, mt_name[mt]);
            count6(&L, np, 0); count6(&L, nr, 0); tb_s(&L, "      "); count6(&L, out, 0); tb_s(&L, "  "); count6(&L, sb, 0);
            dg_line(line);
        }
        dg_line("(OUTSIDE-KRAKEN: TESTS; WB UNLABELLED = FINDINGS)");
        for (int k = 0; k < findings_listed; k++) {
            tb_init(&L, line, sizeof line); tb_s(&L, "WB FINDING "); tb_s(&L, findings[k]); dg_line(line);
        }
    } else if (per_ms) {
        dg_line("TESTS REFUSED: SEE FACTS.TXT");
    }
    if (devmode) {
        tb_init(&L, line, sizeof line);
        if (!DEVSUM.ran) tb_s(&L, "DEVICE TESTS NOT RUN");
        else { tb_s(&L, "DEVICE FINDINGS "); tb_u(&L, (u64)DEVSUM.findings); tb_s(&L, EFI_ERROR(s_dev) ? " LOG FAILED" : " LOG OK"); }
        dg_line(line);
        for (int k = 0; k < DEVSUM.findings && k < 4; k++) { tb_init(&L, line, sizeof line); tb_s(&L, "DEV FINDING "); tb_s(&L, DEVSUM.line[k]); dg_line(line); }
    }
    if (gpumode) {
        tb_init(&L, line, sizeof line);
        if (!GPUSUM.ran) tb_s(&L, "GPU TESTS NOT RUN (SEE BM-GPU.LOG)");
        else { tb_s(&L, "GPU FINDINGS "); tb_u(&L, (u64)GPUSUM.findings); tb_s(&L, EFI_ERROR(s_gpu) ? " LOG FAILED" : " LOG OK"); }
        dg_line(line);
        for (int k = 0; k < GPUSUM.findings && k < 4; k++) { tb_init(&L, line, sizeof line); tb_s(&L, "GPU FINDING "); tb_s(&L, GPUSUM.line[k]); dg_line(line); }
    }
    if (awmode) awalk_digest(aw_len, aw_ran, s_aw);
    if (per_ms && types_ok) {
        tb_init(&L, line, sizeof line); tb_s(&L, "KRAKEN-FORBIDDEN WB "); tb_u(&L, forbidden_wb);
        tb_s(&L, " OTHER "); tb_u(&L, outside_other); dg_line(line);
    }
    facts_digest();
    tb_init(&L, line, sizeof line); tb_s(&L, "FILES ");
    tb_s(&L, EFI_ERROR(s_dir) ? "NO DIR" : EFI_ERROR(s_f) ? "FACTS FAILED" : (per_ms && types_ok && EFI_ERROR(s_w)) ? "LOGS FAILED" : "WRITTEN OK");
    dg_line(line);
    tb_init(&L, line, sizeof line); tb_s(&L, stamp[0] ? stamp : "NO STAMP"); dg_line(line);
    tb_init(&L, line, sizeof line); tb_s(&L, "CRC WB LOG "); tb_h(&L, crc32(LOG[MT_WB].p, LOG[MT_WB].n), 8);
    tb_s(&L, " FACTS "); tb_h(&L, crc32(FT->p, FT->n), 8); dg_line(line);
    dg_line("PRESS A KEY TO POWER OFF");
    u64 dn = dg_text(dg_mem, sizeof dg_mem);
    if (!EFI_ERROR(s_dir)) {
        bm_write_file(dir, L"DIGEST.TXT", dg_mem, dn);
        if (logs) logs->Close(logs);
        dir->Close(dir);
    }
    con_s("\n");
    con_s(dg_mem);
    con_s("BM DONE: PRESS A KEY TO POWER OFF\n");
    ST->ConOut->ClearScreen(ST->ConOut);
    dg_show();
    drain_keys();
    wait_key(900);
    ST->RuntimeServices->ResetSystem(EfiResetShutdown, EFI_SUCCESS, 0, NULL);
    return EFI_SUCCESS;
}
