/*
 * Bare-metal kit: included at the end of each generated test (after the
 * test's code). Wraps it into a struct bm_xtest named XID. The generator
 * defines XID, XPATH, XLABEL, XTYPES, XFLAGS, XHAVEK, XNALLOWED and
 * x_allowed[] before including this file.
 */
static uint64_t x_addr(ctx_t *c, int i, int l)
{
    return (uint64_t)(uintptr_t)(c->mem + (size_t)i * BLK + (size_t)l * LOCSTRIDE + loc_off[l]);
}
static void x_init(int t, unsigned char *io, unsigned char *mem, int i)
{
    ctx_t c;
    memset(&c, 0, sizeof c);
    c.mem = mem;
    init_regs(t, (u128 *)io, x_addr, &c, i);
}
/* As the Linux harness: the location's lines zeroed, then its initial value
   (a number, or another location's address). Stores of 8 bytes where they fit. */
static void x_locinit(unsigned char *mem, int i)
{
    ctx_t c;
    memset(&c, 0, sizeof c);
    c.mem = mem;
    for (int l = 0; l < NLOCS; l++) {
        uint64_t a = x_addr(&c, i, l);
        volatile uint64_t *z = (volatile uint64_t *)(uintptr_t)(a & ~63ull);
        for (int k = 0; k < 16; k++) z[k] = 0;
    }
    for (int l = 0; l < NLOCS; l++) {
        unsigned char *lp = (unsigned char *)(uintptr_t)x_addr(&c, i, l);
        uint64_t v;
        if (loc_init[l] < 0) v = x_addr(&c, i, (int)(-1 - loc_init[l]));
        else if (loc_init[l] > 0) v = (uint64_t)loc_init[l];
        else continue;
        int n = loc_size[l] < 8 ? loc_size[l] : 8;
        for (int k = 0; k < n; k++) ((volatile unsigned char *)lp)[k] = (unsigned char)(v >> (8 * k));
    }
}
static void x_read(u128 *v, unsigned char *mem, unsigned char *const *io, int i)
{
    ctx_t c;
    memset(&c, 0, sizeof c);
    c.mem = mem;
    for (int t = 0; t < NTHREADS; t++) c.io[t] = io[t];
    read_obs(v, &c, i);
    for (int o = 0; o < NOBS; o++)
        if (obs_bytes[o] >= 8 && (v[o] >> 64) == 0)
            for (int l = 0; l < NLOCS; l++)
                if ((uint64_t)v[o] == x_addr(&c, i, l)) { v[o] = SYM(l); break; }
}
#ifndef SIZE_CAP
#define SIZE_CAP 0
#define RUNS_CAP 0
#endif
const struct bm_xtest XID = {
    XPATH, XLABEL, TEST_NAME, COND_TEXT, NTHREADS, NLOCS, NOBS, IOSZ, BLK, LOCSTRIDE, BLKALIGN,
    SIZE_CAP, RUNS_CAP, XFLAGS, XTYPES, loc_name, obs_name, obs_bytes,
    run_thread, x_init, x_locinit, x_read, cond_holds, XHAVEK, XNALLOWED, x_allowed,
};
