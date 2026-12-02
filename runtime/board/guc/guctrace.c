/*
 * GuC message trace: recording and comparison (see guctrace.h). No libc;
 * output goes through hw_puts. The comparison walks both traces in step and,
 * at a mismatch, looks for the nearest pair of equal lines at most GT_WIN
 * lines ahead on either side (I: enough to resynchronise after a missing,
 * extra or changed message); without one, one line of each side differs.
 */
#include <stdint.h>

#include "guctrace.h"
#include "hw.h"

#define GT_BYTES 16384u
#define GT_LINES 512u
#define GT_WIN   8u
#define GT_COLS  160u

static char buf[GT_BYTES];
static uint32_t len;
static int overflow;

struct lines {
    const char *s[GT_LINES];
    uint32_t n;
    int full;               /* more than GT_LINES lines */
};

static struct lines exp_l, got_l;

static void put(char c)
{
    if (len < GT_BYTES - 1)
        buf[len++] = c;
    else
        overflow = 1;
}

static void put_hex(uint32_t v)
{
    int i;

    for (i = 28; i >= 0; i -= 4)
        put("0123456789abcdef"[(v >> i) & 15]);
}

void gt_clear(void)
{
    len = 0;
    overflow = 0;
}

void gt_rec(const char *tag, const uint32_t *a, uint32_t n, const uint32_t *r, uint32_t m)
{
    uint32_t i, start = len;

    while (*tag)
        put(*tag++);
    for (i = 0; i < n; i++) {
        put(' ');
        put_hex(a[i]);
    }
    if (r != 0) {
        put(' ');
        put('=');
        for (i = 0; i < m; i++) {
            put(' ');
            put_hex(r[i]);
        }
    }
    put('\n');
    if (overflow)
        len = start;        /* no partial line */
    buf[len] = 0;
}

static void split(const char *t, struct lines *l)
{
    l->n = 0;
    l->full = 0;
    while (*t) {
        if (l->n == GT_LINES) {
            l->full = 1;
            return;
        }
        l->s[l->n++] = t;
        while (*t && *t != '\n')
            t++;
        if (*t == '\n')
            t++;
    }
}

static int eq(const char *a, const char *b)
{
    while (*a && *a != '\n' && *a == *b) {
        a++;
        b++;
    }
    return (*a == 0 || *a == '\n') && (*b == 0 || *b == '\n');
}

static void put_line(const char *pfx, const char *s)
{
    char out[GT_COLS + 4];
    uint32_t i = 0;

    while (*pfx)
        out[i++] = *pfx++;
    while (*s && *s != '\n' && i < GT_COLS)
        out[i++] = *s++;
    out[i++] = '\n';
    out[i] = 0;
    hw_puts(out);
}

static void put_dec(char *p, uint32_t v)
{
    char t[12];
    int n = 0;

    do {
        t[n++] = (char)('0' + v % 10);
        v /= 10;
    } while (v);
    while (n)
        *p++ = t[--n];
    *p = 0;
}

static void put_text_dec(const char *a, uint32_t v)
{
    char d[12];

    put_dec(d, v);
    hw_puts(a);
    hw_puts(d);
}

void gt_putd(uint32_t v)
{
    put_text_dec("", v);
}

void gt_putx(uint32_t v)
{
    char d[11];
    int i;

    d[0] = '0';
    d[1] = 'x';
    for (i = 0; i < 8; i++)
        d[2 + i] = "0123456789abcdef"[(v >> (28 - 4 * i)) & 15];
    d[10] = 0;
    hw_puts(d);
}

/* Walk both traces; with print, show the differing stretches (at most maxp lines). */
static uint32_t walk(uint32_t maxp, int print)
{
    const struct lines *e = &exp_l, *g = &got_l;
    uint32_t i = 0, j = 0, d = 0, shown = 0, k, x, a, b;
    int more = 0;

    while (i < e->n || j < g->n) {
        if (i < e->n && j < g->n && eq(e->s[i], g->s[j])) {
            i++;
            j++;
            continue;
        }
        /* One side used up: the rest of the other is one stretch. */
        a = j < g->n ? i < e->n : e->n - i;
        b = i < e->n ? j < g->n : g->n - j;
        for (k = 1; k <= 2 * GT_WIN && i < e->n && j < g->n; k++) {
            for (x = 0; x <= k; x++) {
                if (x > GT_WIN || k - x > GT_WIN || i + x >= e->n || j + k - x >= g->n)
                    continue;
                if (eq(e->s[i + x], g->s[j + k - x]))
                    break;
            }
            if (x <= k) {
                a = x;
                b = k - x;
                break;
            }
        }
        d += a > b ? a : b;
        if (print && shown == maxp && !more) {
            hw_puts("... more differences not shown\n");
            more = 1;
        }
        if (print && shown < maxp) {
            put_text_dec("@ exp line ", i + 1);
            put_text_dec(", got line ", j + 1);
            hw_puts("\n");
            shown++;
            for (x = 0; x < a && shown < maxp; x++, shown++)
                put_line("- ", e->s[i + x]);
            for (x = 0; x < b && shown < maxp; x++, shown++)
                put_line("+ ", g->s[j + x]);
        }
        i += a;
        j += b;
    }
    return d;
}

uint32_t gt_compare(const char *exp, uint32_t maxp)
{
    uint32_t d;

    buf[len] = 0;
    split(exp, &exp_l);
    split(buf, &got_l);
    d = walk(maxp, 0) + (overflow || exp_l.full || got_l.full);
    put_text_dec("GUCTRACE expected ", exp_l.n);
    put_text_dec(" got ", got_l.n);
    put_text_dec(" differ ", d);
    hw_puts(overflow || exp_l.full || got_l.full ? " (trace buffer full)\n" : "\n");
    walk(maxp, 1);
    return d;
}

void gt_dump(void)
{
    uint32_t i;

    buf[len] = 0;
    split(buf, &got_l);
    for (i = 0; i < got_l.n; i++)
        put_line("T ", got_l.s[i]);
}
