/*
 * rtldev: vfio-user server modelling the board's Realtek RTL8168h
 * (10ec:8168 rev 0x15) for QEMU's vfio-user-pci. See README.md.
 *
 *   rtldev --socket PATH [options] [-- command args...]
 *
 * With a command (normally QEMU), rtldev starts it after the socket
 * listens, serves it, and exits with its exit status; on a strict-mode
 * violation it terminates the command and exits with status 3.
 */
#include <errno.h>
#include <getopt.h>
#include <inttypes.h>
#include <poll.h>
#include <signal.h>
#include <stdarg.h>
#include <stdbool.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/types.h>
#include <sys/un.h>
#include <sys/wait.h>
#include <time.h>
#include <unistd.h>

#include "libvfio-user.h"
#include "cfg.h"
#include "dmaregs.h"
#include "rtl.h"

#define BAR0_SIZE       256
#define BAR2_SIZE       4096
#define BAR4_SIZE       16384
#define MSIX_PBA        0x800

struct server {
    vfu_ctx_t *ctx;
    struct rtl m;
    int verbose;
    int io_bar;
    int intx_only;              /* --intx-only: no MSI or MSI-X capability */
    pid_t child;
    uint8_t bar4[BAR4_SIZE];
    int in_cb;                  /* inside a region access */
    /* The hub link (--net): a stream client to QEMU's -netdev stream. */
    const char *net_path;
    int net_fd;
    uint64_t net_retry_ns;
    struct rtl_framer framer;
    unsigned long tx_frames, rx_frames, rx_taken;
};

static struct server S;

static void
slog(const char *fmt, ...)
{
    struct timespec ts;
    va_list ap;

    clock_gettime(CLOCK_MONOTONIC, &ts);
    fprintf(stderr, "rtldev[%ld.%03ld]: ", (long)ts.tv_sec, ts.tv_nsec / 1000000);
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fputc('\n', stderr);
    fflush(stderr);
}

static uint64_t
now_ns(void)
{
    struct timespec ts;

    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (uint64_t)ts.tv_sec * 1000000000u + (uint64_t)ts.tv_nsec;
}

static void
vfu_log_cb(vfu_ctx_t *ctx, int level, const char *msg)
{
    (void)ctx;
    slog("vfu(%d): %s", level, msg);
}

/* ---- configuration space ---- */

static void
cfg_store(uint8_t *cfg, uint32_t off, const uint8_t *buf, size_t count)
{
    size_t i;

    for (i = 0; i < count; i++) {
        if (cfg_writable(off + (uint32_t)i, S.intx_only)) {
            cfg[off + i] = buf[i];
        } else if (buf[i] != cfg[off + i]) {
            slog("CFG-RO write off=0x%03x val=0x%02x ignored", off + (unsigned)i, buf[i]);
        }
    }
}

static ssize_t
cfg_cb(vfu_ctx_t *c, char *buf, size_t count, loff_t off, bool is_write)
{
    uint8_t *cfg = (uint8_t *)vfu_pci_get_config_space(c);

    if (off < 0 || off + (loff_t)count > CFG_SPACE_SIZE) {
        errno = EINVAL;
        return -1;
    }
    if (!is_write) {
        memcpy(buf, cfg + off, count);
        return (ssize_t)count;
    }
    if (S.verbose) {
        uint32_t v = 0;

        memcpy(&v, buf, count < 4 ? count : 4);
        slog("CFG W off=0x%03llx size=%zu val=0x%x", (unsigned long long)off, count, v);
    }
    cfg_store(cfg, (uint32_t)off, (const uint8_t *)buf, count);
    return (ssize_t)count;
}

/* The capability registers to their reset values (the header belongs to
 * libvfio-user and QEMU). */
static void
cfg_fill(int header)
{
    uint8_t *cfg = (uint8_t *)vfu_pci_get_config_space(S.ctx);
    uint8_t keep[0x40];

    memcpy(keep, cfg, sizeof(keep));
    cfg_image(cfg, S.intx_only);
    if (!header) {
        memcpy(cfg, keep, sizeof(keep));
    }
}

/* CSI (design 1.4): the function reaching its own configuration space. */
static uint32_t
op_cfg_read32(void *opaque, uint32_t off)
{
    uint8_t *cfg = (uint8_t *)vfu_pci_get_config_space(S.ctx);
    uint32_t v;

    (void)opaque;
    memcpy(&v, cfg + (off & 0xffc), 4);
    return v;
}

static void
op_cfg_write32(void *opaque, uint32_t off, uint32_t val, uint32_t byte_en)
{
    uint8_t *cfg = (uint8_t *)vfu_pci_get_config_space(S.ctx);
    uint32_t i;

    (void)opaque;
    off &= 0xffc;
    if (off < 0x40) {
        slog("CSI write to header offset 0x%03x ignored", off);
        return;
    }
    for (i = 0; i < 4; i++) {
        if (byte_en & (1u << i)) {
            uint8_t b = (uint8_t)(val >> (8 * i));

            cfg_store(cfg, off + i, &b, 1);
        }
    }
}

/* ---- model callbacks ---- */

static void
op_irq(void *opaque)
{
    (void)opaque;
    /* MSI-X vector 0, MSI or INTx: whichever QEMU set up last. I: INTx is
     * sent as an edge; there is no deassert message in libvfio-user. */
    if (vfu_irq_trigger(S.ctx, 0) != 0) {
        slog("interrupt not sent: %s (no vector enabled by the guest?)", strerror(errno));
    } else if (S.verbose) {
        slog("interrupt");
    }
}

/* DMA at a bus address (an IOVA behind QEMU's intel-iommu), as gfxdev
 * does it (tools/gfxdev/src/gfxdev.c dma_rw). */
static int
dma_rw(uint64_t addr, void *buf, uint32_t len, int is_write)
{
    dma_sg_t *sg = alloca(dma_sg_size());
    struct iovec iov;
    int n;

    if (len == 0) {
        return 0;
    }
    n = vfu_addr_to_sgl(S.ctx, (vfu_dma_addr_t)(uintptr_t)addr, len, sg, 1,
                        is_write ? PROT_WRITE : PROT_READ);
    if (n != 1) {
        return -1;
    }
    if (vfu_sg_is_mappable(S.ctx, sg)) {
        if (vfu_sgl_get(S.ctx, sg, &iov, 1, 0) != 0) {
            return -1;
        }
        if (is_write) {
            memcpy(iov.iov_base, buf, len);
        } else {
            memcpy(buf, iov.iov_base, len);
        }
        vfu_sgl_put(S.ctx, sg, &iov, 1);
        return 0;
    }
    if (S.in_cb) {
        /* I: a DMA message from inside a region access would deadlock
         * (gfxdev's rule); only --tx-sync gets here. */
        slog("DMA 0x%" PRIx64 " not mappable inside an MMIO access; "
             "use memory-backend-memfd,share=on", addr);
        return -1;
    }
    return is_write ? vfu_sgl_write(S.ctx, sg, 1, buf) : vfu_sgl_read(S.ctx, sg, 1, buf);
}

static int
op_dma_read(void *opaque, uint64_t addr, void *buf, uint32_t len)
{
    (void)opaque;
    return dma_rw(addr, buf, len, 0);
}

static int
op_dma_write(void *opaque, uint64_t addr, const void *buf, uint32_t len)
{
    (void)opaque;
    return dma_rw(addr, (void *)buf, len, 1);
}

/* --zc-check: the host address behind a bus address (memfd-shared guest
 * memory: the same guest page under two IOVAs maps to one host address). */
static uintptr_t
op_dma_host(void *opaque, uint64_t addr)
{
    dma_sg_t *sg = alloca(dma_sg_size());
    struct iovec iov;
    uintptr_t h = 0;

    (void)opaque;
    if (vfu_addr_to_sgl(S.ctx, (vfu_dma_addr_t)(uintptr_t)addr, 1, sg, 1, PROT_READ) != 1 ||
        !vfu_sg_is_mappable(S.ctx, sg) || vfu_sgl_get(S.ctx, sg, &iov, 1, 0) != 0) {
        return 0;
    }
    h = (uintptr_t)iov.iov_base;
    vfu_sgl_put(S.ctx, sg, &iov, 1);
    return h;
}

static void net_close(const char *why);

/* A frame for the hub: the stream header, then the frame. */
static void
op_tx_frame(void *opaque, const uint8_t *f, uint32_t len)
{
    uint8_t hdr[4];
    struct iovec iov[2];
    struct msghdr mh;
    size_t want = 4 + (size_t)len, done = 0;

    (void)opaque;
    S.tx_frames++;
    if (S.verbose) {
        slog("TX frame %u bytes", len);
    }
    if (S.net_fd < 0) {
        return;     /* no partner: the frame is lost, as on an unplugged port */
    }
    rtl_frame_header(len, hdr);
    while (done < want) {
        ssize_t r;

        iov[0].iov_base = hdr + (done < 4 ? done : 4);
        iov[0].iov_len = done < 4 ? 4 - done : 0;
        iov[1].iov_base = (void *)(f + (done > 4 ? done - 4 : 0));
        iov[1].iov_len = len - (done > 4 ? done - 4 : 0);
        memset(&mh, 0, sizeof(mh));
        mh.msg_iov = iov;
        mh.msg_iovlen = 2;
        r = sendmsg(S.net_fd, &mh, MSG_NOSIGNAL);
        if (r < 0 && errno == EINTR) {
            continue;
        }
        if (r <= 0) {
            net_close(strerror(errno));
            return;
        }
        done += (size_t)r;
    }
}

static void
op_log(void *opaque, const char *line)
{
    (void)opaque;
    slog("%s", line);
}

static const struct rtl_ops OPS = {
    .irq = op_irq,
    .log = op_log,
    .cfg_read32 = op_cfg_read32,
    .cfg_write32 = op_cfg_write32,
    .dma_read = op_dma_read,
    .dma_write = op_dma_write,
    .tx_frame = op_tx_frame,
    .dma_host = op_dma_host,
};

/* ---- the hub link (design 2.5) ---- */

static void
net_close(const char *why)
{
    if (S.net_fd < 0) {
        return;
    }
    slog("net: disconnected from %s (%s): link partner gone", S.net_path, why);
    close(S.net_fd);
    S.net_fd = -1;
    S.net_retry_ns = now_ns() + 100000000u;
    memset(&S.framer, 0, sizeof(S.framer));
    rtl_set_partner(&S.m, 0);
}

/* Connects to QEMU's stream server (retried every 100 ms until it
 * listens); the connection is the link partner. */
static void
net_try_connect(void)
{
    struct sockaddr_un sa;
    int fd;

    if (S.net_path == NULL || S.net_fd >= 0 || now_ns() < S.net_retry_ns) {
        return;
    }
    S.net_retry_ns = now_ns() + 100000000u;
    memset(&sa, 0, sizeof(sa));
    sa.sun_family = AF_UNIX;
    snprintf(sa.sun_path, sizeof(sa.sun_path), "%s", S.net_path);
    fd = socket(AF_UNIX, SOCK_STREAM | SOCK_CLOEXEC, 0);
    if (fd < 0) {
        return;
    }
    if (connect(fd, (struct sockaddr *)&sa, sizeof(sa)) != 0) {
        close(fd);
        return;
    }
    S.net_fd = fd;
    slog("net: connected to %s: link partner present", S.net_path);
    rtl_set_partner(&S.m, 1);
}

static void
net_frame(void *opaque, const uint8_t *f, uint32_t len)
{
    (void)opaque;
    S.rx_frames++;
    if (rtl_rx_input(&S.m, f, len) == 1) {
        S.rx_taken++;
    }
    if (S.verbose) {
        slog("RX frame %u bytes", len);
    }
}

static void
net_read(void)
{
    uint8_t b[65536];
    ssize_t r = recv(S.net_fd, b, sizeof(b), MSG_DONTWAIT);

    if (r == 0 || (r < 0 && errno != EAGAIN && errno != EWOULDBLOCK && errno != EINTR)) {
        net_close(r == 0 ? "closed by QEMU" : strerror(errno));
        return;
    }
    if (r > 0 && rtl_framer_feed(&S.framer, b, (uint32_t)r, net_frame, NULL) != 0) {
        net_close("bad stream frame length");
    }
}

/* ---- BARs ---- */

static ssize_t
win_access(int bar, char *buf, size_t count, loff_t off, bool is_write)
{
    uint32_t v = 0;
    size_t done;

    rtl_tick(&S.m, now_ns());
    if (count == 8) {
        /* Two dword accesses, low first (I:). */
        for (done = 0; done < 8; done += 4) {
            win_access(bar, buf + done, 4, off + (loff_t)done, is_write);
        }
        return 8;
    }
    if (count != 1 && count != 2 && count != 4) {
        errno = EINVAL;
        return -1;
    }
    if (bar == 0) {
        /* The BAR0 I/O mirror is deferred (decision 22). */
        rtl_refuse(&S.m, "BAR0 I/O access off=0x%llx: the I/O mirror is deferred",
                   (unsigned long long)off);
        if (S.m.p.strict) {
            memset(buf, 0xff, count);
            return (ssize_t)count;
        }
    }
    if (is_write) {
        memcpy(&v, buf, count);
        if (S.verbose) {
            slog("BAR%d W off=0x%02llx size=%zu val=0x%x", bar, (unsigned long long)off, count, v);
        }
        rtl_write(&S.m, (uint32_t)off, (unsigned)count, v);
    } else {
        v = rtl_read(&S.m, (uint32_t)off, (unsigned)count);
        memcpy(buf, &v, count);
        if (S.verbose) {
            slog("BAR%d R off=0x%02llx size=%zu val=0x%x", bar, (unsigned long long)off, count, v);
        }
    }
    return (ssize_t)count;
}

static ssize_t
bar0_cb(vfu_ctx_t *c, char *b, size_t n, loff_t o, bool w)
{
    ssize_t r;

    (void)c;
    S.in_cb = 1;
    r = win_access(0, b, n, o, w);
    S.in_cb = 0;
    return r;
}

static ssize_t
bar2_cb(vfu_ctx_t *c, char *b, size_t n, loff_t o, bool w)
{
    ssize_t r;

    (void)c;
    S.in_cb = 1;
    r = win_access(2, b, n, o, w);
    S.in_cb = 0;
    return r;
}

/* BAR4: QEMU emulates the MSI-X table itself (hw/vfio/pci.c msix_init on
 * the BAR); PBA reads come here and read 0 (design 1.7). */
static ssize_t
bar4_cb(vfu_ctx_t *c, char *b, size_t n, loff_t o, bool w)
{
    (void)c;
    if (o < 0 || o + (loff_t)n > BAR4_SIZE) {
        errno = EINVAL;
        return -1;
    }
    if (w) {
        memcpy(S.bar4 + o, b, n);
    } else if (o >= MSIX_PBA) {
        memset(b, 0, n);
    } else {
        memcpy(b, S.bar4 + o, n);
    }
    return (ssize_t)n;
}

static int
reset_cb(vfu_ctx_t *c, vfu_reset_type_t type)
{
    (void)c;
    slog("reset (type %d)", (int)type);
    S.m.now_ns = now_ns();
    rtl_reset(&S.m);
    cfg_fill(0);
    memset(S.bar4, 0, sizeof(S.bar4));
    return 0;
}

static void
dma_reg_cb(vfu_ctx_t *c, vfu_dma_info_t *info)
{
    (void)c;
    if (S.verbose) {
        slog("DMA map iova=0x%" PRIxPTR "+0x%zx", (uintptr_t)info->iova.iov_base,
             info->iova.iov_len);
    }
}

static void
dma_unreg_cb(vfu_ctx_t *c, vfu_dma_info_t *info)
{
    (void)c;
    if (S.verbose) {
        slog("DMA unmap iova=0x%" PRIxPTR "+0x%zx", (uintptr_t)info->iova.iov_base,
             info->iova.iov_len);
    }
}

/* ---- process ---- */

static void
usage(void)
{
    fprintf(stderr,
"usage: rtldev --socket PATH [options] [-- command args...]\n"
"  --strict              exit 3 on any access outside the driver envelope\n"
"  --verbose             log every register access\n"
"  --mac XX:XX:XX:XX:XX:XX  MAC0-5 at reset (default 02:00:00:81:68:00,\n"
"                        locally administered)\n"
"  --irq-unmask-edge on|off  an IntrMask write that unmasks a set status bit\n"
"                        sends a message (default off)\n"
"  --an-delay-ms N       auto-negotiation time (default 50)\n"
"  --flag-busy-reads N   indirect command flags stay busy for N reads (default 0)\n"
"  --no-partner          no link partner: the link stays down\n"
"  --net PATH            connect to QEMU's -netdev stream server at PATH (a\n"
"                        hubport's peer); the connection is the link partner\n"
"  --tx-sync             process TxPoll and counter commands inside the MMIO\n"
"                        write (needs memory-backend-memfd,share=on)\n"
"  --no-io-bar           do not declare BAR0 (I/O)\n"
"  --rx-rewrite OFF:VAL[:US|:arm]  test of the driver's single fetch: US\n"
"                        microseconds (default 0) after each received frame's\n"
"                        write-back, or once the driver has armed its descriptor\n"
"                        again (arm), byte OFF of the frame := VAL (the device\n"
"                        breaks the RX write window on purpose; logged with opts1\n"
"                        as it then reads)\n"
"  --txpoll-drop-busy US  a TX pass that sends keeps the engine busy for US\n"
"                        microseconds, TxOK at its end; a TxPoll meanwhile is\n"
"                        dropped and logged (the driver must kick again)\n"
"  --intx-only           no MSI or MSI-X capability (INTx only): a driver that\n"
"                        needs a message interrupt must refuse the function\n"
"  --coalesce N[:US]     hold RxOK's message until N frames have set it, or US\n"
"                        microseconds after the first (N 1 with US: holdoff only;\n"
"                        N > 1 without US waits for N frames however long)\n"
"  --rx-race N[:US][:pre]  hold every N-th frame from the wire and write it to the\n"
"                        ring inside the driver's next IntrStatus write, or after\n"
"                        US microseconds (default 1000000) without one\n"
"  --rx-slot-check       check each received frame's descriptors: refused when a\n"
"                        slot is armed with the address of its last frame (M1) or\n"
"                        a buffer overlaps one armed at another slot (M6)\n"
"  --tx-race N[:US][:pre]  hold every N-th TX pass (OWN stays set) and run it inside\n"
"                        the driver's next IntrStatus write, after the acknowledge,\n"
"                        or after US microseconds (default 1000000) without one;\n"
"                        pre (both races): before the acknowledge is applied\n"
"  --tx-hold US|never    every TX pass waits US microseconds after its TxPoll;\n"
"                        never: no TX pass runs (a send that never completes)\n"
"  --tx-noirq            TX passes complete but TxOK is never set or sent\n"
"  --rdu-relatch         RxOverflow (0x10) latched again after every IntrStatus\n"
"                        acknowledge while RE is on and the receive descriptor\n"
"                        has OWN clear (the board's storm with an unarmed ring)\n"
"  --irq-at {r|w|p}OFF:N:BITS  right after the N-th read/write at offset OFF, set\n"
"                        BITS in IntrStatus as the chip would (once; up to 4);\n"
"                        p: reads that returned a bit set in IntrMask (with\n"
"                        0x3e: between the driver's wake read and its ack)\n"
"  --zc-check[=ro]       log whether each TX frame's buffer is an RX slot's last\n"
"                        delivered buffer (zero-copy evidence); refused if that slot\n"
"                        is armed again; ro: probe the buffer for device write access\n");
}

static uint64_t
num(const char *s)
{
    char *end;
    uint64_t v = strtoull(s, &end, 0);

    if (*s == '\0' || *end != '\0') {
        fprintf(stderr, "rtldev: bad number '%s'\n", s);
        exit(2);
    }
    return v;
}

static int
parse_mac(const char *s, uint8_t mac[6])
{
    unsigned b[6];
    char tail;
    int i;

    if (sscanf(s, "%2x:%2x:%2x:%2x:%2x:%2x%c", &b[0], &b[1], &b[2], &b[3], &b[4],
               &b[5], &tail) != 6) {
        return -1;
    }
    for (i = 0; i < 6; i++) {
        mac[i] = (uint8_t)b[i];
    }
    return (mac[0] & 1) ? -1 : 0;       /* not a multicast address */
}

/*
 * Stop the child. Close the vfio-user connection first: a vCPU blocked on an
 * MMIO reply holds QEMU's main lock and would otherwise ignore SIGTERM until
 * its request times out. SIGKILL after 5 s.
 */
static void
stop_child(void)
{
    int i;

    if (S.child <= 0) {
        return;
    }
    vfu_destroy_ctx(S.ctx);
    S.ctx = NULL;
    kill(S.child, SIGTERM);
    for (i = 0; i < 50; i++) {
        if (waitpid(S.child, NULL, WNOHANG) == S.child) {
            S.child = 0;
            return;
        }
        usleep(100000);
    }
    slog("pid %d ignored SIGTERM, sending SIGKILL", (int)S.child);
    kill(S.child, SIGKILL);
    waitpid(S.child, NULL, 0);
    S.child = 0;
}

static void
finish(int code)
{
    if (S.m.p.txpoll_drop_us != 0) {
        slog("txpoll-drop-busy %u us: %lu TxPoll(s) dropped", S.m.p.txpoll_drop_us,
             S.m.txpoll_drops);
    }
    if (S.m.p.co_frames != 0) {
        slog("coalesce %u:%u: %lu held message(s) sent, %lu dropped", S.m.p.co_frames,
             S.m.p.co_us, S.m.co_sent, S.m.co_dropped);
    }
    if (S.m.p.race_every != 0) {
        slog("rx-race every %u: %lu inside the IntrStatus write, %lu late, %lu frame(s) taken",
             S.m.p.race_every, S.m.race_hit, S.m.race_late, S.m.race_taken);
    }
    if (S.m.p.tx_race_every != 0) {
        slog("tx-race every %u: %lu TX pass(es), %lu inside the IntrStatus write, %lu late",
             S.m.p.tx_race_every, S.m.tx_passes, S.m.tx_race_hit, S.m.tx_race_late);
    }
    if (S.m.p.tx_hold_on) {
        slog("tx-hold %s: %lu TX pass(es) held, %s", S.m.p.tx_hold_never ? "never" : "us",
             S.m.tx_holds, S.m.tx_hold_held ? "one still held" : "none still held");
    }
    if (S.m.p.tx_noirq) {
        slog("tx-noirq: %lu TxOK(s) suppressed", S.m.tx_noirqs);
    }
    if (S.m.p.zc_check) {
        slog("zc-check: %lu TX frame(s) from an rx slot, %lu from non-rx buffers, %lu while armed"
             "%s", S.m.zc_from_rx, S.m.zc_from_other, S.m.zc_armed, "");
        if (S.m.p.zc_ro) {
            slog("zc-check ro: %lu read-only, %lu writable", S.m.zc_ro, S.m.zc_writable);
        }
    }
    for (unsigned i = 0; i < S.m.p.irq_at_n; i++) {
        slog("irq-at %c0x%02x:%u:0x%04x: %lu matching access(es), fired %lu",
             "rwp"[S.m.p.irq_at[i].wr], S.m.p.irq_at[i].off, S.m.p.irq_at[i].n,
             S.m.p.irq_at[i].bits, S.m.irq_at_seen[i], S.m.irq_at_fired[i]);
    }
    if (S.m.p.rx_slot_check) {
        slog("rx-slot-check: %lu descriptor(s) checked, M1 %lu, M6 %lu", S.m.slot_frames,
             S.m.slot_m1, S.m.slot_m6);
    }
    if (S.m.p.rdu_relatch) {
        slog("rdu-relatch: %lu re-latch(es), %lu with RxOverflow in IntrMask", S.m.rdu_relatched,
             S.m.rdu_unmasked);
    }
    if (S.m.unmask_latched != 0) {
        slog("unmask-latched: %lu unmask(s) with a status bit already pending (edge off: no message)",
             S.m.unmask_latched);
    }
    slog("summary irqs=%lu refusals=%lu link=%d tx=%lu rx=%lu/%lu exit=%d", S.m.irqs,
         S.m.refusals, S.m.phy.link, S.tx_frames, S.rx_taken + S.m.race_taken, S.rx_frames, code);
    exit(code);
}

int
main(int argc, char **argv)
{
    static const struct option opts[] = {
        { "socket", required_argument, NULL, 's' },
        { "strict", no_argument, NULL, 'S' },
        { "verbose", no_argument, NULL, 'v' },
        { "mac", required_argument, NULL, 'm' },
        { "irq-unmask-edge", required_argument, NULL, 'e' },
        { "an-delay-ms", required_argument, NULL, 'a' },
        { "flag-busy-reads", required_argument, NULL, 'b' },
        { "no-partner", no_argument, NULL, 'n' },
        { "no-io-bar", no_argument, NULL, 'i' },
        { "net", required_argument, NULL, 'N' },
        { "tx-sync", no_argument, NULL, 'T' },
        { "rx-rewrite", required_argument, NULL, 'R' },
        { "txpoll-drop-busy", required_argument, NULL, 'D' },
        { "intx-only", no_argument, NULL, 'I' },
        { "coalesce", required_argument, NULL, 'C' },
        { "rx-race", required_argument, NULL, 'X' },
        { "rx-slot-check", no_argument, NULL, 'K' },
        { "tx-race", required_argument, NULL, 'Y' },
        { "tx-hold", required_argument, NULL, 'H' },
        { "tx-noirq", no_argument, NULL, 'Q' },
        { "irq-at", required_argument, NULL, 'A' },
        { "zc-check", optional_argument, NULL, 'Z' },
        { "rdu-relatch", no_argument, NULL, 'U' },
        { NULL, 0, NULL, 0 }
    };
    struct rtl_props p = {
        .mac = { 0x02, 0x00, 0x00, 0x81, 0x68, 0x00 },  /* decision D3 */
        .an_delay_ms = 50,
        .partner = 1,
    };
    const char *sock = NULL;
    int opt, attached = 0, ret;

    S.io_bar = 1;
    S.net_fd = -1;
    while ((opt = getopt_long(argc, argv, "", opts, NULL)) != -1) {
        switch (opt) {
        case 's': sock = optarg; break;
        case 'S': p.strict = 1; break;
        case 'v': S.verbose = p.verbose = 1; break;
        case 'm':
            if (parse_mac(optarg, p.mac) != 0) {
                fprintf(stderr, "rtldev: bad --mac '%s'\n", optarg);
                return 2;
            }
            break;
        case 'e':
            if (strcmp(optarg, "on") != 0 && strcmp(optarg, "off") != 0) {
                usage();
                return 2;
            }
            p.irq_unmask_edge = strcmp(optarg, "on") == 0;
            break;
        case 'a': p.an_delay_ms = (unsigned)num(optarg); break;
        case 'b': p.flag_busy_reads = (unsigned)num(optarg); break;
        case 'n': p.partner = 0; break;
        case 'i': S.io_bar = 0; break;
        case 'N': S.net_path = optarg; break;
        case 'T': p.tx_sync = 1; break;
        case 'I': S.intx_only = 1; break;
        case 'K': p.rx_slot_check = 1; break;
        case 'Y': {
            unsigned a = 0, b = 0;
            char tail, arg[64];
            int k;
            size_t L = strlen(optarg);

            snprintf(arg, sizeof(arg), "%s", optarg);
            if (L > 4 && L < sizeof(arg) && strcmp(arg + L - 4, ":pre") == 0) {
                arg[L - 4] = '\0';
                p.tx_race_pre = 1;
            }
            k = sscanf(arg, "%u:%u%c", &a, &b, &tail);
            if ((k != 1 && k != 2) || a == 0 || a > 1000000 || b > 10000000) {
                fprintf(stderr, "rtldev: bad --tx-race '%s'\n", optarg);
                return 2;
            }
            p.tx_race_every = a;
            p.tx_race_us = b;
            break;
        }
        case 'H':
            p.tx_hold_on = 1;
            if (strcmp(optarg, "never") == 0) {
                p.tx_hold_never = 1;
            } else {
                p.tx_hold_us = (unsigned)num(optarg);
                if (p.tx_hold_us == 0 || p.tx_hold_us > 100000000) {
                    fprintf(stderr, "rtldev: bad --tx-hold '%s' (1..100000000 us or never)\n",
                            optarg);
                    return 2;
                }
            }
            break;
        case 'Q': p.tx_noirq = 1; break;
        case 'U': p.rdu_relatch = 1; break;
        case 'Z':
            p.zc_check = 1;
            if (optarg != NULL && strcmp(optarg, "ro") == 0) {
                p.zc_ro = 1;
            } else if (optarg != NULL) {
                fprintf(stderr, "rtldev: bad --zc-check '%s' (none or =ro)\n", optarg);
                return 2;
            }
            break;
        case 'A': {
            unsigned o = 0, n = 0, b = 0;
            char tail;

            if (p.irq_at_n == 4 || (optarg[0] != 'r' && optarg[0] != 'w' && optarg[0] != 'p') ||
                sscanf(optarg + 1, "%i:%i:%i%c", (int *)&o, (int *)&n, (int *)&b, &tail) != 3 ||
                o > 255 || n == 0 || b == 0 || b > 0xffff) {
                fprintf(stderr, "rtldev: bad --irq-at '%s' ({r|w|p}OFF:N:BITS, at most 4)\n",
                        optarg);
                return 2;
            }
            p.irq_at[p.irq_at_n].wr = optarg[0] == 'w' ? 1 : optarg[0] == 'p' ? 2 : 0;
            p.irq_at[p.irq_at_n].off = o;
            p.irq_at[p.irq_at_n].n = n;
            p.irq_at[p.irq_at_n].bits = (uint16_t)b;
            p.irq_at_n++;
            break;
        }
        case 'C':
        case 'X': {
            unsigned a = 0, b = 0;
            char tail, arg[64];
            int k, pre = 0;
            size_t L = strlen(optarg);

            snprintf(arg, sizeof(arg), "%s", optarg);
            if (opt == 'X' && L > 4 && L < sizeof(arg) && strcmp(arg + L - 4, ":pre") == 0) {
                arg[L - 4] = '\0';
                pre = 1;
            }
            k = sscanf(arg, "%u:%u%c", &a, &b, &tail);
            if (opt == 'X') {
                p.race_pre = pre;
            }
            if ((k != 1 && k != 2) || a == 0 || a > 1000000 || b > 10000000) {
                fprintf(stderr, "rtldev: bad --%s '%s'\n", opt == 'C' ? "coalesce" : "rx-race",
                        optarg);
                return 2;
            }
            if (opt == 'C') {
                p.co_frames = a;
                p.co_us = b;
            } else {
                p.race_every = a;
                p.race_us = b;
            }
            break;
        }
        case 'D':
            p.txpoll_drop_us = (unsigned)num(optarg);
            if (p.txpoll_drop_us == 0 || p.txpoll_drop_us > 10000000) {
                fprintf(stderr, "rtldev: bad --txpoll-drop-busy '%s' (1..10000000 us)\n", optarg);
                return 2;
            }
            break;
        case 'R': {
            unsigned o, v, us = 0;
            char tail[8] = "";
            int k = sscanf(optarg, "%i:%i:%7s", (int *)&o, (int *)&v, tail);

            if (k == 3 && strcmp(tail, "arm") == 0) {
                p.rx_rw_arm = 1;
            } else if (k == 3) {
                us = (unsigned)num(tail);
            }
            if (k < 2 || o > 16383 || v > 255) {
                fprintf(stderr, "rtldev: bad --rx-rewrite '%s'\n", optarg);
                return 2;
            }
            p.rx_rw_on = 1;
            p.rx_rw_off = o;
            p.rx_rw_val = (uint8_t)v;
            p.rx_rw_us = us;
            break;
        }
        default: usage(); return 2;
        }
    }
    if (sock == NULL) {
        usage();
        return 2;
    }
    signal(SIGPIPE, SIG_IGN);
    if (S.net_path != NULL) {
        p.partner = 0;      /* until the stream connects */
    }
    rtl_init(&S.m, &p, &OPS, NULL);
    S.m.now_ns = now_ns();
    rtl_reset(&S.m);

    unlink(sock);
    S.ctx = vfu_create_ctx(VFU_TRANS_SOCK, sock, LIBVFIO_USER_FLAG_ATTACH_NB, NULL,
                           VFU_DEV_TYPE_PCI);
    if (S.ctx == NULL) {
        slog("vfu_create_ctx(%s): %s", sock, strerror(errno));
        return 1;
    }
    vfu_setup_log(S.ctx, vfu_log_cb, S.verbose ? LOG_DEBUG : LOG_ERR);
    if (vfu_pci_init(S.ctx, VFU_PCI_TYPE_EXPRESS, PCI_HEADER_TYPE_NORMAL, 0) ||
        (S.io_bar && vfu_setup_region(S.ctx, VFU_PCI_DEV_BAR0_REGION_IDX, BAR0_SIZE, bar0_cb,
                                      VFU_REGION_FLAG_RW, NULL, 0, -1, 0)) ||
        vfu_setup_region(S.ctx, VFU_PCI_DEV_BAR2_REGION_IDX, BAR2_SIZE, bar2_cb,
                         VFU_REGION_FLAG_RW | VFU_REGION_FLAG_MEM, NULL, 0, -1, 0) ||
        vfu_setup_region(S.ctx, VFU_PCI_DEV_BAR4_REGION_IDX, BAR4_SIZE, bar4_cb,
                         VFU_REGION_FLAG_RW | VFU_REGION_FLAG_MEM, NULL, 0, -1, 0) ||
        vfu_setup_region(S.ctx, VFU_PCI_DEV_CFG_REGION_IDX, CFG_SPACE_SIZE, cfg_cb,
                         VFU_REGION_FLAG_RW, NULL, 0, -1, 0) ||
        vfu_setup_device_nr_irqs(S.ctx, VFU_DEV_INTX_IRQ, 1) ||
        (!S.intx_only && (vfu_setup_device_nr_irqs(S.ctx, VFU_DEV_MSI_IRQ, 1) ||
                          vfu_setup_device_nr_irqs(S.ctx, VFU_DEV_MSIX_IRQ, 4))) ||
        vfu_setup_device_dma(S.ctx, dma_reg_cb, dma_unreg_cb) ||
        rtl_dma_regions(S.ctx, RTL_DMA_REGIONS) ||
        vfu_setup_device_reset_cb(S.ctx, reset_cb) ||
        vfu_realize_ctx(S.ctx)) {
        slog("libvfio-user setup: %s", strerror(errno));
        return 1;
    }
    cfg_fill(1);
    if (!S.io_bar) {
        memset((uint8_t *)vfu_pci_get_config_space(S.ctx) + 0x10, 0, 4);
    }
    slog("listening on %s (10ec:8168 rev 15, XID 541, mac %02x:%02x:%02x:%02x:%02x:%02x, "
         "strict=%d, unmask-edge=%s, partner=%d, net=%s, irq=%s)", sock, p.mac[0], p.mac[1], p.mac[2],
         p.mac[3], p.mac[4], p.mac[5], p.strict, p.irq_unmask_edge ? "on" : "off", p.partner,
         S.net_path != NULL ? S.net_path : "none", S.intx_only ? "intx-only" : "intx/msi/msix");

    if (optind < argc) {
        S.child = fork();
        if (S.child < 0) {
            slog("fork: %s", strerror(errno));
            return 1;
        }
        if (S.child == 0) {
            execvp(argv[optind], argv + optind);
            fprintf(stderr, "rtldev: exec %s: %s\n", argv[optind], strerror(errno));
            _exit(127);
        }
        slog("started pid %d: %s", (int)S.child, argv[optind]);
    }

    for (;;) {
        struct pollfd fds[2];
        int nfds = 0, status, timeout = attached ? 100 : 10, net_i = -1;
        uint64_t t = now_ns(), dl = rtl_deadline(&S.m);

        if (!attached) {
            if (vfu_attach_ctx(S.ctx) == 0) {
                attached = 1;
                slog("client attached");
            } else if (errno != EAGAIN && errno != EWOULDBLOCK) {
                slog("vfu_attach_ctx: %s", strerror(errno));
                finish(1);
            }
        }
        if (attached) {
            fds[nfds].fd = vfu_get_poll_fd(S.ctx);
            fds[nfds].events = POLLIN;
            nfds++;
        }
        net_try_connect();
        if (S.net_fd >= 0) {
            net_i = nfds;
            fds[nfds].fd = S.net_fd;
            fds[nfds].events = POLLIN;
            nfds++;
        } else if (S.net_path != NULL && timeout > 100) {
            timeout = 100;
        }
        if (dl != 0) {
            uint64_t ms = dl > t ? (dl - t + 999999) / 1000000 : 0;

            if (ms < (uint64_t)timeout) {
                timeout = (int)ms;
            }
        }
        ret = poll(fds, (nfds_t)nfds, timeout);
        if (ret < 0 && errno != EINTR) {
            slog("poll: %s", strerror(errno));
            finish(1);
        }
        /* The time before the region accesses: a TxPoll under
         * --txpoll-drop-busy compares it with the end of the busy time. */
        rtl_tick(&S.m, now_ns());
        if (attached && (fds[0].revents & (POLLIN | POLLHUP | POLLERR))) {
            if (vfu_run_ctx(S.ctx) < 0 && errno != EAGAIN && errno != EWOULDBLOCK &&
                errno != EINTR) {
                if (errno == ENOTCONN || errno == ESHUTDOWN) {
                    slog("client detached");
                    attached = 0;
                    S.m.now_ns = now_ns();
                    rtl_reset(&S.m);
                    if (S.child <= 0) {
                        finish(0);
                    }
                } else {
                    slog("vfu_run_ctx: %s", strerror(errno));
                    finish(1);
                }
            }
        }
        /* Work the register writes left for later (TX after a TxPoll, a
         * counter command), outside any region access: its DMA may need
         * messages to QEMU. Then frames from the hub. */
        rtl_run(&S.m);
        if (net_i >= 0 && S.net_fd >= 0 && (fds[net_i].revents & (POLLIN | POLLHUP | POLLERR))) {
            net_read();
        }
        rtl_tick(&S.m, now_ns());
        if (S.m.fatal[0] != '\0') {
            slog("strict violation, stopping: %s", S.m.fatal);
            stop_child();
            finish(RTL_STRICT_EXIT);
        }
        if (S.child > 0 && waitpid(S.child, &status, WNOHANG) == S.child) {
            int code = WIFEXITED(status) ? WEXITSTATUS(status) : 128 + WTERMSIG(status);

            slog("pid %d exited with %d", (int)S.child, code);
            finish(code);
        }
    }
}
