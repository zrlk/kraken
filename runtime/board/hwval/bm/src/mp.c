/*
 * Bare-metal kit: the other CPUs through EFI_MP_SERVICES_PROTOCOL.
 *
 * mp_launch starts every enabled AP once, non-blocking (StartupAllAPs with a
 * WaitEvent), in ap_main: each AP takes a slot (1, 2, ...) and spins on a
 * job word until mp_stop. Jobs are plain C functions on WB memory; they call
 * no firmware service (the PI MP services rule for AP procedures). The BSP is
 * slot 0 and runs its part of a job itself in mp_run.
 */
#include "bm.h"

struct mp_info MP;
static EFI_MP_SERVICES_PROTOCOL *mps;
static EFI_EVENT done_ev;
volatile u32 mp_nslots = 1;
volatile u32 mp_slot_apic[BM_MAXCPU];

static volatile u32 ticket, arrived, frozen, quit, left;
static volatile u64 job_gen;
static bm_job job_fn;
static void *job_arg;
static volatile u64 job_mask;
static volatile u32 job_done;

int mp_init(void)
{
    EFI_GUID g = EFI_MP_SERVICES_PROTOCOL_GUID;
    UINTN total = 0, enabled = 0;
    memset(&MP, 0, sizeof MP);
    if (EFI_ERROR(BS->LocateProtocol(&g, NULL, (void **)&mps)) || !mps) return 0;
    MP.present = 1;
    MP.status_get = mps->GetNumberOfProcessors(mps, &total, &enabled);
    if (EFI_ERROR(MP.status_get)) return 0;
    MP.total = total;
    MP.enabled = enabled;
    for (UINTN i = 0; i < total && i < BM_MAXCPU; i++) {
        EFI_PROCESSOR_INFORMATION pi;
        memset(&pi, 0, sizeof pi);
        if (EFI_ERROR(mps->GetProcessorInfo(mps, i, &pi))) continue;
        MP.proc[i].proc_id = pi.ProcessorId;
        MP.proc[i].flags = pi.StatusFlag;
        MP.proc[i].pkg = pi.Location.Package;
        MP.proc[i].core = pi.Location.Core;
        MP.proc[i].thread = pi.Location.Thread;
    }
    return 1;
}

static void EFIAPI ap_main(void *unused)
{
    (void)unused;
    u32 slot = __atomic_add_fetch(&ticket, 1, __ATOMIC_ACQ_REL);
    if (slot >= BM_MAXCPU || __atomic_load_n(&frozen, __ATOMIC_ACQUIRE)) return;
    mp_slot_apic[slot] = cpu_apic_id();
    __atomic_add_fetch(&arrived, 1, __ATOMIC_ACQ_REL);
    u64 seen = 0;
    for (;;) {
        u64 g;
        while ((g = __atomic_load_n(&job_gen, __ATOMIC_ACQUIRE)) == seen) {
            if (__atomic_load_n(&quit, __ATOMIC_ACQUIRE)) goto out;
            cpu_relax();
        }
        seen = g;
        if (job_mask >> slot & 1) job_fn((int)slot, job_arg);
        __atomic_add_fetch(&job_done, 1, __ATOMIC_ACQ_REL);
    }
out:
    __atomic_add_fetch(&left, 1, __ATOMIC_ACQ_REL);
}

int mp_launch(void)
{
    mp_slot_apic[0] = cpu_apic_id();
    mp_nslots = 1;
    if (!MP.present || MP.enabled < 2) return 0;
    if (EFI_ERROR(BS->CreateEvent(0, 0, NULL, NULL, &done_ev))) return 0;
    MP.status_start = mps->StartupAllAPs(mps, ap_main, FALSE, done_ev, 0, NULL, NULL);
    if (EFI_ERROR(MP.status_start)) {
        BS->CloseEvent(done_ev);
        done_ev = NULL;
        return 0;
    }
    MP.nonblocking = 1;
    /* Up to 5 s for every AP to arrive; latecomers then return at once. */
    for (int ms = 0; ms < 5000 && arrived < MP.enabled - 1; ms++) BS->Stall(1000);
    __atomic_store_n(&frozen, 1, __ATOMIC_RELEASE);
    /* An AP may have taken a ticket and be between the frozen check and its count. */
    BS->Stall(1000);
    mp_nslots = 1 + __atomic_load_n(&arrived, __ATOMIC_ACQUIRE);
    return (int)mp_nslots;
}

void mp_run(bm_job f, void *arg, u64 slot_mask) { mp_run_until(f, arg, slot_mask, ~0ULL); }

int mp_run_until(bm_job f, void *arg, u64 slot_mask, u64 tsc_deadline)
{
    u32 aps = mp_nslots - 1;
    job_fn = f;
    job_arg = arg;
    job_mask = slot_mask;
    __atomic_store_n(&job_done, 0, __ATOMIC_RELEASE);
    __atomic_add_fetch(&job_gen, 1, __ATOMIC_ACQ_REL);
    if (slot_mask & 1) f(0, arg);
    while (__atomic_load_n(&job_done, __ATOMIC_ACQUIRE) < aps) {
        if (rdtsc() > tsc_deadline) return 0;
        cpu_relax();
    }
    return 1;
}

void mp_stop(void)
{
    if (!MP.nonblocking) return;
    __atomic_store_n(&quit, 1, __ATOMIC_RELEASE);
    /* Up to 2 s; an AP that is stuck (the harness's watchdog) is left to the
       firmware, and the event is not waited for. */
    for (int ms = 0; ms < 2000; ms++) {
        if (__atomic_load_n(&left, __ATOMIC_ACQUIRE) >= __atomic_load_n(&arrived, __ATOMIC_ACQUIRE)) break;
        BS->Stall(1000);
    }
    if (__atomic_load_n(&left, __ATOMIC_ACQUIRE) < __atomic_load_n(&arrived, __ATOMIC_ACQUIRE)) {
        MP.stuck = 1;
        return;
    }
    UINTN idx;
    BS->WaitForEvent(1, &done_ev, &idx);
    BS->CloseEvent(done_ev);
    MP.nonblocking = 0;
}
