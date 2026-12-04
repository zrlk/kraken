/****************************************************************************/
/*                           the diy toolsuite                              */
/*                                                                          */
/* Jade Alglave, University College London, UK.                             */
/* Luc Maranget, INRIA Paris-Rocquencourt, France.                          */
/*                                                                          */
/* This C source is a product of litmus7 and includes source that is        */
/* governed by the CeCILL-B license.                                        */
/****************************************************************************/
/* Parameters */
#define SIZE_OF_TEST 5000
#define NUMBER_OF_RUN 200
#define AVAIL 0
#define STRIDE 1
#define MAX_LOOP 0
#define N 2
#define AFF_INCR (1)
/* Includes */
#ifdef __ARM_NEON
#include <arm_neon.h>
#define cast(v)			\
({					\
    typeof(v) __in = (v);		\
    int32x4_t __out;			\
    asm("" : "=w"(__out) : "0"(__in));	\
     __out;				\
})
#endif /* __ARM_NEON */
#ifdef __ARM_FEATURE_SVE
#include <arm_sve.h>
#endif /* __ARM_FEATURE_SVE */
#ifdef __ARM_FEATURE_SME
#include <arm_sme.h>
#endif
#include <stdio.h>
#include <stdlib.h>
#include <unistd.h>
#include <errno.h>
#include <assert.h>
#include <time.h>
#include <limits.h>
#include <string.h>
#include "utils.h"
#include "outs.h"
#include "affinity.h"

/* 128 bit types */
typedef __int128 int128_t;
typedef unsigned __int128 uint128_t;

/* params */
typedef struct {
  int verbose;
  int size_of_test,max_run;
  int stride;
  aff_mode_t aff_mode;
  int ncpus, ncpus_used;
  int do_shuffle;
  int do_change;
} param_t;

typedef uint32_t ins_t; /* Type of instructions */

/***************************/
/* Get instruction opcodes */
/***************************/

static ins_t getnop(void) {
  ins_t *x1;
  ins_t r;
  asm __volatile__ (
    "adr %[x1],0f\n\t"
    "ldr %w[x2],[%[x1]]\n\t"
    "b 1f\n"
    "0:\n\t"
    "nop\n"
    "1:\n"
    :[x1] "=&r" (x1),[x2] "=&r" (r)
    :
    : "cc", "memory"
);
  return r;
}


static ins_t nop;


/* Full memory barrier */
inline static void mbar(void) {
  asm __volatile__ ("dsb sy" ::: "memory");
}

/* Barriers macros */
inline static void barrier_wait(unsigned int id, unsigned int k, int volatile *b) {
  if ((k % N) == id) {
    *b = 1 ;
    mbar();
  } else {
    while (*b == 0) ;
  }
}

/**********************/
/* Context definition */
/**********************/

typedef uint64_t n_t[2];
typedef uint64_t d_t[2];

typedef struct {
/* Shared variables */
  uint64_t* *top;
  n_t* *n;
  d_t* *d;
  d_t *malloc_mem_d;
  d_t *mem_d;
  n_t *malloc_mem_n;
  n_t *mem_n;
  uint64_t *mem_top;
  int *_idx;
/* Final content of observed  registers */
  int* *out_1_x5;
  int *out_1_x6;
/* Check data */
  pb_t *fst_barrier;
  po_t *s_or;
  uint64_t* cpy_top[N] ;
/* Barrier for litmus loop */
  int volatile *barrier;
/* Instance seed */
  st_t seed;
/* Parameters */
  param_t *_p;
} ctx_t;

inline static int final_cond(int* _out_1_x5,int _out_1_x6,void *n) {
  return (_out_1_x5 == n) && (_out_1_x6 == 0);
}

inline static int final_ok(int cond) {
  return cond;
}

static int idx_addr(ctx_t *_a,int _i,void *v_addr) {
  if (v_addr == NULL) { return 0;}
  else if (v_addr == (void *)_a->top[_i]) return 1;
  else if (v_addr == (void *)_a->n[_i]) return 2;
  else if (v_addr == (void *)_a->d[_i]) return 3;
  else { fatal("TreiberPop+casl+ldapr-addr-casal, ???"); return -1;}
}

static char *pretty_addr[4] = {"0","top","n","d",};

/**********************/
/* Outcome collection */
/**********************/
#define NOUTS 3
typedef intmax_t outcome_t[NOUTS];

static const int out_1_x5_f = 0 ;
static const int out_1_x6_f = 1 ;
static const int top_f = 2 ;


typedef struct hist_t {
  outs_t *outcomes ;
  count_t n_pos,n_neg ;
} hist_t ;

static hist_t *alloc_hist(void) {
  hist_t *p = malloc_check(sizeof(*p)) ;
  p->outcomes = NULL ;
  p->n_pos = p->n_neg = 0 ;
  return p ;
}

static void free_hist(hist_t *h) {
  free_outs(h->outcomes) ;
  free(h) ;
}

static void add_outcome(hist_t *h, count_t v, outcome_t o, int show) {
  h->outcomes = add_outcome_outs(h->outcomes,o,NOUTS,v,show) ;
}

static void merge_hists(hist_t *h0, hist_t *h1) {
  h0->n_pos += h1->n_pos ;
  h0->n_neg += h1->n_neg ;
  h0->outcomes = merge_outs(h0->outcomes,h1->outcomes,NOUTS) ;
}


static void do_dump_outcome(FILE *fhist, intmax_t *o, count_t c, int show) {
  fprintf(fhist,"%-6"PCTR"%c>1:X5=%s; 1:X6=%d; [top]=%"PRIu64";\n",c,show ? '*' : ':',pretty_addr[o[out_1_x5_f]],(int)o[out_1_x6_f],(uint64_t)o[top_f]);
}

static void just_dump_outcomes(FILE *fhist, hist_t *h) {
  outcome_t buff ;
  dump_outs(fhist,do_dump_outcome,h->outcomes,buff,NOUTS) ;
}

/**************************************/
/* Prefetch (and check) global values */
/**************************************/

static void check_globals(ctx_t *_a) {
  uint64_t *mem_top = _a->mem_top;
  n_t *mem_n = _a->mem_n;
  d_t *mem_d = _a->mem_d;
  for (int _i = _a->_p->size_of_test-1 ; _i >= 0 ; _i--) {
    if (rand_bit(&(_a->seed)) && mem_top[_i] != _a->d[_i]) fatal("TreiberPop+casl+ldapr-addr-casal, check_globals failed");
    n_t n_values = {0,0,};
    for (int _j = 0 ; _j < 2 ; _j++) {
      if (rand_bit(&(_a->seed)) && (mem_n[_i])[_j] != n_values[_j]) fatal("TreiberPop+casl+ldapr-addr-casal, check_globals failed");
    }
    d_t d_values = {0,0,};
    for (int _j = 0 ; _j < 2 ; _j++) {
      if (rand_bit(&(_a->seed)) && (mem_d[_i])[_j] != d_values[_j]) fatal("TreiberPop+casl+ldapr-addr-casal, check_globals failed");
    }
  }
  pb_wait(_a->fst_barrier);
}


static void stabilize_globals(int _id, ctx_t *_a) {
  int size_of_test = _a->_p->size_of_test;

  uint64_t* *top = _a->top;
  uint64_t **cpy_top = _a->cpy_top;

  pb_wait(_a->fst_barrier);
  for ( ; ; ) {
    for (int _i = size_of_test-1 ; _i >= 0 ; _i--) {
      cpy_top[_id][_i] = *(top[_i]);
    }
    po_reinit(_a->s_or);
    int _found;
    int _nxt_id = (_id+1) % N;
    _found = 0;
    for (int _i = size_of_test-1 ; _i >= 0 && !_found ; _i--) {
      if (cpy_top[_id][_i] != cpy_top[_nxt_id][_i]) { _found = 1; }
    }
    if (_found) { log_error("%i: Stabilizing final state!\n",_id); }
    if (!po_wait(_a->s_or,_found)) return ;
  }
}

/***************/
/* Litmus code */
/***************/

typedef struct {
  int th_id; /* I am running on this thread */
  int *cpu; /* On this cpu */
  ctx_t *_a;   /* In this context */
} parg_t;

static void *P0(void *_vb) {
  mbar();
  parg_t *_b = (parg_t *)_vb;
  ctx_t *_a = _b->_a;
  int _ecpu = _b->cpu[_b->th_id];
  write_one_affinity(_ecpu);
  check_globals(_a);
  int _th_id = _b->th_id;
  int volatile *barrier = _a->barrier;
  int _size_of_test = _a->_p->size_of_test;
  int _stride = _a->_p->stride;
  for (int _j = _stride ; _j > 0 ; _j--) {
    for (int _i = _size_of_test-_j ; _i >= 0 ; _i -= _stride) {
      barrier_wait(_th_id,_i,&barrier[_i]);
      int* trashed_x4;
asm __volatile__ (
"\n"
"#START _litmus_P0\n"
"#_litmus_P0_0\n\t"
"str %[x4],[%[x1],#8]\n"
"#_litmus_P0_1\n\t"
"casl %[x4],%[x1],[%[x3]]\n"
"#END _litmus_P0\n"
:[x4] "=&r" (trashed_x4)
:[x1] "r" (_a->n[_i]),[x3] "r" (_a->top[_i]),"[x4]" (_a->d[_i])
:"cc","memory"
);
    }
  }
  stabilize_globals(0,_a);
  mbar();
  return NULL;
}

static void *P1(void *_vb) {
  mbar();
  parg_t *_b = (parg_t *)_vb;
  ctx_t *_a = _b->_a;
  int _ecpu = _b->cpu[_b->th_id];
  write_one_affinity(_ecpu);
  check_globals(_a);
  int _th_id = _b->th_id;
  int volatile *barrier = _a->barrier;
  int _size_of_test = _a->_p->size_of_test;
  int _stride = _a->_p->stride;
  for (int _j = _stride ; _j > 0 ; _j--) {
    for (int _i = _size_of_test-_j ; _i >= 0 ; _i -= _stride) {
      barrier_wait(_th_id,_i,&barrier[_i]);
      int trashed_x8;
asm __volatile__ (
"\n"
"#START _litmus_P1\n"
"#_litmus_P1_0\n\t"
"ldapr %[x5],[%[x3]]\n"
"#_litmus_P1_1\n\t"
"ldr %[x6],[%[x5],#8]\n"
"#_litmus_P1_2\n\t"
"mov %[x8],%[x5]\n"
"#_litmus_P1_3\n\t"
"casal %[x8],%[x6],[%[x3]]\n"
"#END _litmus_P1\n"
:[x6] "=&r" (_a->out_1_x6[_i]),[x5] "=&r" (_a->out_1_x5[_i]),[x8] "=&r" (trashed_x8)
:[x3] "r" (_a->top[_i])
:"cc","memory"
);
    }
  }
  stabilize_globals(1,_a);
  mbar();
  return NULL;
}

/*******************************************************/
/* Context allocation, freeing and reinitialization    */
/*******************************************************/

static void shuffle(ctx_t *_a) {
  int size_of_test = _a->_p->size_of_test;

  perm_ints(&(_a->seed),_a->_idx,size_of_test);
  for (int _i = size_of_test-1 ; _i >= 0 ; _i--) {
    _a->top[_i] = &(_a->mem_top[_a->_idx[_i]]);
  }
  perm_ints(&(_a->seed),_a->_idx,size_of_test);
  for (int _i = size_of_test-1 ; _i >= 0 ; _i--) {
    _a->n[_i] = &(_a->mem_n[_a->_idx[_i]]);
  }
  perm_ints(&(_a->seed),_a->_idx,size_of_test);
  for (int _i = size_of_test-1 ; _i >= 0 ; _i--) {
    _a->d[_i] = &(_a->mem_d[_a->_idx[_i]]);
  }
}

static void init_getinstrs(void) {
  nop = getnop();
}

static void init(ctx_t *_a) {
  int size_of_test = _a->_p->size_of_test;

  _a->seed = rand();
  _a->out_1_x5 = malloc_check(size_of_test*sizeof(*(_a->out_1_x5)));
  _a->out_1_x6 = malloc_check(size_of_test*sizeof(*(_a->out_1_x6)));
  _a->top = malloc_check(size_of_test*sizeof(*(_a->top)));
  _a->n = malloc_check(size_of_test*sizeof(*(_a->n)));
  _a->d = malloc_check(size_of_test*sizeof(*(_a->d)));
  _a->mem_top = malloc_check(size_of_test*sizeof(*(_a->mem_top)));
  _a->mem_n = malloc_check((size_of_test+1)*sizeof(*(_a->mem_n)));
  _a->malloc_mem_n = _a->mem_n;
  _a->mem_n = do_align(_a->mem_n,sizeof(*_a->mem_n));
  _a->mem_d = malloc_check((size_of_test+1)*sizeof(*(_a->mem_d)));
  _a->malloc_mem_d = _a->mem_d;
  _a->mem_d = do_align(_a->mem_d,sizeof(*_a->mem_d));
  if (_a->_p->do_shuffle) {
    _a->_idx = malloc_check(size_of_test*sizeof(*(_a->_idx)));
    for (int _i = size_of_test-1 ; _i >= 0 ; _i--) {
      _a->_idx[_i] = _i;
    }
  }
  for (int _i = size_of_test-1 ; _i >= 0 ; _i--) {
    _a->top[_i] = &(_a->mem_top[_i]);
    _a->n[_i] = &(_a->mem_n[_i]);
    _a->d[_i] = &(_a->mem_d[_i]);
  }
  _a->fst_barrier = pb_create(N);
  _a->s_or = po_create(N);
  for (int _p = N-1 ; _p >= 0 ; _p--) {
    _a->cpy_top[_p] = malloc_check(size_of_test*sizeof(*(_a->cpy_top[_p])));
  }
  _a->barrier = malloc_check(size_of_test*sizeof(*(_a->barrier)));
}

static void finalize(ctx_t *_a) {
  free((void *)_a->mem_top);
  free((void *)_a->malloc_mem_n);
  free((void *)_a->malloc_mem_d);
  free((void *)_a->top);
  free((void *)_a->n);
  free((void *)_a->d);
  if (_a->_p->do_shuffle) {
    free((void *)_a->_idx);
  }
  free((void *)_a->out_1_x5);
  free((void *)_a->out_1_x6);
  pb_free(_a->fst_barrier);
  po_free(_a->s_or);
  for (int _p = N-1 ; _p >= 0 ; _p--) {
    free((void *)_a->cpy_top[_p]);
  }
  free((void *)_a->barrier);
}

static void reinit(ctx_t *_a) {
  if (_a->_p->do_shuffle) shuffle(_a);
  for (int _i = _a->_p->size_of_test-1 ; _i >= 0 ; _i--) {
    *(_a->top[_i]) = _a->d[_i];
    n_t n_values = {0,0,};
    for (int _j = 0 ; _j < 2; _j++) (_a->mem_n[_i])[_j] = n_values[_j];
    d_t d_values = {0,0,};
    for (int _j = 0 ; _j < 2; _j++) (_a->mem_d[_i])[_j] = d_values[_j];
    _a->out_1_x5[_i] = NULL;
    _a->out_1_x6[_i] = -239487;
    _a->barrier[_i] = 0;
  }
}

typedef struct {
  pm_t *p_mutex;
  pb_t *p_barrier;
  param_t *_p;
  int z_id;
  int *cpus;
} zyva_t;

#define NT N

static void *zyva(void *_va) {
  zyva_t *_a = (zyva_t *) _va;
  param_t *_b = _a->_p;
  pb_wait(_a->p_barrier);
  pthread_t thread[NT];
  parg_t parg[N];
  f_t *fun[] = {&P0,&P1};
  hist_t *hist = alloc_hist();
  ctx_t ctx;
  ctx._p = _b;

  init(&ctx);
  for (int _p = N-1 ; _p >= 0 ; _p--) {
    parg[_p].th_id = _p; parg[_p]._a = &ctx;
    parg[_p].cpu = &(_a->cpus[0]);
  }

  for (int n_run = 0 ; n_run < _b->max_run ; n_run++) {
    if (_b->aff_mode == aff_random) {
      pb_wait(_a->p_barrier);
      if (_a->z_id == 0) perm_prefix_ints(&ctx.seed,_a->cpus,_b->ncpus_used,_b->ncpus);
      pb_wait(_a->p_barrier);
    } else {
    }
    if (_b->verbose>1) fprintf(stderr,"Run %i of %i\r", n_run, _b->max_run);
    reinit(&ctx);
    if (_b->do_change) perm_funs(&ctx.seed,fun,N);
    for (int _p = NT-1 ; _p >= 0 ; _p--) {
      launch(&thread[_p],fun[_p],&parg[_p]);
    }
    if (_b->do_change) perm_threads(&ctx.seed,thread,NT);
    for (int _p = NT-1 ; _p >= 0 ; _p--) {
      join(&thread[_p]);
    }
    /* Log final states */
    for (int _i = _b->size_of_test-1 ; _i >= 0 ; _i--) {
      int* _out_1_x5_i = ctx.out_1_x5[_i];
      int _out_1_x6_i = ctx.out_1_x6[_i];
      uint64_t _top_i = *(ctx.top[_i]);
      outcome_t o;
      int cond;

      for (int _p = N-1 ; _p >= 0 ; _p--) {
        if (_top_i != ctx.cpy_top[_p][_i]) fatal("TreiberPop+casl+ldapr-addr-casal, global top unstabilized") ;
      }
      cond = final_ok(final_cond(_out_1_x5_i,_out_1_x6_i,ctx.n[_i]));
      o[out_1_x5_f] = idx_addr(&ctx,_i,_out_1_x5_i);
      o[out_1_x6_f] = _out_1_x6_i;
      o[top_f] = _top_i;
      add_outcome(hist,1,o,cond);
      if (cond) { hist->n_pos++; } else { hist->n_neg++; }
    }
  }

  finalize(&ctx);
  return hist;
}

#define ENOUGH 10

static void postlude(FILE *out,cmd_t *cmd,hist_t *hist,count_t p_true,count_t p_false,tsc_t total) {
  fprintf(out,"Test TreiberPop+casl+ldapr-addr-casal Allowed\n");
  fprintf(out,"Histogram (%d states)\n",finals_outs(hist->outcomes));
  just_dump_outcomes(out,hist);
  int cond = p_true > 0;
  fprintf(out,"%s\n",cond?"Ok":"No");
  fprintf(out,"\nWitnesses\n");
  fprintf(out,"Positive: %" PCTR ", Negative: %" PCTR "\n",p_true,p_false);
  fprintf(out,"Condition %s is %svalidated\n","exists (1:X5=n /\\ 1:X6=0)",cond ? "" : "NOT ");
  fprintf(out,"Hash=62b0650329c8e8462bc2a2060a6c26c9\n");
  count_t cond_true = p_true;
  count_t cond_false = p_false;
  fprintf(out,"Observation TreiberPop+casl+ldapr-addr-casal %s %" PCTR " %" PCTR "\n",!cond_true ? "Never" : !cond_false ? "Always" : "Sometimes",cond_true,cond_false);
  fprintf(out,"Time TreiberPop+casl+ldapr-addr-casal %.2f\n",total / 1000000.0);
  fflush(out);
}

static void run(cmd_t *cmd,cpus_t *def_all_cpus,FILE *out) {
  tsc_t start = timeofday();
  init_getinstrs();
  param_t prm ;
/* Set some parameters */
  prm.verbose = cmd->verbose;
  prm.size_of_test = cmd->size_of_test;
  prm.max_run = cmd->max_run;
  prm.stride = cmd->stride > 0 ? cmd->stride : N ;
  prm.do_shuffle = cmd->shuffle;
  prm.do_change = 1;
  if (cmd->fix) prm.do_change = 0;
/* Computes number of test concurrent instances */
  int n_avail = cmd->avail > 0 ? cmd->avail : cmd->aff_cpus->sz;
  if (n_avail >  cmd->aff_cpus->sz) log_error("Warning: avail=%i, available=%i\n",n_avail, cmd->aff_cpus->sz);
  int n_exe;
  if (cmd->n_exe > 0) {
    n_exe = cmd->n_exe;
  } else {
    n_exe = n_avail < N ? 1 : n_avail / N;
  }
/* Set affinity parameters */
  cpus_t *all_cpus = cmd->aff_cpus;
  int aff_cpus_sz = cmd->aff_mode == aff_random ? max(all_cpus->sz,N*n_exe) : N*n_exe;
  int aff_cpus[aff_cpus_sz];
  prm.aff_mode = cmd->aff_mode;
  prm.ncpus = aff_cpus_sz;
  prm.ncpus_used = max(n_avail,N*n_exe);
/* Show parameters to user */
  if (prm.verbose) {
    log_error( "TreiberPop+casl+ldapr-addr-casal: n=%i, r=%i, s=%i",n_exe,prm.max_run,prm.size_of_test);
    log_error(", st=%i",prm.stride);
    log_error(", %crm",prm.do_shuffle?'+':'-');
    if (cmd->aff_mode == aff_incr) {
      log_error( ", i=%i",cmd->aff_incr);
    } else if (cmd->aff_mode == aff_random) {
      log_error(", +ra");
    } else if (cmd->aff_mode == aff_custom) {
      log_error(", +ca");
    } else if (cmd->aff_mode == aff_scan) {
      log_error(", +sa");
    }
    log_error(", p='");
    cpus_dump(stderr,cmd->aff_cpus);
    log_error("'");
    log_error("\n");
  }
  if (cmd->aff_mode == aff_random) {
    for (int k = 0 ; k < aff_cpus_sz ; k++) {
      aff_cpus[k] = all_cpus->cpu[k % all_cpus->sz];
    }
  }
  hist_t *hist = NULL;
  int n_th = n_exe-1;
  pthread_t th[n_th];
  zyva_t zarg[n_exe];
  pm_t *p_mutex = pm_create();
  pb_t *p_barrier = pb_create(n_exe);
  int next_cpu = 0;
  int delta = cmd->aff_incr;
  if (delta <= 0) {
    for (int k=0 ; k < all_cpus->sz ; k++) all_cpus->cpu[k] = -1;
    delta = 1;
  } else {
    delta %= all_cpus->sz;
  }
  int start_scan=0, max_start=gcd(delta,all_cpus->sz);
  int *aff_p = aff_cpus;
  for (int k=0 ; k < n_exe ; k++) {
    zyva_t *p = &zarg[k];
    p->_p = &prm;
    p->p_mutex = p_mutex; p->p_barrier = p_barrier;
    p->z_id = k;
    p->cpus = aff_p;
    if (cmd->aff_mode != aff_incr) {
      aff_p += N;
    } else {
      for (int i=0 ; i < N ; i++) {
        *aff_p = all_cpus->cpu[next_cpu]; aff_p++;
        next_cpu += delta; next_cpu %= all_cpus->sz;
        if (next_cpu == start_scan) {
          start_scan++ ; start_scan %= max_start;
          next_cpu = start_scan;
        }
      }
    }
    if (k < n_th) {
      launch(&th[k],zyva,p);
    } else {
      hist = (hist_t *)zyva(p);
    }
  }

  count_t n_outs = prm.size_of_test; n_outs *= prm.max_run;
  for (int k=0 ; k < n_th ; k++) {
    hist_t *hk = (hist_t *)join(&th[k]);
    if (sum_outs(hk->outcomes) != n_outs || hk->n_pos + hk->n_neg != n_outs) {
      fatal("TreiberPop+casl+ldapr-addr-casal, sum_hist");
    }
    merge_hists(hist,hk);
    free_hist(hk);
  }
  cpus_free(all_cpus);
  tsc_t total = timeofday() - start;
  pm_free(p_mutex);
  pb_free(p_barrier);

  n_outs *= n_exe ;
  if (sum_outs(hist->outcomes) != n_outs || hist->n_pos + hist->n_neg != n_outs) {
    fatal("TreiberPop+casl+ldapr-addr-casal, sum_hist") ;
  }
  count_t p_true = hist->n_pos, p_false = hist->n_neg;
  postlude(out,cmd,hist,p_true,p_false,total);
  free_hist(hist);
}


int main(int argc, char **argv) {
  cpus_t *def_all_cpus = read_affinity();
  if (def_all_cpus->sz < N) {
    cpus_free(def_all_cpus);
    return EXIT_SUCCESS;
  }
  cmd_t def = { 0, NUMBER_OF_RUN, SIZE_OF_TEST, STRIDE, AVAIL, 0, 0, aff_incr, 0, 0, AFF_INCR, def_all_cpus, NULL, 1, MAX_LOOP, NULL, NULL, -1, -1, -1, 0, 0};
  cmd_t cmd = def;
  parse_cmd(argc,argv,&def,&cmd);
  run(&cmd,def_all_cpus,stdout);
  if (def_all_cpus != cmd.aff_cpus) cpus_free(def_all_cpus);
  return EXIT_SUCCESS;
}
