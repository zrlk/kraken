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
#define N 3
#define AFF_INCR (1)
#define DELTA_TB 2048
/* Includes */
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

/* params */
typedef struct {
  int verbose;
  int size_of_test,max_run;
  int stride;
  aff_mode_t aff_mode;
  int ncpus, ncpus_used;
  int do_shuffle;
  int do_change;
  int *delays;
} param_t;


/* Read timebase */
typedef uint64_t tb_t ;
#define PTB PRIu64
inline static tb_t read_timebase(void) {
  uint32_t a,d; ;
  asm __volatile__ ("rdtsc" : "=a" (a), "=d" (d)) ;
  return ((tb_t)a) | (((tb_t)d)<<32);
}

/* Full memory barrier */
inline static void mbar(void) {
  asm __volatile__ ("mfence" ::: "memory");
}


typedef struct {
  volatile int c,sense ;
  int n ;
} sense_t ;


static void barrier_init(sense_t *p, int n) {
  p->n = p->c = n ;
  p->sense = 0 ;
}

static void barrier_wait(sense_t *p) {
  int sense = p->sense ;
  int r1 ;
  asm __volatile__ (
    "movl $-1,%[eax]\n\t"
    "lock xaddl %[eax],%[c]\n\t"
    "subl $1,%[eax]\n\t"
    "je 0f\n"
    "1:\n\t"
    "cmpl %[ms],%[s]\n\t"
    "je 1b\n\t"
    "jmp 2f\n"
    "0:\n\t"
    "movl %[np],%[eax]\n\t"
    "movl %[eax],%[c]\n\t"
    "xorl %[eax],%[eax]\n\t"
    "testl %[ms],%[ms]\n\t"
    "sete %%al\n\t"
    "movl %[eax],%[s]\n\t"
    "mfence\n"
    "2:\n\t"
    : [eax] "=&a" (r1)
    : [ms] "r" (sense), [s] "m" (p->sense), [c] "m" (p->c), [np] "m" (p->n)
    : "memory") ;
}
/**********************/
/* Context definition */
/**********************/


typedef struct {
/* Shared variables */
  int* *y;
  int* *x;
  int *mem_x;
  int *mem_y;
  int *_idx;
/* Final content of observed  registers */
  int *out_1_rax;
  int *out_2_rax;
  int *out_2_rbx;
/* Check data */
  pb_t *fst_barrier;
  po_t *s_or;
  int* cpy_x[N] ;
/* Barrier for litmus loop */
  sense_t barrier;
  tb_t volatile next_tb;
/* Instance seed */
  st_t seed;
/* Parameters */
  param_t *_p;
} ctx_t;

inline static int final_cond(int _out_1_rax,int _out_2_rax,int _out_2_rbx,int _x) {
  switch (_out_1_rax) {
  case 1:
    switch (_out_2_rax) {
    case 1:
      switch (_out_2_rbx) {
      case 0:
        switch (_x) {
        case 2:
          return 1;
        default:
          return 0;
        }
      default:
        return 0;
      }
    default:
      return 0;
    }
  default:
    return 0;
  }
}

inline static int final_ok(int cond) {
  return cond;
}

/**********************/
/* Outcome collection */
/**********************/
#define NOUTS 4
typedef intmax_t outcome_t[NOUTS];

static const int out_1_rax_f = 0 ;
static const int out_2_rax_f = 1 ;
static const int out_2_rbx_f = 2 ;
static const int x_f = 3 ;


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
  fprintf(fhist,"%-6"PCTR"%c>1:rax=%d; 2:rax=%d; 2:rbx=%d; [x]=%d;\n",c,show ? '*' : ':',(int)o[out_1_rax_f],(int)o[out_2_rax_f],(int)o[out_2_rbx_f],(int)o[x_f]);
}

static void just_dump_outcomes(FILE *fhist, hist_t *h) {
  outcome_t buff ;
  dump_outs(fhist,do_dump_outcome,h->outcomes,buff,NOUTS) ;
}

/**************************************/
/* Prefetch (and check) global values */
/**************************************/

static void check_globals(ctx_t *_a) {
  int *mem_y = _a->mem_y;
  int *mem_x = _a->mem_x;
  for (int _i = _a->_p->size_of_test-1 ; _i >= 0 ; _i--) {
    if (rand_bit(&(_a->seed)) && mem_y[_i] != 0) fatal("ExchMP+rmw-mfence+mfence, check_globals failed");
    if (rand_bit(&(_a->seed)) && mem_x[_i] != 0) fatal("ExchMP+rmw-mfence+mfence, check_globals failed");
  }
  pb_wait(_a->fst_barrier);
}


static void stabilize_globals(int _id, ctx_t *_a) {
  int size_of_test = _a->_p->size_of_test;

  int* *x = _a->x;
  int **cpy_x = _a->cpy_x;

  pb_wait(_a->fst_barrier);
  for ( ; ; ) {
    for (int _i = size_of_test-1 ; _i >= 0 ; _i--) {
      cpy_x[_id][_i] = *(x[_i]);
    }
    po_reinit(_a->s_or);
    int _found;
    int _nxt_id = (_id+1) % N;
    _found = 0;
    for (int _i = size_of_test-1 ; _i >= 0 && !_found ; _i--) {
      if (cpy_x[_id][_i] != cpy_x[_nxt_id][_i]) { _found = 1; }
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
  int delay; /* time base delay */
  ctx_t *_a;   /* In this context */
} parg_t;

typedef void (*code0_t)(int **x);

__attribute__((noinline)) static void code0(int **x) {
asm __volatile__ (
"\n"
"#START _litmus_P0\n"
"#_litmus_P0_0\n\t"
"movl $1,%[x]\n"
"#END _litmus_P0\n"
:[x] "=m" (**x)
:
:"cc","memory"
);
}

static void *P0(void *_vb) {
  mbar();
  parg_t *_b = (parg_t *)_vb;
  ctx_t *_a = _b->_a;
  int _ecpu = _b->cpu[_b->th_id];
  write_one_affinity(_ecpu);
  check_globals(_a);
  sense_t *barrier = &_a->barrier;
  int _size_of_test = _a->_p->size_of_test;
  int _stride = _a->_p->stride;
  for (int _j = _stride ; _j > 0 ; _j--) {
    for (int _i = _size_of_test-_j ; _i >= 0 ; _i -= _stride) {
      _a->next_tb = read_timebase();
      barrier_wait(barrier);
      tb_t _tb0 = _a->next_tb;
      int _delta;
      do { _delta =  read_timebase() - _tb0; } while (_delta < _b->delay);
      code0(&_a->x[_i]);
    }
  }
  stabilize_globals(0,_a);
  mbar();
  return NULL;
}

typedef void (*code1_t)(int **x,int **y,int *out_1_rax);

__attribute__((noinline)) static void code1(int **x,int **y,int *out_1_rax) {
asm __volatile__ (
"\n"
"#START _litmus_P1\n"
"#_litmus_P1_0\n\t"
"movl $2,%k[rax]\n"
"#_litmus_P1_1\n\t"
"xchgl %[x],%k[rax]\n"
"#_litmus_P1_2\n\t"
"mfence\n"
"#_litmus_P1_3\n\t"
"movl $1,%[y]\n"
"#END _litmus_P1\n"
:[x] "=m" (**x),[y] "=m" (**y),[rax] "=&a" (*out_1_rax)
:"[rax]" ((int)(0))
:"cc","memory"
);
}

static void *P1(void *_vb) {
  mbar();
  parg_t *_b = (parg_t *)_vb;
  ctx_t *_a = _b->_a;
  int _ecpu = _b->cpu[_b->th_id];
  write_one_affinity(_ecpu);
  check_globals(_a);
  sense_t *barrier = &_a->barrier;
  int _size_of_test = _a->_p->size_of_test;
  int _stride = _a->_p->stride;
  for (int _j = _stride ; _j > 0 ; _j--) {
    for (int _i = _size_of_test-_j ; _i >= 0 ; _i -= _stride) {
      _a->next_tb = read_timebase();
      barrier_wait(barrier);
      tb_t _tb0 = _a->next_tb;
      int _delta;
      do { _delta =  read_timebase() - _tb0; } while (_delta < _b->delay);
      code1(&_a->x[_i],&_a->y[_i],&_a->out_1_rax[_i]);
    }
  }
  stabilize_globals(1,_a);
  mbar();
  return NULL;
}

typedef void (*code2_t)(int **x,int **y,int *out_2_rax,int *out_2_rbx);

__attribute__((noinline)) static void code2(int **x,int **y,int *out_2_rax,int *out_2_rbx) {
asm __volatile__ (
"\n"
"#START _litmus_P2\n"
"#_litmus_P2_0\n\t"
"movl %[y],%k[rax]\n"
"#_litmus_P2_1\n\t"
"mfence\n"
"#_litmus_P2_2\n\t"
"movl %[x],%k[rbx]\n"
"#END _litmus_P2\n"
:[x] "=m" (**x),[y] "=m" (**y),[rbx] "=&r" (*out_2_rbx),[rax] "=&a" (*out_2_rax)
:"[rbx]" ((int)(0)),"[rax]" ((int)(0))
:"cc","memory"
);
}

static void *P2(void *_vb) {
  mbar();
  parg_t *_b = (parg_t *)_vb;
  ctx_t *_a = _b->_a;
  int _ecpu = _b->cpu[_b->th_id];
  write_one_affinity(_ecpu);
  check_globals(_a);
  sense_t *barrier = &_a->barrier;
  int _size_of_test = _a->_p->size_of_test;
  int _stride = _a->_p->stride;
  for (int _j = _stride ; _j > 0 ; _j--) {
    for (int _i = _size_of_test-_j ; _i >= 0 ; _i -= _stride) {
      _a->next_tb = read_timebase();
      barrier_wait(barrier);
      tb_t _tb0 = _a->next_tb;
      int _delta;
      do { _delta =  read_timebase() - _tb0; } while (_delta < _b->delay);
      code2(&_a->x[_i],&_a->y[_i],&_a->out_2_rax[_i],&_a->out_2_rbx[_i]);
    }
  }
  stabilize_globals(2,_a);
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
    _a->y[_i] = &(_a->mem_y[_a->_idx[_i]]);
  }
  perm_ints(&(_a->seed),_a->_idx,size_of_test);
  for (int _i = size_of_test-1 ; _i >= 0 ; _i--) {
    _a->x[_i] = &(_a->mem_x[_a->_idx[_i]]);
  }
}

static void init_getinstrs(void) {
}

static void init(ctx_t *_a) {
  int size_of_test = _a->_p->size_of_test;

  _a->seed = rand();
  _a->out_1_rax = malloc_check(size_of_test*sizeof(*(_a->out_1_rax)));
  _a->out_2_rax = malloc_check(size_of_test*sizeof(*(_a->out_2_rax)));
  _a->out_2_rbx = malloc_check(size_of_test*sizeof(*(_a->out_2_rbx)));
  _a->y = malloc_check(size_of_test*sizeof(*(_a->y)));
  _a->x = malloc_check(size_of_test*sizeof(*(_a->x)));
  _a->mem_y = malloc_check(size_of_test*sizeof(*(_a->mem_y)));
  _a->mem_x = malloc_check(size_of_test*sizeof(*(_a->mem_x)));
  if (_a->_p->do_shuffle) {
    _a->_idx = malloc_check(size_of_test*sizeof(*(_a->_idx)));
    for (int _i = size_of_test-1 ; _i >= 0 ; _i--) {
      _a->_idx[_i] = _i;
    }
  }
  for (int _i = size_of_test-1 ; _i >= 0 ; _i--) {
    _a->y[_i] = &(_a->mem_y[_i]);
    _a->x[_i] = &(_a->mem_x[_i]);
  }
  _a->fst_barrier = pb_create(N);
  _a->s_or = po_create(N);
  for (int _p = N-1 ; _p >= 0 ; _p--) {
    _a->cpy_x[_p] = malloc_check(size_of_test*sizeof(*(_a->cpy_x[_p])));
  }
}

static void finalize(ctx_t *_a) {
  free((void *)_a->mem_y);
  free((void *)_a->mem_x);
  free((void *)_a->y);
  free((void *)_a->x);
  if (_a->_p->do_shuffle) {
    free((void *)_a->_idx);
  }
  free((void *)_a->out_1_rax);
  free((void *)_a->out_2_rax);
  free((void *)_a->out_2_rbx);
  pb_free(_a->fst_barrier);
  po_free(_a->s_or);
  for (int _p = N-1 ; _p >= 0 ; _p--) {
    free((void *)_a->cpy_x[_p]);
  }
}

static void reinit(ctx_t *_a) {
  if (_a->_p->do_shuffle) shuffle(_a);
  for (int _i = _a->_p->size_of_test-1 ; _i >= 0 ; _i--) {
    *(_a->y[_i]) = 0;
    *(_a->x[_i]) = 0;
    _a->out_1_rax[_i] = -239487;
    _a->out_2_rax[_i] = -239487;
    _a->out_2_rbx[_i] = -239487;
  }
  barrier_init(&_a->barrier,N);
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
  f_t *fun[] = {&P0,&P1,&P2};
  hist_t *hist = alloc_hist();
  ctx_t ctx;
  ctx._p = _b;

  init(&ctx);
  for (int _p = N-1 ; _p >= 0 ; _p--) {
    parg[_p].th_id = _p; parg[_p]._a = &ctx;
    parg[_p].cpu = &(_a->cpus[0]);
    parg[_p].delay = _b->delays[_p];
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
      int _out_1_rax_i = ctx.out_1_rax[_i];
      int _out_2_rax_i = ctx.out_2_rax[_i];
      int _out_2_rbx_i = ctx.out_2_rbx[_i];
      int _x_i = *(ctx.x[_i]);
      outcome_t o;
      int cond;

      for (int _p = N-1 ; _p >= 0 ; _p--) {
        if (_x_i != ctx.cpy_x[_p][_i]) fatal("ExchMP+rmw-mfence+mfence, global x unstabilized") ;
      }
      cond = final_ok(final_cond(_out_1_rax_i,_out_2_rax_i,_out_2_rbx_i,_x_i));
      o[out_1_rax_f] = _out_1_rax_i;
      o[out_2_rax_f] = _out_2_rax_i;
      o[out_2_rbx_f] = _out_2_rbx_i;
      o[x_f] = _x_i;
      add_outcome(hist,1,o,cond);
      if (cond) { hist->n_pos++; } else { hist->n_neg++; }
    }
  }

  finalize(&ctx);
  return hist;
}

#define ENOUGH 10

static void postlude(FILE *out,cmd_t *cmd,hist_t *hist,count_t p_true,count_t p_false,tsc_t total) {
  fprintf(out,"Test ExchMP+rmw-mfence+mfence Allowed\n");
  fprintf(out,"Histogram (%d states)\n",finals_outs(hist->outcomes));
  just_dump_outcomes(out,hist);
  int cond = p_true > 0;
  fprintf(out,"%s\n",cond?"Ok":"No");
  fprintf(out,"\nWitnesses\n");
  fprintf(out,"Positive: %" PCTR ", Negative: %" PCTR "\n",p_true,p_false);
  fprintf(out,"Condition %s is %svalidated\n","exists ([x]=2 /\\ 1:rax=1 /\\ 2:rax=1 /\\ 2:rbx=0)",cond ? "" : "NOT ");
  fprintf(out,"Hash=6022d800651b4d1b9134922eaaeeea7b\n");
  fprintf(out,"Cycle=Rfe MFencedRR Fre Rfe Exch MFencedWW\n");
  fprintf(out,"Generator=diycross7 (version 7.58)\n");
  fprintf(out,"Com=Rf Rf Fr\n");
  fprintf(out,"Orig=Rfe Exch MFencedWW Rfe MFencedRR Fre\n");
  count_t cond_true = p_true;
  count_t cond_false = p_false;
  fprintf(out,"Observation ExchMP+rmw-mfence+mfence %s %" PCTR " %" PCTR "\n",!cond_true ? "Never" : !cond_false ? "Always" : "Sometimes",cond_true,cond_false);
  fprintf(out,"Time ExchMP+rmw-mfence+mfence %.2f\n",total / 1000000.0);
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
  prm.delays = cmd->delta_tb->t;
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
    log_error( "ExchMP+rmw-mfence+mfence: n=%i, r=%i, s=%i",n_exe,prm.max_run,prm.size_of_test);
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
    log_error(", tb=");
    ints_dump(stderr,cmd->delta_tb);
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
      fatal("ExchMP+rmw-mfence+mfence, sum_hist");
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
    fatal("ExchMP+rmw-mfence+mfence, sum_hist") ;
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
  int delta_t[] = {DELTA_TB,DELTA_TB,DELTA_TB};
  ints_t delta_tb = { N, delta_t };
  cmd_t def = { 0, NUMBER_OF_RUN, SIZE_OF_TEST, STRIDE, AVAIL, 0, 0, aff_incr, 0, 0, AFF_INCR, def_all_cpus, NULL, 1, MAX_LOOP, &delta_tb, NULL, -1, -1, -1, 0, 0};
  cmd_t cmd = def;
  parse_cmd(argc,argv,&def,&cmd);
  run(&cmd,def_all_cpus,stdout);
  if (def_all_cpus != cmd.aff_cpus) cpus_free(def_all_cpus);
  return EXIT_SUCCESS;
}
