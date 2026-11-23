/* runtime.c: the alang native runtime.
 * Words, objects and reference counting follow the ownership contract in
 * alang-lower/src/ir.rs; every primitive mirrors alang-interp (machine.rs, structural.rs). */
#include <math.h>
#include <pthread.h>
#include <signal.h>
#include <stdarg.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <unistd.h>

typedef int64_t W;

/* ---- words ---------------------------------------------------------------------------- */
#define K_CHAR 0
#define K_BOOL 1
#define K_UNIT 2
#define K_CTOR 3
#define IS_PTR(w) ((((uint64_t)(w)) & 7) == 0)
#define IS_INT(w) ((((uint64_t)(w)) & 1) == 1)
#define INT_MAX63 ((int64_t)((1ULL << 62) - 1))
#define INT_MIN63 (-(int64_t)(1ULL << 62))
static inline W mk_int(int64_t n) { return (W)(((uint64_t)n << 1) | 1); }
static inline int64_t int_of(W w) { return w >> 1; }
static inline W mk_imm(uint64_t kind, uint64_t p) { return (W)((p << 5) | (kind << 2) | 2); }
static inline uint64_t imm_kind(W w) { return ((uint64_t)w >> 2) & 7; }
static inline uint64_t imm_payload(W w) { return (uint64_t)w >> 5; }
#define UNIT mk_imm(K_UNIT, 0)
static inline W mk_bool(int b) { return mk_imm(K_BOOL, b ? 1 : 0); }
static inline W mk_char(uint32_t c) { return mk_imm(K_CHAR, c); }

/* ---- objects -------------------------------------------------------------------------- */
typedef struct { uint32_t rc; uint16_t tag; uint16_t arity; } Hdr;
enum { T_STR = 0xFFF0, T_FLOAT, T_ARRAY, T_REF, T_CLOSURE };
typedef struct { Hdr h; W f[]; } Ctor;
typedef struct { Hdr h; int64_t len; char b[]; } Str;
typedef struct { Hdr h; double x; } Flt;
typedef struct { Hdr h; int64_t len, cap; W *buf; } Arr;
typedef struct { Hdr h; W v; } RefO;
typedef struct { Hdr h; void *fn; W c[]; } Clo;
#define HDR(w) ((Hdr *)(intptr_t)(w))
#define AS(T, w) ((T *)(intptr_t)(w))
#define MAX_ALLOC 100000000LL

/* ---- tables the compiler emits -------------------------------------------------------- */
extern const char *const alang_ctor_names[];
extern const int32_t alang_ctor_arity[];
extern const int64_t alang_ctor_count;
extern const char *const alang_fun_defs[];
extern const int64_t alang_fun_count;
extern W *const alang_global_vals[];
extern uint8_t *const alang_global_states[];
extern const int64_t alang_global_count;
extern W alang_entry(void);

/* ---- faults --------------------------------------------------------------------------- */
static const char *def_of(int32_t fid) {
    const char *d = (fid >= 0 && fid < alang_fun_count) ? alang_fun_defs[fid] : "";
    return *d ? d : "expr";
}

__attribute__((noreturn, format(printf, 3, 4)))
void rt_fault(int32_t fid, const char *code, const char *fmt, ...) {
    fflush(stdout);
    fprintf(stderr, "error[%s]: ", code);
    va_list ap;
    va_start(ap, fmt);
    vfprintf(stderr, fmt, ap);
    va_end(ap);
    fprintf(stderr, " (in `%s`)\n", def_of(fid));
    exit(101);
}
#define INTERNAL(fid, msg) rt_fault((fid), "internal", "%s", (msg))

__attribute__((noreturn)) void rt_unreachable(int32_t fid) {
    INTERNAL(fid, "reached code the type checker proved unreachable");
}

__attribute__((noreturn)) void rt_fault_cyclic(int32_t fid, const char *name) {
    rt_fault(fid, "eval.cyclic_init", "`%s` needs its own value while computing it", name);
}

/* ---- allocation and reference counting ------------------------------------------------ */
static int64_t live;

static void *obj_new(int32_t fid, uint16_t tag, uint16_t arity, size_t bytes) {
    Hdr *h = malloc(bytes);
    if (!h) rt_fault(fid, "eval.out_of_memory", "allocating %zu bytes failed", bytes);
    h->rc = 1;
    h->tag = tag;
    h->arity = arity;
    live++;
    return h;
}

/* Counts saturate at UINT32_MAX: the object becomes immortal. */
static void inc_by(W w, uint64_t n) {
    if (!IS_PTR(w) || n == 0) return;
    Hdr *h = HDR(w);
    if (h->rc == UINT32_MAX) return;
    uint64_t r = (uint64_t)h->rc + n;
    h->rc = r >= UINT32_MAX ? UINT32_MAX : (uint32_t)r;
}

void rt_inc(W w) { inc_by(w, 1); }

static W *dstack;
static size_t dsp, dcap;
static void dpush(W w) {
    if (!IS_PTR(w)) return;
    if (dsp == dcap) {
        dcap = dcap ? dcap * 2 : 1024;
        dstack = realloc(dstack, dcap * sizeof(W));
        if (!dstack) abort();
    }
    dstack[dsp++] = w;
}

/* Drops a reference; objects that reach zero are freed, then their children, iteratively. */
void rt_dec(W w) {
    size_t base = dsp;
    dpush(w);
    while (dsp > base) {
        Hdr *h = HDR(dstack[--dsp]);
        if (h->rc == UINT32_MAX || --h->rc != 0) continue;
        switch (h->tag) {
        case T_STR:
        case T_FLOAT: break;
        case T_ARRAY: {
            Arr *a = (Arr *)h;
            for (int64_t i = 0; i < a->len; i++) dpush(a->buf[i]);
            free(a->buf);
            break;
        }
        case T_REF: dpush(((RefO *)h)->v); break;
        case T_CLOSURE:
            for (int i = 0; i < h->arity; i++) dpush(((Clo *)h)->c[i]);
            break;
        default:
            for (int i = 0; i < h->arity; i++) dpush(((Ctor *)h)->f[i]);
        }
        free(h);
        live--;
    }
}

/* ---- constructors, closures, fields, switches ----------------------------------------- */
W rt_alloc_ctor(int32_t fid, int32_t tag, int64_t n) {
    return (W)(intptr_t)obj_new(fid, (uint16_t)tag, (uint16_t)n, sizeof(Hdr) + (size_t)n * sizeof(W));
}
void rt_init_field(W o, int64_t i, W v) { AS(Ctor, o)->f[i] = v; }

W rt_alloc_closure(int32_t fid, void *fn, int64_t n) {
    Clo *c = obj_new(fid, T_CLOSURE, (uint16_t)n, sizeof(Clo) + (size_t)n * sizeof(W));
    c->fn = fn;
    return (W)(intptr_t)c;
}
void rt_init_capture(W o, int64_t i, W v) { AS(Clo, o)->c[i] = v; }

/* Field `i` of a constructor, or captured variable `i` of a closure: an owned reference. */
W rt_field(int32_t fid, W o, int64_t i) {
    if (!IS_PTR(o)) INTERNAL(fid, "a field of a value without fields");
    Hdr *h = HDR(o);
    W v;
    if (h->tag == T_CLOSURE) v = ((Clo *)h)->c[i];
    else if (h->tag < T_STR) v = ((Ctor *)h)->f[i];
    else INTERNAL(fid, "a field of a value without fields");
    rt_inc(v);
    return v;
}

void *rt_closure_fn(int32_t fid, W c) {
    if (!IS_PTR(c) || HDR(c)->tag != T_CLOSURE) INTERNAL(fid, "calling a non-closure");
    return AS(Clo, c)->fn;
}

int64_t rt_ctor_tag(int32_t fid, W w) {
    if (IS_PTR(w) && HDR(w)->tag < T_STR) return HDR(w)->tag;
    if (!IS_PTR(w) && !IS_INT(w) && imm_kind(w) == K_CTOR) return (int64_t)imm_payload(w);
    INTERNAL(fid, "switch-tag on a non-constructor");
}

/* An Int's value, a Char's scalar value, or a Bool's 0/1. */
int64_t rt_payload(W w) { return IS_INT(w) ? int_of(w) : (int64_t)imm_payload(w); }

/* ---- strings and floats --------------------------------------------------------------- */
static W mk_str(int32_t fid, const char *b, int64_t n) {
    if (n > MAX_ALLOC) rt_fault(fid, "eval.out_of_memory", "a string of %lld bytes is over the limit", (long long)n);
    Str *s = obj_new(fid, T_STR, 0, sizeof(Str) + (size_t)n + 1);
    s->len = n;
    memcpy(s->b, b, (size_t)n);
    s->b[n] = 0;
    return (W)(intptr_t)s;
}
W rt_str_lit(int32_t fid, const char *b, int64_t n) { return mk_str(fid, b, n); }

static W mk_float(int32_t fid, double x) {
    Flt *f = obj_new(fid, T_FLOAT, 0, sizeof(Flt));
    f->x = x;
    return (W)(intptr_t)f;
}
W rt_float(int32_t fid, double x) { return mk_float(fid, x); }

static int64_t want_int(int32_t fid, W w) {
    if (!IS_INT(w)) INTERNAL(fid, "expected an Int");
    return int_of(w);
}
static Str *want_str(int32_t fid, W w) {
    if (!IS_PTR(w) || HDR(w)->tag != T_STR) INTERNAL(fid, "expected a String");
    return AS(Str, w);
}

/* ---- integer primitives, print, exit -------------------------------------------------- */
#define WRAP(op) mk_int((int64_t)((uint64_t)want_int(fid, a) op (uint64_t)want_int(fid, b)))
W rt_p_add(int32_t fid, W a, W b) { return WRAP(+); }
W rt_p_sub(int32_t fid, W a, W b) { return WRAP(-); }
W rt_p_mul(int32_t fid, W a, W b) { return WRAP(*); }
W rt_p_div(int32_t fid, W a, W b) {
    int64_t x = want_int(fid, a), y = want_int(fid, b);
    if (y == 0) rt_fault(fid, "eval.div_by_zero", "division by zero");
    return mk_int(x / y); /* 63-bit operands: x / y cannot overflow i64 */
}
W rt_p_rem(int32_t fid, W a, W b) {
    int64_t x = want_int(fid, a), y = want_int(fid, b);
    if (y == 0) rt_fault(fid, "eval.div_by_zero", "division by zero");
    return mk_int(x % y);
}
W rt_p_lt(int32_t fid, W a, W b) { return mk_bool(want_int(fid, a) < want_int(fid, b)); }
W rt_p_le(int32_t fid, W a, W b) { return mk_bool(want_int(fid, a) <= want_int(fid, b)); }
W rt_p_gt(int32_t fid, W a, W b) { return mk_bool(want_int(fid, a) > want_int(fid, b)); }
W rt_p_ge(int32_t fid, W a, W b) { return mk_bool(want_int(fid, a) >= want_int(fid, b)); }
W rt_p_not(int32_t fid, W a) { (void)fid; return mk_bool(!imm_payload(a)); }

W rt_p_print(int32_t fid, W s) {
    Str *x = want_str(fid, s);
    fwrite(x->b, 1, (size_t)x->len, stdout);
    return UNIT;
}
W rt_p_println(int32_t fid, W s) {
    rt_p_print(fid, s);
    fputc('\n', stdout);
    return UNIT;
}
W rt_p_exit(int32_t fid, W n) {
    int64_t code = want_int(fid, n);
    fflush(stdout);
    exit((int)code);
}

/* ---- process -------------------------------------------------------------------------- */
static int g_argc;
static char **g_argv;

static void on_overflow(int sig) {
    (void)sig;
    static const char m[] = "error[eval.stack_overflow]: the call stack overflowed\n";
    (void)!write(2, m, sizeof m - 1);
    _exit(101);
}

static void *run_main(void *arg) {
    (void)arg;
    static char alt[1 << 16];
    stack_t ss = {.ss_sp = alt, .ss_size = sizeof alt, .ss_flags = 0};
    sigaltstack(&ss, NULL); /* per thread: the overflowing thread needs it */
    W r = alang_entry();
    rt_dec(r);
    fflush(stdout);
    const char *chk = getenv("ALANG_CHECK_LEAKS");
    if (chk && strcmp(chk, "1") == 0) {
        for (int64_t i = 0; i < alang_global_count; i++)
            if (*alang_global_states[i] == 2) rt_dec(*alang_global_vals[i]);
        if (live != 0) {
            fprintf(stderr, "error[internal]: %lld objects leaked\n", (long long)live);
            exit(101);
        }
    }
    exit(0);
}

int main(int argc, char **argv) {
    g_argc = argc;
    g_argv = argv;
    setvbuf(stdout, NULL, _IOFBF, 1 << 16);
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_overflow;
    sa.sa_flags = SA_ONSTACK;
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);
    pthread_attr_t at;
    pthread_attr_init(&at);
    pthread_attr_setstacksize(&at, (size_t)1 << 30);
    pthread_t t;
    if (pthread_create(&t, &at, run_main, NULL) != 0) {
        fprintf(stderr, "error[internal]: cannot start the main thread\n");
        return 101;
    }
    pthread_join(t, NULL);
    return 0;
}
