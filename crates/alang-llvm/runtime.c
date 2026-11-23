/* runtime.c: the alang native runtime.
 * Words, objects and reference counting follow the ownership contract in
 * alang-lower/src/ir.rs; every primitive mirrors alang-interp (machine.rs, structural.rs). */
#include <errno.h>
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
    if (n > MAX_ALLOC) rt_fault(fid, "eval.out_of_memory", "a string of %lld is larger than the limit of %lld", (long long)n, MAX_ALLOC);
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

/* ---- floats --------------------------------------------------------------------------- */
static double want_float(int32_t fid, W w) {
    if (!IS_PTR(w) || HDR(w)->tag != T_FLOAT) INTERNAL(fid, "expected a Float");
    return AS(Flt, w)->x;
}
#define FOP(name, expr) W name(int32_t fid, W a, W b) { double x = want_float(fid, a), y = want_float(fid, b); return expr; }
FOP(rt_p_f_add, mk_float(fid, x + y))
FOP(rt_p_f_sub, mk_float(fid, x - y))
FOP(rt_p_f_mul, mk_float(fid, x * y))
FOP(rt_p_f_div, mk_float(fid, x / y))
FOP(rt_p_f_lt, mk_bool(x < y))
FOP(rt_p_f_le, mk_bool(x <= y))
FOP(rt_p_f_gt, mk_bool(x > y))
FOP(rt_p_f_ge, mk_bool(x >= y))
W rt_p_int_to_float(int32_t fid, W a) { return mk_float(fid, (double)want_int(fid, a)); }
/* Truncates toward zero, saturating at the 63-bit range; NaN is 0. */
W rt_p_float_to_int(int32_t fid, W a) {
    double x = want_float(fid, a);
    if (isnan(x)) return mk_int(0);
    double t = trunc(x);
    if (t >= 4611686018427387904.0) return mk_int(INT_MAX63);
    if (t < -4611686018427387904.0) return mk_int(INT_MIN63);
    return mk_int((int64_t)t);
}

/* ---- strings and chars ---------------------------------------------------------------- */
static int is_boundary(Str *s, int64_t i) {
    return i == s->len || (i >= 0 && i < s->len && ((unsigned char)s->b[i] & 0xC0) != 0x80);
}
/* Decodes the UTF-8 scalar starting at byte `i` (a boundary below len). */
static uint32_t decode_at(Str *s, int64_t i) {
    const unsigned char *p = (const unsigned char *)s->b + i;
    if (p[0] < 0x80) return p[0];
    if (p[0] < 0xE0) return ((uint32_t)(p[0] & 0x1F) << 6) | (p[1] & 0x3F);
    if (p[0] < 0xF0) return ((uint32_t)(p[0] & 0x0F) << 12) | ((uint32_t)(p[1] & 0x3F) << 6) | (p[2] & 0x3F);
    return ((uint32_t)(p[0] & 0x07) << 18) | ((uint32_t)(p[1] & 0x3F) << 12) | ((uint32_t)(p[2] & 0x3F) << 6) | (p[3] & 0x3F);
}
static int encode_utf8(uint32_t c, char *o) {
    if (c < 0x80) { o[0] = (char)c; return 1; }
    if (c < 0x800) { o[0] = (char)(0xC0 | (c >> 6)); o[1] = (char)(0x80 | (c & 0x3F)); return 2; }
    if (c < 0x10000) { o[0] = (char)(0xE0 | (c >> 12)); o[1] = (char)(0x80 | ((c >> 6) & 0x3F)); o[2] = (char)(0x80 | (c & 0x3F)); return 3; }
    o[0] = (char)(0xF0 | (c >> 18)); o[1] = (char)(0x80 | ((c >> 12) & 0x3F)); o[2] = (char)(0x80 | ((c >> 6) & 0x3F)); o[3] = (char)(0x80 | (c & 0x3F));
    return 4;
}
W rt_p_string_append(int32_t fid, W a, W b) {
    Str *x = want_str(fid, a), *y = want_str(fid, b);
    int64_t n = x->len + y->len;
    if (n > MAX_ALLOC) rt_fault(fid, "eval.out_of_memory", "a string of %lld is larger than the limit of %lld", (long long)n, MAX_ALLOC);
    Str *s = obj_new(fid, T_STR, 0, sizeof(Str) + (size_t)n + 1);
    s->len = n;
    memcpy(s->b, x->b, (size_t)x->len);
    memcpy(s->b + x->len, y->b, (size_t)y->len);
    s->b[n] = 0;
    return (W)(intptr_t)s;
}
W rt_p_string_length(int32_t fid, W a) { return mk_int(want_str(fid, a)->len); }
W rt_p_string_char_at(int32_t fid, W a, W i) {
    Str *s = want_str(fid, a);
    int64_t k = want_int(fid, i);
    if (k < 0 || k >= s->len || !is_boundary(s, k))
        rt_fault(fid, "eval.string_index", "%lld is not the start of a character in a string of %lld bytes", (long long)k, (long long)s->len);
    return mk_char(decode_at(s, k));
}
W rt_p_substring(int32_t fid, W a, W i, W j) {
    Str *s = want_str(fid, a);
    int64_t x = want_int(fid, i), y = want_int(fid, j);
    if (!is_boundary(s, x) || !is_boundary(s, y) || x > y)
        rt_fault(fid, "eval.string_index", "%lld..%lld is not a range of characters in a string of %lld bytes", (long long)x, (long long)y, (long long)s->len);
    return mk_str(fid, s->b + x, y - x);
}
W rt_p_char_to_int(int32_t fid, W c) { (void)fid; return mk_int((int64_t)imm_payload(c)); }
W rt_p_int_to_char(int32_t fid, W a) {
    int64_t n = want_int(fid, a);
    if (n < 0 || n > 0x10FFFF || (n >= 0xD800 && n <= 0xDFFF))
        rt_fault(fid, "eval.invalid_char", "%lld is not a Unicode scalar value", (long long)n);
    return mk_char((uint32_t)n);
}
W rt_p_char_to_string(int32_t fid, W c) {
    char b[4];
    int n = encode_utf8((uint32_t)imm_payload(c), b);
    return mk_str(fid, b, n);
}

/* ---- arrays and refs ------------------------------------------------------------------ */
static Arr *want_arr(int32_t fid, W w) {
    if (!IS_PTR(w) || HDR(w)->tag != T_ARRAY) INTERNAL(fid, "expected an Array");
    return AS(Arr, w);
}
static int64_t index_in(int32_t fid, int64_t len, int64_t i) {
    if (i < 0 || i >= len)
        rt_fault(fid, "eval.index_out_of_bounds", "index %lld is out of bounds for length %lld", (long long)i, (long long)len);
    return i;
}
static W mk_array(int32_t fid, int64_t n) {
    Arr *a = obj_new(fid, T_ARRAY, 0, sizeof(Arr));
    a->len = n;
    a->cap = n > 0 ? n : 4;
    a->buf = malloc((size_t)a->cap * sizeof(W));
    if (!a->buf) rt_fault(fid, "eval.out_of_memory", "allocating an array of %lld failed", (long long)n);
    return (W)(intptr_t)a;
}
W rt_p_array_new(int32_t fid, W n, W x) {
    int64_t k = want_int(fid, n);
    if (k < 0) rt_fault(fid, "eval.index_out_of_bounds", "cannot make an array of length %lld", (long long)k);
    if (k > MAX_ALLOC) rt_fault(fid, "eval.out_of_memory", "an array of %lld is larger than the limit of %lld", (long long)k, MAX_ALLOC);
    W a = mk_array(fid, k);
    for (int64_t i = 0; i < k; i++) AS(Arr, a)->buf[i] = x;
    inc_by(x, (uint64_t)k);
    return a;
}
W rt_p_array_length(int32_t fid, W a) { return mk_int(want_arr(fid, a)->len); }
W rt_p_array_get(int32_t fid, W a, W i) {
    Arr *x = want_arr(fid, a);
    W v = x->buf[index_in(fid, x->len, want_int(fid, i))];
    rt_inc(v);
    return v;
}
W rt_p_array_set(int32_t fid, W a, W i, W v) {
    Arr *x = want_arr(fid, a);
    int64_t k = index_in(fid, x->len, want_int(fid, i));
    W old = x->buf[k];
    x->buf[k] = v;
    rt_inc(v); /* before the dec: storing a value over itself must not free it */
    rt_dec(old);
    return UNIT;
}
W rt_p_array_push(int32_t fid, W a, W v) {
    Arr *x = want_arr(fid, a);
    if (x->len + 1 > MAX_ALLOC) rt_fault(fid, "eval.out_of_memory", "an array of %lld is larger than the limit of %lld", (long long)(x->len + 1), MAX_ALLOC);
    if (x->len == x->cap) {
        x->cap *= 2;
        x->buf = realloc(x->buf, (size_t)x->cap * sizeof(W));
        if (!x->buf) rt_fault(fid, "eval.out_of_memory", "growing an array failed");
    }
    x->buf[x->len++] = v;
    rt_inc(v);
    return UNIT;
}
W rt_p_ref_new(int32_t fid, W v) {
    RefO *r = obj_new(fid, T_REF, 0, sizeof(RefO));
    r->v = v;
    rt_inc(v);
    return (W)(intptr_t)r;
}
static RefO *want_ref(int32_t fid, W w) {
    if (!IS_PTR(w) || HDR(w)->tag != T_REF) INTERNAL(fid, "expected a Ref");
    return AS(RefO, w);
}
W rt_p_ref_get(int32_t fid, W r) { W v = want_ref(fid, r)->v; rt_inc(v); return v; }
W rt_p_ref_set(int32_t fid, W r, W v) {
    RefO *x = want_ref(fid, r);
    W old = x->v;
    x->v = v;
    rt_inc(v);
    rt_dec(old);
    return UNIT;
}

/* ---- IO --------------------------------------------------------------------------------- */
/* Whether b[0..n) is well-formed UTF-8 (no overlongs, no surrogates, at most U+10FFFF). */
static int valid_utf8(const unsigned char *b, size_t n) {
    size_t i = 0;
    while (i < n) {
        unsigned char c = b[i];
        size_t k;
        uint32_t min, v;
        if (c < 0x80) { i++; continue; }
        else if ((c & 0xE0) == 0xC0) { k = 1; min = 0x80; v = c & 0x1F; }
        else if ((c & 0xF0) == 0xE0) { k = 2; min = 0x800; v = c & 0x0F; }
        else if ((c & 0xF8) == 0xF0) { k = 3; min = 0x10000; v = c & 0x07; }
        else return 0;
        if (n - i <= k) return 0;
        for (size_t j = 1; j <= k; j++) {
            if ((b[i + j] & 0xC0) != 0x80) return 0;
            v = (v << 6) | (b[i + j] & 0x3F);
        }
        if (v < min || v > 0x10FFFF || (v >= 0xD800 && v <= 0xDFFF)) return 0;
        i += k + 1;
    }
    return 1;
}
/* Faults with the text Rust's io::Error displays: `<strerror> (os error N)`, or its fixed messages. */
W rt_p_read_file(int32_t fid, W p) {
    Str *path = want_str(fid, p);
    if ((int64_t)strlen(path->b) != path->len)
        rt_fault(fid, "eval.io", "cannot read `%s`: file name contained an unexpected NUL byte", path->b);
    FILE *f = fopen(path->b, "rb");
    if (!f) {
        int e = errno;
        rt_fault(fid, "eval.io", "cannot read `%s`: %s (os error %d)", path->b, strerror(e), e);
    }
    char *buf = NULL;
    size_t len = 0, cap = 0, n;
    char chunk[65536];
    while ((n = fread(chunk, 1, sizeof chunk, f)) > 0) {
        if (len + n > cap) { cap = (len + n) * 2; buf = realloc(buf, cap); if (!buf) abort(); }
        memcpy(buf + len, chunk, n);
        len += n;
    }
    int e = ferror(f) ? errno : 0;
    fclose(f);
    if (e) rt_fault(fid, "eval.io", "cannot read `%s`: %s (os error %d)", path->b, strerror(e), e);
    if (!valid_utf8((const unsigned char *)(buf ? buf : ""), len))
        rt_fault(fid, "eval.io", "cannot read `%s`: stream did not contain valid UTF-8", path->b);
    W s = mk_str(fid, buf ? buf : "", (int64_t)len);
    free(buf);
    return s;
}
W rt_p_args(int32_t fid, W u) {
    (void)u;
    int64_t n = g_argc > 1 ? g_argc - 1 : 0;
    W a = mk_array(fid, n);
    for (int64_t i = 0; i < n; i++) AS(Arr, a)->buf[i] = mk_str(fid, g_argv[i + 1], (int64_t)strlen(g_argv[i + 1]));
    return a;
}
W rt_p_panic(int32_t fid, W s) { rt_fault(fid, "eval.panic", "%s", want_str(fid, s)->b); }

/* ---- structural walks (mirror alang-interp/src/structural.rs) ------------------------- */
typedef struct { W a, b; int64_t la, lb; int len; } CItem;
static CItem *cst;
static size_t csp, ccap;
static void cpush(CItem it) {
    if (csp == ccap) { ccap = ccap ? ccap * 2 : 1024; cst = realloc(cst, ccap * sizeof(CItem)); if (!cst) abort(); }
    cst[csp++] = it;
}
static int ctor_parts(W w, uint32_t *tag, W **f, int64_t *n) {
    if (IS_PTR(w)) {
        if (HDR(w)->tag >= T_STR) return 0;
        *tag = HDR(w)->tag; *f = AS(Ctor, w)->f; *n = HDR(w)->arity;
        return 1;
    }
    if (!IS_INT(w) && imm_kind(w) == K_CTOR) { *tag = (uint32_t)imm_payload(w); *f = NULL; *n = 0; return 1; }
    return 0;
}
static int64_t total_key(double x) {
    int64_t i;
    memcpy(&i, &x, sizeof i);
    return i ^ (int64_t)(((uint64_t)(i >> 63)) >> 1);
}
#define SIGN(x, y) ((x) < (y) ? -1 : (x) > (y) ? 1 : 0)
static int compare_words(int32_t fid, W a0, W b0) {
    size_t base = csp;
    cpush((CItem){a0, b0, 0, 0, 0});
    while (csp > base) {
        CItem it = cst[--csp];
        int o;
        if (it.len) { o = SIGN(it.la, it.lb); if (o) { csp = base; return o; } continue; }
        W a = it.a, b = it.b;
        if (a == b) continue;
        uint32_t ta, tb; W *fa, *fb; int64_t na, nb;
        if (IS_INT(a) && IS_INT(b)) o = SIGN(int_of(a), int_of(b));
        else if (ctor_parts(a, &ta, &fa, &na) && ctor_parts(b, &tb, &fb, &nb)) {
            if (ta != tb) o = SIGN(ta, tb);
            else { for (int64_t i = na - 1; i >= 0; i--) cpush((CItem){fa[i], fb[i], 0, 0, 0}); o = 0; }
        } else if (!IS_PTR(a) && !IS_PTR(b)) o = SIGN(imm_payload(a), imm_payload(b)); /* Char, Bool, Unit */
        else if (IS_PTR(a) && IS_PTR(b) && HDR(a)->tag == HDR(b)->tag) {
            switch (HDR(a)->tag) {
            case T_STR: {
                Str *x = AS(Str, a), *y = AS(Str, b);
                int64_t m = x->len < y->len ? x->len : y->len;
                int r = memcmp(x->b, y->b, (size_t)m);
                o = r ? SIGN(r, 0) : SIGN(x->len, y->len);
                break;
            }
            case T_FLOAT: o = SIGN(total_key(AS(Flt, a)->x), total_key(AS(Flt, b)->x)); break;
            case T_ARRAY: {
                Arr *x = AS(Arr, a), *y = AS(Arr, b);
                cpush((CItem){0, 0, x->len, y->len, 1});
                int64_t m = x->len < y->len ? x->len : y->len;
                for (int64_t i = m - 1; i >= 0; i--) cpush((CItem){x->buf[i], y->buf[i], 0, 0, 0});
                o = 0;
                break;
            }
            case T_REF: cpush((CItem){AS(RefO, a)->v, AS(RefO, b)->v, 0, 0, 0}); o = 0; break;
            default: INTERNAL(fid, "compare reached values it cannot compare");
            }
        } else INTERNAL(fid, "compare reached values it cannot compare");
        if (o) { csp = base; return o; }
    }
    return 0;
}
W rt_p_eq(int32_t fid, W a, W b) { return mk_bool(compare_words(fid, a, b) == 0); }
W rt_p_compare(int32_t fid, W a, W b) { return mk_int(compare_words(fid, a, b)); }

static uint64_t fnv;
static void fnv_bytes(const void *p, size_t n) {
    const unsigned char *b = p;
    for (size_t i = 0; i < n; i++) { fnv ^= b[i]; fnv *= 0x100000001b3ULL; }
}
static void fnv_word(uint64_t x) {
    unsigned char b[8];
    for (int i = 0; i < 8; i++) b[i] = (unsigned char)(x >> (8 * i));
    fnv_bytes(b, 8);
}
W rt_p_hash(int32_t fid, W w0) {
    fnv = 0xcbf29ce484222325ULL;
    W *st = NULL;
    size_t sp = 0, cap = 0;
#define HPUSH(x) do { if (sp == cap) { cap = cap ? cap * 2 : 256; st = realloc(st, cap * sizeof(W)); if (!st) abort(); } st[sp++] = (x); } while (0)
    HPUSH(w0);
    while (sp) {
        W w = st[--sp];
        if (IS_INT(w)) { fnv_word(1); fnv_word((uint64_t)int_of(w)); continue; }
        if (!IS_PTR(w)) {
            switch (imm_kind(w)) {
            case K_CHAR: fnv_word(2); fnv_word(imm_payload(w)); break;
            case K_BOOL: fnv_word(3); fnv_word(imm_payload(w)); break;
            case K_UNIT: fnv_word(4); break;
            default: fnv_word(5); fnv_word(imm_payload(w)); fnv_word(0);
            }
            continue;
        }
        Hdr *h = HDR(w);
        switch (h->tag) {
        case T_STR: fnv_word(6); fnv_word((uint64_t)AS(Str, w)->len); fnv_bytes(AS(Str, w)->b, (size_t)AS(Str, w)->len); break;
        case T_FLOAT: { uint64_t bits; memcpy(&bits, &AS(Flt, w)->x, 8); fnv_word(7); fnv_word(bits); break; }
        case T_ARRAY: { Arr *a = AS(Arr, w); fnv_word(8); fnv_word((uint64_t)a->len); for (int64_t i = a->len - 1; i >= 0; i--) HPUSH(a->buf[i]); break; }
        case T_REF: fnv_word(9); HPUSH(AS(RefO, w)->v); break;
        case T_CLOSURE: free(st); INTERNAL(fid, "hash reached a value it cannot hash");
        default: fnv_word(5); fnv_word(h->tag); fnv_word(h->arity); for (int i = h->arity - 1; i >= 0; i--) HPUSH(AS(Ctor, w)->f[i]);
        }
    }
#undef HPUSH
    free(st);
    return mk_int(((int64_t)(fnv << 1)) >> 1);
}

/* Rust's `{:?}` for f64 (shortest round-trip digits; exponent form when 0 < |x| < 1e-4 or
 * |x| >= 1e16), plus alang's rule that a float always contains a '.'. */
static void fmt_float(double x, char *out) {
    if (isnan(x)) { strcpy(out, "nan"); return; }
    if (isinf(x)) { strcpy(out, x > 0 ? "inf" : "-inf"); return; }
    if (x == 0) { strcpy(out, signbit(x) ? "-0.0" : "0.0"); return; }
    char e[48];
    for (int p = 0; p <= 16; p++) {
        snprintf(e, sizeof e, "%.*e", p, x);
        if (strtod(e, NULL) == x) break;
    }
    const char *s = e;
    char *o = out;
    if (*s == '-') { *o++ = '-'; s++; }
    char dig[24];
    int nd = 0;
    for (; *s && *s != 'e'; s++) if (*s != '.') dig[nd++] = *s;
    int ex = atoi(s + 1);
    while (nd > 1 && dig[nd - 1] == '0') nd--;
    double ax = fabs(x);
    if (ax >= 1e-4 && ax < 1e16) {
        if (ex >= 0) {
            for (int i = 0; i <= ex; i++) *o++ = i < nd ? dig[i] : '0';
            *o++ = '.';
            if (nd > ex + 1) for (int i = ex + 1; i < nd; i++) *o++ = dig[i];
            else *o++ = '0';
        } else {
            *o++ = '0'; *o++ = '.';
            for (int i = 0; i < -ex - 1; i++) *o++ = '0';
            for (int i = 0; i < nd; i++) *o++ = dig[i];
        }
        *o = 0;
    } else {
        *o++ = dig[0];
        *o++ = '.';
        if (nd > 1) for (int i = 1; i < nd; i++) *o++ = dig[i];
        else *o++ = '0';
        snprintf(o, 8, "e%d", ex);
    }
}

typedef struct { char *b; size_t n, cap; } Buf;
static void put(Buf *b, const char *s, size_t n) {
    if (b->n + n + 1 > b->cap) { b->cap = (b->n + n + 1) * 2; b->b = realloc(b->b, b->cap); if (!b->b) abort(); }
    memcpy(b->b + b->n, s, n);
    b->n += n;
}
static void puts_(Buf *b, const char *s) { put(b, s, strlen(s)); }
static void show_char(Buf *b, uint32_t c) {
    const char *name = c == ' ' ? "space" : c == '\n' ? "newline" : c == '\t' ? "tab" : c == '\r' ? "return" : NULL;
    puts_(b, "#\\");
    if (name) { puts_(b, name); return; }
    char u[4];
    put(b, u, (size_t)encode_utf8(c, u));
}
static void show_str(Buf *b, Str *s) {
    puts_(b, "\"");
    for (int64_t i = 0; i < s->len; i++) {
        char c = s->b[i];
        switch (c) {
        case '"': puts_(b, "\\\""); break;
        case '\\': puts_(b, "\\\\"); break;
        case '\n': puts_(b, "\\n"); break;
        case '\t': puts_(b, "\\t"); break;
        case '\r': puts_(b, "\\r"); break;
        default: put(b, &c, 1);
        }
    }
    puts_(b, "\"");
}
typedef struct { W w; const char *text; } SItem;
W rt_p_show(int32_t fid, W w0) {
    Buf out = {0};
    SItem *st = NULL;
    size_t sp = 0, cap = 0;
#define SPUSH(x, t) do { if (sp == cap) { cap = cap ? cap * 2 : 256; st = realloc(st, cap * sizeof(SItem)); if (!st) abort(); } st[sp++] = (SItem){(x), (t)}; } while (0)
    SPUSH(w0, NULL);
    while (sp) {
        SItem it = st[--sp];
        if (it.text) { puts_(&out, it.text); continue; }
        W w = it.w;
        char tmp[64];
        if (IS_INT(w)) { snprintf(tmp, sizeof tmp, "%lld", (long long)int_of(w)); puts_(&out, tmp); continue; }
        if (!IS_PTR(w)) {
            switch (imm_kind(w)) {
            case K_CHAR: show_char(&out, (uint32_t)imm_payload(w)); break;
            case K_BOOL: puts_(&out, imm_payload(w) ? "true" : "false"); break;
            case K_UNIT: puts_(&out, "unit"); break;
            default: puts_(&out, "("); puts_(&out, alang_ctor_names[imm_payload(w)]); puts_(&out, ")");
            }
            continue;
        }
        Hdr *h = HDR(w);
        W *items = NULL;
        int64_t n = 0;
        switch (h->tag) {
        case T_STR: show_str(&out, AS(Str, w)); continue;
        case T_FLOAT: fmt_float(AS(Flt, w)->x, tmp); puts_(&out, tmp); continue;
        case T_CLOSURE: puts_(&out, "<function>"); continue;
        case T_ARRAY: puts_(&out, "(array"); items = AS(Arr, w)->buf; n = AS(Arr, w)->len; break;
        case T_REF: puts_(&out, "(ref"); items = &AS(RefO, w)->v; n = 1; break;
        default: puts_(&out, "("); puts_(&out, alang_ctor_names[h->tag]); items = AS(Ctor, w)->f; n = h->arity;
        }
        SPUSH(0, ")");
        for (int64_t i = n - 1; i >= 0; i--) { SPUSH(items[i], NULL); SPUSH(0, " "); }
    }
#undef SPUSH
    free(st);
    W s = mk_str(fid, out.b ? out.b : "", (int64_t)out.n);
    free(out.b);
    return s;
}
