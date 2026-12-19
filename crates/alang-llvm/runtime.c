/* runtime.c: the alang native runtime.
 * Words, objects and reference counting follow the ownership contract in
 * alang-lower/src/ir.rs; every primitive mirrors alang-interp (machine.rs, structural.rs). */
#ifndef _GNU_SOURCE
#define _GNU_SOURCE /* POSIX declarations under -std=c11 on glibc; ignored elsewhere */
#endif
#include <dirent.h>
#include <errno.h>
#include <fcntl.h>
#include <math.h>
#include <pthread.h>
#include <sched.h>
#include <signal.h>
#include <stdatomic.h>
#include <stdarg.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/mman.h>
#include <sys/socket.h>
#include <sys/stat.h>
#include <arpa/inet.h>
#include <netdb.h>
#include <netinet/in.h>
#if defined(__APPLE__)
#include <sys/random.h> /* getentropy */
#endif
#if defined(__APPLE__) || defined(__FreeBSD__)
#define ALANG_KQUEUE 1
#include <sys/event.h>
#else
#include <sys/epoll.h>
#endif
#include <time.h>
#include <unwind.h>
#include <unistd.h>

/* Under ThreadSanitizer (ALANG_SANITIZE=thread) every fiber switch is announced to TSan, so it
 * tracks each task's stack and the happens-before edge a switch makes (A13). */
#if defined(__has_feature)
#if __has_feature(thread_sanitizer)
#define ALANG_TSAN 1
#include <sanitizer/tsan_interface.h>
#endif
#endif
/* Under AddressSanitizer (ALANG_SANITIZE=address) every fiber switch is announced to ASan too, so
 * it knows which stack is running: otherwise a noreturn call or an unwind on a fiber stack finds
 * it outside the thread's stack ("ASan is ignoring requested __asan_handle_no_return"). */
#if defined(__has_feature)
#if __has_feature(address_sanitizer)
#define ALANG_ASAN 1
#include <sanitizer/asan_interface.h>
#include <sanitizer/common_interface_defs.h>
#endif
#endif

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

/* ---- locks ---------------------------------------------------------------------------- */
/* All runtime waits use spinlocks: a task parks while holding one, and its worker releases it
 * once the task's context is saved (A15). */
typedef struct { _Atomic int v; } Lock;
static void lock(Lock *l) {
    for (int n = 0; atomic_exchange_explicit(&l->v, 1, memory_order_acquire); n++)
        if (n > 100) sched_yield();
}
static void unlock(Lock *l) { atomic_store_explicit(&l->v, 0, memory_order_release); }

/* ---- objects -------------------------------------------------------------------------- */
typedef struct { uint32_t rc; uint16_t tag : 14, mut : 1, shared : 1; uint16_t arity; } Hdr;
/* Runtime object tags, from emit.rs's FIRST_RESERVED_TAG up; constructor tags are below. `tag` has
 * 14 bits, so 2 more fit after T_TLS (0x3FFD). */
enum { T_STR = 0x3FF0, T_FLOAT, T_ARRAY, T_REF, T_CLOSURE, T_TASK, T_SCOPE, T_CHAN, T_MUTEX, T_CONT, T_BYTES, T_CONN, T_LISTENER, T_TLS };
/* A continuation (V7, H34): defined with the handlers, below. */
typedef struct ContO ContO;
typedef struct { Hdr h; W f[]; } Ctor;
typedef struct { Hdr h; int64_t len; char b[]; } Str;
typedef struct { Hdr h; double x; } Flt;
typedef struct { Hdr h; int64_t len; unsigned char b[]; } Byt;
/* An array (P2). Its layout, fixed when it is made, is in `h.arity` (unused otherwise for an
 * array): ARR_WORDS holds one word per element in `buf`; ARR_BITS, an (Array Bool) made by
 * array-new, holds element i at bit i & 7 of byte i >> 3 of `buf` (1 = true), and so holds no
 * references. ARR_U32 (P4), an (Array Char) made by array-new, holds element i as the uint32_t
 * code point at buf + 4*i, and so holds no references. `cap` counts elements in every layout.
 * emit.rs hard-codes `len` at +8, `cap` at +16, `buf` at +24 and the layout as the u16 at +6
 * (tests/rt/arrays.c pins them). Every element
 * access goes through arr_load/arr_store or branches on the layout itself. In the last byte of a
 * packed buffer, the bits at and past `len` are unspecified: nothing may read them. */
enum { ARR_WORDS = 0, ARR_BITS = 1, ARR_U32 = 2 };
typedef struct { Hdr h; int64_t len, cap; void *buf; } Arr;
typedef struct { Hdr h; W v; } RefO;
typedef struct { Hdr h; void *fn; W c[]; } Clo;
/* Task handles and scopes are born shared (A6), with arity 0: rt_dec frees them by tag. */
typedef struct Task Task;
typedef struct { Task *head, *tail; } WaitQ;
typedef struct Fault Fault;
/* A task's handle. `task` is the running task (NULL once it has ended); `result` (TS_VALUE) or
 * `fault` (TS_FAULTED) is owned once published. */
enum { TS_RUNNING, TS_VALUE, TS_CANCELLED, TS_FAULTED };
typedef struct { Hdr h; Lock lock; int state; W result; Fault *fault; Task *task; WaitQ waiters; } TaskO;
/* A group of tasks (C4 plan, B8): a scope, or the tasks of a timeout or race. `kids` are its
 * running tasks (Task.gnext/gprev). `owner` waits for them while `waiting` is set. Once
 * `cancelled`, its tasks are cancelled, new ones included (R16); once `closing`, its owner is
 * leaving it. `first` is the Task.gidx of the first task to end (-1: none yet), `fault` the first
 * fault (owned) and `suppressed` how many later ones it stands for. `handles` are a timeout's or
 * race's task handles (owned; 0 if unused). Once `abandoned` (a dropped continuation's scope that
 * could not wait, H29), nobody waits for its tasks and `owner` may be gone. `host` is the fiber
 * the owner opened it on, which counts the scope while its fault is not yet raised (Fiber.sfaults,
 * N7a). All under `lock`. */
enum { G_SCOPE, G_TIMEOUT, G_RACE };
struct Fiber;
typedef struct {
    Hdr h; Lock lock;
    int kind, open, waiting, cancelled, closing, first, abandoned;
    int64_t pending;
    Task *owner, *kids;
    struct Fiber *host;
    Fault *fault;
    int64_t suppressed;
    W handles[2];
} ScopeO;
/* A channel: a ring buffer of `len` values from `buf[head]` (`bcap` slots), `receivers` tasks
 * registered in recv (R7), and the tasks parked in send and recv. */
typedef struct {
    Hdr h; Lock lock; int64_t cap; W *buf; int64_t head, len, bcap; int closed; int64_t receivers;
    WaitQ senders, recvs;
} ChanO;
typedef struct { Hdr h; Lock lock; int held; WaitQ waiters; W v; } MutexO;
/* A socket (N4): a Conn or a Listener, or (N6) a TlsConn (T_TLS). Born shared (atomic RC), like a
 * Mutex: it may cross tasks. Every syscall on `fd` happens under `lock`, so tcp-close never races a
 * read on a reused descriptor (plan A15). `rwait` (a reader or accepter) and `wwait` (a writer, or
 * the connecter of a half-made conn) are set only while that task is parked (plan A14); whoever
 * wakes it clears them. `writer` is the task whose tcp-write holds the write slot, from the write's
 * start until it returns, by any exit, a cancellation's unwind included (A14, refined at Task 13):
 * a second writer is Busy even while the first is woken but not yet run. A read or an accept is
 * Busy only while another is parked (`rwait`). `slot` is its index in the poller's table (plan A5).
 * The addresses are cached when it is made, so a closed socket still reports them (plan A2). A
 * TlsConn's `tls` is its AlangTls (owned; every call on it is under `lock`) and `sni` the server
 * name it was made for (malloc'd, NUL-terminated); both NULL for a Conn or a Listener. They are
 * fields in every build, so the object code is the same with or without ALANG_TLS. */
typedef struct {
    Hdr h; Lock lock; int fd; int closed;
    Task *rwait, *wwait;
    Task *writer;             /* under lock */
    int registered;           /* epoll: added once, then re-armed with MOD */
    uint32_t slot, gen;       /* its poller slot, and that slot's generation */
    struct sockaddr_storage local, peer;
    void *tls;                /* AlangTls *, under lock */
    char *sni;
} SockO;
static _Atomic int64_t socks_open; /* open descriptors, for ALANG_CHECK_LEAKS (plan A21) */
static void sock_destroy(SockO *s);
#define HDR(w) ((Hdr *)(intptr_t)(w))
#define AS(T, w) ((T *)(intptr_t)(w))
#define MAX_ALLOC 100000000LL

/* ---- tables the compiler emits -------------------------------------------------------- */
/* ALANG_FMT_TEST builds the runtime without a program, for tests/native.rs's `fmt_float` driver
 * and the C programs in tests/rt: the tables are empty and `main` is left out. */
/* A canonical function's C-callable wrapper (L1 A6): its value on an owned word. */
typedef W (*CanonFn)(W);
#ifdef ALANG_FMT_TEST
static const char *const alang_ctor_names[1];
static const CanonFn alang_ctor_canon[1];
static const char *const alang_ctor_via[1];
static const int64_t alang_canon_count = 0;
static const int32_t alang_prelude_ctors[28];
static const int64_t alang_fun_count = 0;
static const char *const alang_fun_defs[1];
static const char *const alang_effect_names[1];
static const char *const *const alang_effect_ops[1];
static const int64_t alang_effect_count = 0;
W alang_entry(void) { abort(); }
void alang_resume(void) { abort(); }
/* tests/rt/handlers.c applies closures itself. */
#ifndef ALANG_OWN_APPLY
W alang_apply(W c, W a) { (void)c; (void)a; abort(); }
W alang_apply_at(int32_t fid, W c, W a) { (void)fid; (void)c; (void)a; abort(); }
#else
W alang_apply(W c, W a);
W alang_apply_at(int32_t fid, W c, W a);
#endif
#else
extern const char *const alang_ctor_names[];
extern const int32_t alang_ctor_arity[];
extern const int64_t alang_ctor_count;
/* Per constructor: its type's canonical function (or NULL), and the relative name of its
 * generate-via function that `show` prints (or NULL) (L1 A6, A7). */
extern const CanonFn alang_ctor_canon[];
extern const char *const alang_ctor_via[];
extern const int64_t alang_canon_count; /* 0: the walks are structural */
extern const int32_t alang_prelude_ctors[];
extern const char *const alang_fun_defs[];
extern const int64_t alang_fun_count;
extern W *const alang_global_vals[];
extern _Atomic int64_t *const alang_global_states[];
extern const int64_t alang_global_count;
extern W alang_entry(void);
extern W alang_apply(W c, W a); /* calls closure `c` on `a`, consuming both */
/* alang_apply for a primitive's callback: a continuation called there is blamed on `fid`, the
 * primitive's caller, as in the interpreter. */
extern W alang_apply_at(int32_t fid, W c, W a);
/* Each user effect's name, and its operations' names (V7, for messages). */
extern const char *const alang_effect_names[];
extern const char *const *const alang_effect_ops[];
extern const int64_t alang_effect_count;
/* `tailcc i64 (i64 k, i64 v)`, emitted: what calling a continuation calls (H34). C only takes
 * its address. */
extern void alang_resume(void);
#endif

/* ---- program output ------------------------------------------------------------------- */
/* Program output goes through this buffer, not stdio, and reaches fd 1 with write(2), which is
 * async-signal-safe: the stack-overflow handler can flush it before _exit. Write errors (a closed
 * pipe, a full disk) are ignored, as in the interpreter; SIGPIPE is ignored in main. */
static char obuf[1 << 16];
static volatile size_t olen; /* bytes of obuf to write; set after they are copied in */
static int out_tty;          /* stdout is a terminal: flush after every print */
/* One lock orders all program output (stdout buffer and stderr writes). */
static pthread_mutex_t out_mx = PTHREAD_MUTEX_INITIALIZER;
/* Locked (never unlocked) by whichever thread ends the process, a fault or `exit`: exactly one wins. */
static pthread_mutex_t end_mx = PTHREAD_MUTEX_INITIALIZER;

static void write_all(int fd, const char *b, size_t n) {
    while (n > 0) {
        ssize_t r = write(fd, b, n);
        if (r < 0 && errno == EINTR) continue;
        if (r <= 0) return;
        b += r;
        n -= (size_t)r;
    }
}
static void out_flush(void) {
    size_t n = olen;
    olen = 0;
    write_all(1, obuf, n);
}
static void out_write(const char *b, size_t n) {
    if (olen + n > sizeof obuf) out_flush();
    if (n >= sizeof obuf) { write_all(1, b, n); return; }
    memcpy(obuf + olen, b, n);
    olen += n;
}

/* ---- faults --------------------------------------------------------------------------- */
/* A fault prints `error[code]: message (in `def`)` and exits 101. The code always matches the
 * interpreter's. The blamed definition is best-effort: it is the definition of the function the
 * fault happened in (or `expr` for the entry, its lambdas and primitives' curry wrappers, and for
 * faults outside any function such as a failed allocation while freeing), which is usually but not
 * always the frame the interpreter reports. */
static const char *def_of(int32_t fid) {
    const char *d = (fid >= 0 && fid < alang_fun_count) ? alang_fun_defs[fid] : "";
    return *d ? d : "expr";
}
static void fault_head(const char *code) {
    pthread_mutex_lock(&end_mx);
    pthread_mutex_lock(&out_mx);
    out_flush();
    fprintf(stderr, "error[%s]: ", code);
}
static int32_t task_site(void);
static void yield_point(int32_t fid);
/* A fault in a spawned task also names where it was spawned (A8). */
__attribute__((noreturn)) static void fault_tail(int32_t fid) {
    int32_t site = task_site();
    if (site != INT32_MIN) fprintf(stderr, " (in `%s`) (in a task spawned in `%s`)\n", def_of(fid), def_of(site));
    else fprintf(stderr, " (in `%s`)\n", def_of(fid));
    fflush(stderr);
    _exit(101);
}

/* Prints the fault and ends the run at once: run-ending faults (C4 plan, B3), and faults with no
 * task to unwind. */
__attribute__((noreturn)) static void die_v(int32_t fid, const char *code, const char *fmt, va_list ap) {
    fault_head(code);
    vfprintf(stderr, fmt, ap);
    fault_tail(fid);
}
__attribute__((noreturn, format(printf, 3, 4)))
static void die(int32_t fid, const char *code, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    die_v(fid, code, fmt, ap);
}
/* A task-local fault: unwinds the current task (defined with the scheduler, below). */
__attribute__((noreturn, format(printf, 3, 4)))
void rt_fault(int32_t fid, const char *code, const char *fmt, ...);
#define OOM(fid) die((fid), "eval.out_of_memory", "the runtime ran out of memory")
#define INTERNAL(fid, msg) die((fid), "internal", "%s", (msg))

/* A task-local fault being unwound or stored in a task handle (C4 plan, B4). */
typedef struct Fault { const char *code; char *msg; size_t len; int32_t fid, site; } Fault;
static Fault *fault_new(const char *code, int32_t fid, int32_t site, const char *m, size_t n) {
    Fault *f = malloc(sizeof *f);
    char *b = malloc(n + 1);
    if (!f || !b) OOM(fid);
    memcpy(b, m, n);
    b[n] = 0;
    *f = (Fault){ code, b, n, fid, site };
    return f;
}
static Fault *fault_copy(const Fault *f) { return fault_new(f->code, f->fid, f->site, f->msg, f->len); }
static void fault_free(Fault *f) {
    if (f) {
        free(f->msg);
        free(f);
    }
}
/* Prints `msg (in `def`)[ (in a task spawned in `site`)]` after fault_head, and exits. */
__attribute__((noreturn)) static void fault_body(const Fault *f) {
    fwrite(f->msg, 1, f->len, stderr);
    if (f->site != INT32_MIN) fprintf(stderr, " (in `%s`) (in a task spawned in `%s`)\n", def_of(f->fid), def_of(f->site));
    else fprintf(stderr, " (in `%s`)\n", def_of(f->fid));
    fflush(stderr);
    _exit(101);
}

/* `f`, noting how many other faults were dropped in its favour (interpreter: with_suppressed). */
static Fault *with_suppressed(Fault *f, int64_t n) {
    if (n <= 0) return f;
    char tail[64];
    int k = snprintf(tail, sizeof tail, " (and %lld more fault(s) in other tasks)", (long long)n);
    char *m = realloc(f->msg, f->len + (size_t)k + 1);
    if (!m) OOM(f->fid);
    memcpy(m + f->len, tail, (size_t)k + 1);
    f->msg = m;
    f->len += (size_t)k;
    return f;
}
/* The same fault: one re-raised through `await` is not another one (interpreter: end_task).
 * Equality is by value, so identical faults from separate tasks are not counted either, in both
 * backends. Sites compare by definition name, the interpreter's granularity. */
static int same_site(int32_t a, int32_t b) {
    if (a == INT32_MIN || b == INT32_MIN) return a == b;
    return !strcmp(def_of(a), def_of(b));
}
static int fault_eq(const Fault *a, const Fault *b) {
    return !strcmp(a->code, b->code) && a->len == b->len && !memcmp(a->msg, b->msg, a->len) && a->fid == b->fid &&
           same_site(a->site, b->site);
}

__attribute__((noreturn)) void rt_unreachable(int32_t fid) {
    INTERNAL(fid, "reached code the type checker proved unreachable");
}

/* ---- allocation and reference counting ------------------------------------------------ */
/* ---- threads -------------------------------------------------------------------------- */
/* An item on compare_words' stack; `len` is its kind: CMP_PAIR compares a and b, CMP_LENGTHS
 * compares two arrays' lengths la and lb once their common elements compared equal,
 * CMP_RELEASE releases the two canonical values on top of the walk's held stack (L1 A6), and
 * CMP_LEAVE takes a pair of Refs or Arrays whose contents compared equal off the paths (A1). */
enum { CMP_PAIR, CMP_LENGTHS, CMP_RELEASE, CMP_LEAVE };
typedef struct { W a, b; int64_t la, lb; int len; } CItem;
typedef struct Worker Worker;
typedef struct Thr {
    W *dstack; size_t dsp, dcap;      /* rt_dec's work stack */
    CItem *cst; size_t csp, ccap;     /* compare_words' stack */
    W *mstack; size_t msp, mcap;      /* mark_shared's stack */
    _Atomic int64_t live;             /* objects allocated minus freed by this thread */
    Worker *worker;                   /* NULL off the worker threads */
    Task *stand_in;                   /* the current task off the workers: the retired root while
                                       * run_to_end releases the globals (H34) */
    struct Thr *next;                 /* the registry, for live_total */
} Thr;
static _Thread_local Thr thr_tls;
static Thr *_Atomic thr_list;
/* The calling thread's state. Never inlined, and opaque to the optimizer: a fiber may resume
 * on another thread, so a thread-local address must never be reused across a switch (A14). */
__attribute__((noinline)) static Thr *thr(void) {
    Thr *t = &thr_tls;
    __asm__ volatile("" : "+r"(t)::"memory");
    return t;
}
/* Every thread that runs runtime code registers once, before allocating. */
static void thr_register(void) {
    Thr *t = thr();
    t->next = atomic_load(&thr_list);
    while (!atomic_compare_exchange_weak(&thr_list, &t->next, t)) {}
}
static void live_add_to(Thr *t, int64_t d) {
    atomic_store_explicit(&t->live, atomic_load_explicit(&t->live, memory_order_relaxed) + d, memory_order_relaxed);
}
static void live_add(int64_t d) { live_add_to(thr(), d); }
static int64_t live_total(void) {
    int64_t n = 0;
    for (Thr *t = atomic_load(&thr_list); t; t = t->next) n += atomic_load_explicit(&t->live, memory_order_relaxed);
    return n;
}

static void *obj_new(int32_t fid, uint16_t tag, uint16_t arity, size_t bytes) {
    Hdr *h = malloc(bytes);
    if (!h) rt_fault(fid, "eval.out_of_memory", "allocating %zu bytes failed", bytes);
    h->rc = 1;
    h->tag = tag;
    h->mut = (tag == T_ARRAY || tag == T_REF || tag == T_CONT); /* a continuation is not sendable (U5) */
    h->shared = 0;
    h->arity = arity;
    live_add(1);
    return h;
}

/* rc of a shared object: compare-and-swap keeps the saturation rule exact. */
static void inc_shared(Hdr *h, uint64_t n) {
    uint32_t r = __atomic_load_n(&h->rc, __ATOMIC_RELAXED), nr;
    do {
        if (r == UINT32_MAX) return;
        uint64_t x = (uint64_t)r + n;
        nr = x >= UINT32_MAX ? UINT32_MAX : (uint32_t)x;
    } while (!__atomic_compare_exchange_n(&h->rc, &r, nr, 1, __ATOMIC_RELAXED, __ATOMIC_RELAXED));
}
/* Whether this dec dropped the last reference. */
static int dec_shared(Hdr *h) {
    uint32_t r = __atomic_load_n(&h->rc, __ATOMIC_RELAXED);
    do {
        if (r == UINT32_MAX) return 0;
    } while (!__atomic_compare_exchange_n(&h->rc, &r, r - 1, 1, __ATOMIC_ACQ_REL, __ATOMIC_RELAXED));
    return r == 1;
}

/* Counts saturate at UINT32_MAX: the object becomes immortal. */
static void inc_by(W w, uint64_t n) {
    if (!IS_PTR(w) || n == 0) return;
    Hdr *h = HDR(w);
    if (h->shared) {
        inc_shared(h, n);
        return;
    }
    if (h->rc == UINT32_MAX) return;
    uint64_t r = (uint64_t)h->rc + n;
    h->rc = r >= UINT32_MAX ? UINT32_MAX : (uint32_t)r;
}

void rt_inc(W w) { inc_by(w, 1); }

static void dpush(Thr *t, W w) {
    if (!IS_PTR(w)) return;
    if (t->dsp == t->dcap) {
        t->dcap = t->dcap ? t->dcap * 2 : 1024;
        t->dstack = realloc(t->dstack, t->dcap * sizeof(W));
        if (!t->dstack) OOM(-1);
    }
    t->dstack[t->dsp++] = w;
}

static int cont_zero(ContO *k);
static void rt_dec_free(Hdr *h);
/* Drops a reference; objects that reach zero are freed, then their children, iteratively. The
 * fast path (the count stays above zero) never touches the thread state, and it is kept apart
 * from the freeing loop so that it compiles without a stack frame, like rt_inc. */
void rt_dec(W w) {
    if (!IS_PTR(w)) return;
    Hdr *h = HDR(w);
    if (h->shared ? !dec_shared(h) : (h->rc == UINT32_MAX || --h->rc != 0)) return;
    rt_dec_free(h);
}

/* Frees `h`, whose count reached zero, then the children that reach zero, iteratively. A
 * suspended continuation that reaches zero is not freed but queued for its unwind-drop (H29). */
static __attribute__((noinline)) void rt_dec_free(Hdr *h) {
    Thr *t = thr(); /* nothing below parks */
    size_t base = t->dsp;
    for (;;) {
        switch (h->tag) {
        case T_STR:
        case T_BYTES:
        case T_FLOAT: break;
        case T_ARRAY: {
            Arr *a = (Arr *)h;
            if (h->arity == ARR_WORDS)
                for (int64_t i = 0; i < a->len; i++) dpush(t, ((W *)a->buf)[i]);
            free(a->buf);
            break;
        }
        case T_REF: dpush(t, ((RefO *)h)->v); break;
        case T_CLOSURE:
            for (int i = 0; i < h->arity; i++) dpush(t, ((Clo *)h)->c[i]);
            break;
        case T_TASK: {
            TaskO *o = (TaskO *)h;
            if (o->state == TS_VALUE) dpush(t, o->result);
            else if (o->state == TS_FAULTED) fault_free(o->fault);
            break;
        }
        case T_SCOPE: {
            ScopeO *g = (ScopeO *)h;
            fault_free(g->fault);
            for (int i = 0; i < 2; i++)
                if (g->handles[i]) dpush(t, g->handles[i]);
            break;
        }
        case T_CHAN: {
            ChanO *c = (ChanO *)h;
            for (int64_t i = 0; i < c->len; i++) dpush(t, c->buf[(c->head + i) % c->bcap]);
            free(c->buf);
            break;
        }
        case T_MUTEX: dpush(t, ((MutexO *)h)->v); break;
        case T_CONN:
        case T_LISTENER:
        case T_TLS: sock_destroy((SockO *)h); break;
        case T_CONT:
            if (cont_zero((ContO *)h)) goto next; /* kept until its drop has run */
            break;
        default:
            for (int i = 0; i < h->arity; i++) dpush(t, ((Ctor *)h)->f[i]);
        }
        free(h);
        live_add_to(t, -1);
    next:
        for (;;) {
            if (t->dsp == base) return;
            h = HDR(t->dstack[--t->dsp]);
            if (!(h->shared ? !dec_shared(h) : (h->rc == UINT32_MAX || --h->rc != 0))) break;
        }
    }
}

/* Marks everything reachable from `w` as shared (iteratively, with its own stack). Invariant:
 * everything reachable from a shared object is shared. Task, scope, channel and mutex objects
 * are born shared and have no children to walk. */
static void mpush(Thr *t, W w) {
    if (!IS_PTR(w) || HDR(w)->shared) return;
    if (t->msp == t->mcap) {
        t->mcap = t->mcap ? t->mcap * 2 : 1024;
        t->mstack = realloc(t->mstack, t->mcap * sizeof(W));
        if (!t->mstack) OOM(-1);
    }
    t->mstack[t->msp++] = w;
}
static void mark_shared(W w) {
    Thr *t = thr();
    size_t base = t->msp;
    mpush(t, w);
    while (t->msp > base) {
        Hdr *h = HDR(t->mstack[--t->msp]);
        if (h->shared) continue;
        h->shared = 1;
        switch (h->tag) {
        case T_STR:
        case T_BYTES:
        case T_FLOAT:
        case T_TASK:
        case T_SCOPE:
        case T_CHAN:
        case T_MUTEX:
        case T_CONN:
        case T_LISTENER:
        case T_TLS:
        case T_CONT: break; /* never reached: a continuation is never shared */
        case T_ARRAY: {
            Arr *a = (Arr *)h;
            if (h->arity == ARR_WORDS) /* a packed array holds no references */
                for (int64_t i = 0; i < a->len; i++) mpush(t, ((W *)a->buf)[i]);
            break;
        }
        case T_REF: mpush(t, ((RefO *)h)->v); break;
        case T_CLOSURE:
            for (int i = 0; i < h->arity; i++) mpush(t, ((Clo *)h)->c[i]);
            break;
        default:
            for (int i = 0; i < h->arity; i++) mpush(t, ((Ctor *)h)->f[i]);
        }
    }
}

/* ---- constructors, closures, fields, switches ----------------------------------------- */
W rt_alloc_ctor(int32_t fid, int32_t tag, int64_t n) {
    return (W)(intptr_t)obj_new(fid, (uint16_t)tag, (uint16_t)n, sizeof(Hdr) + (size_t)n * sizeof(W));
}
void rt_init_field(W o, int64_t i, W v) {
    AS(Ctor, o)->f[i] = v;
    if (IS_PTR(v) && HDR(v)->mut) HDR(o)->mut = 1;
}

/* Prelude constructors, in alang-lower's PreludeCtor order. */
enum {
    P_NONE, P_SOME, P_LEFT, P_RIGHT, P_PAIR, P_OK, P_ERR, P_NOT_FOUND, P_PERMISSION_DENIED,
    P_ALREADY_EXISTS, P_IS_DIRECTORY, P_OTHER, P_FILE_INFO, P_REFUSED, P_RESET, P_UNREACHABLE,
    P_HOST_NOT_FOUND, P_ADDR_IN_USE, P_NOT_ALLOWED, P_CLOSED, P_BUSY, P_NET_OTHER, P_TLS_NET,
    P_BAD_CERT, P_NAME_MISMATCH, P_EXPIRED, P_UNTRUSTED_ROOT, P_HANDSHAKE
};
static W mk_ctor0(int p) { return mk_imm(K_CTOR, (uint64_t)alang_prelude_ctors[p]); }
/* Takes ownership of `a`. */
static W mk_ctor1(int32_t fid, int p, W a) {
    W o = rt_alloc_ctor(fid, alang_prelude_ctors[p], 1);
    rt_init_field(o, 0, a);
    return o;
}

W rt_alloc_closure(int32_t fid, void *fn, int64_t n) {
    Clo *c = obj_new(fid, T_CLOSURE, (uint16_t)n, sizeof(Clo) + (size_t)n * sizeof(W));
    c->fn = fn;
    return (W)(intptr_t)c;
}
void rt_init_capture(W o, int64_t i, W v) {
    AS(Clo, o)->c[i] = v;
    if (IS_PTR(v) && HDR(v)->mut) HDR(o)->mut = 1;
}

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

static void *cont_fn(int32_t fid);
/* rt_closure_fn's other cases, out of line, so that its closure path stays a leaf with no frame,
 * as before V7: every call of a closure goes through it (H34, H36). */
static __attribute__((noinline, cold)) void *closure_fn_slow(int32_t fid, W c) {
    if (IS_PTR(c) && HDR(c)->tag == T_CONT) return cont_fn(fid);
    INTERNAL(fid, "calling a non-closure");
}
/* The function to call `c` with: a closure's own (tested first), or alang_resume for a
 * continuation (H34). */
void *rt_closure_fn(int32_t fid, W c) {
    if (__builtin_expect(IS_PTR(c) && HDR(c)->tag == T_CLOSURE, 1)) return AS(Clo, c)->fn;
    return closure_fn_slow(fid, c);
}

int64_t rt_ctor_tag(int32_t fid, W w) {
    if (IS_PTR(w) && HDR(w)->tag < T_STR) return HDR(w)->tag;
    if (!IS_PTR(w) && !IS_INT(w) && imm_kind(w) == K_CTOR) return (int64_t)imm_payload(w);
    INTERNAL(fid, "switch-tag on a non-constructor");
}

/* An Int's value, a Char's scalar value, or a Bool's 0/1. */
int64_t rt_payload(W w) { return IS_INT(w) ? int_of(w) : (int64_t)imm_payload(w); }

/* ---- strings and floats --------------------------------------------------------------- */
/* Not limited by MAX_ALLOC: like the interpreter, only string-append, array-new and array-push
 * are (and among Bytes, bytes-append, bytes-from-array and bytes-to-array). */
static W mk_str(int32_t fid, const char *b, int64_t n) {
    Str *s = obj_new(fid, T_STR, 0, sizeof(Str) + (size_t)n + 1);
    s->len = n;
    memcpy(s->b, b, (size_t)n);
    s->b[n] = 0;
    return (W)(intptr_t)s;
}
W rt_str_lit(int32_t fid, const char *b, int64_t n) { return mk_str(fid, b, n); }

/* Bytes: immutable, so sendable; no trailing NUL (the data may hold NULs). */
static W mk_bytes(int32_t fid, const void *b, int64_t n) {
    Byt *s = obj_new(fid, T_BYTES, 0, sizeof(Byt) + (size_t)n);
    s->len = n;
    if (n) memcpy(s->b, b, (size_t)n);
    return (W)(intptr_t)s;
}
W rt_bytes_lit(int32_t fid, const char *b, int64_t n) { return mk_bytes(fid, b, n); }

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
static Byt *want_bytes(int32_t fid, W w) {
    if (!IS_PTR(w) || HDR(w)->tag != T_BYTES) INTERNAL(fid, "expected Bytes");
    return AS(Byt, w);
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
/* Bitwise operations on the 63-bit two's-complement value (B1). `mk_int` drops bit 63, so a
 * left shift wraps within the 63 bits like `*`. `>>` on a negative int64_t is arithmetic under
 * clang (implementation-defined in C; `int_of` relies on it too). */
#define INT_BITS ((1ULL << 63) - 1)
W rt_p_bit_and(int32_t fid, W a, W b) { return mk_int(want_int(fid, a) & want_int(fid, b)); }
W rt_p_bit_or(int32_t fid, W a, W b) { return mk_int(want_int(fid, a) | want_int(fid, b)); }
W rt_p_bit_xor(int32_t fid, W a, W b) { return mk_int(want_int(fid, a) ^ want_int(fid, b)); }
W rt_p_bit_not(int32_t fid, W a) { return mk_int(~want_int(fid, a)); }
W rt_p_bit_count(int32_t fid, W a) { return mk_int(__builtin_popcountll((uint64_t)want_int(fid, a) & INT_BITS)); }
static unsigned shift_amount(int32_t fid, W b) {
    int64_t k = want_int(fid, b);
    if (k < 0 || k > 62) rt_fault(fid, "int.bad_shift", "shift amount %lld is outside 0..=62", (long long)k);
    return (unsigned)k;
}
W rt_p_shift_left(int32_t fid, W b, W a) {
    int64_t x = want_int(fid, a);
    return mk_int((int64_t)((uint64_t)x << shift_amount(fid, b)));
}
W rt_p_shift_right(int32_t fid, W b, W a) {
    int64_t x = want_int(fid, a);
    return mk_int(x >> shift_amount(fid, b));
}
W rt_p_shift_right_logical(int32_t fid, W b, W a) {
    int64_t x = want_int(fid, a);
    return mk_int((int64_t)(((uint64_t)x & INT_BITS) >> shift_amount(fid, b)));
}

W rt_p_print(int32_t fid, W s) {
    yield_point(fid);
    Str *x = want_str(fid, s);
    pthread_mutex_lock(&out_mx);
    out_write(x->b, (size_t)x->len);
    if (out_tty) out_flush();
    pthread_mutex_unlock(&out_mx);
    return UNIT;
}
W rt_p_println(int32_t fid, W s) {
    yield_point(fid);
    Str *x = want_str(fid, s);
    pthread_mutex_lock(&out_mx);
    out_write(x->b, (size_t)x->len);
    out_write("\n", 1);
    if (out_tty) out_flush();
    pthread_mutex_unlock(&out_mx);
    return UNIT;
}
static void err_write(const char *b, size_t n) {
    pthread_mutex_lock(&out_mx);
    out_flush(); /* keep stdout and stderr in program order */
    write_all(2, b, n);
    pthread_mutex_unlock(&out_mx);
}
W rt_p_eprint(int32_t fid, W s) {
    yield_point(fid);
    Str *x = want_str(fid, s);
    err_write(x->b, (size_t)x->len);
    return UNIT;
}
W rt_p_eprintln(int32_t fid, W s) {
    yield_point(fid);
    Str *x = want_str(fid, s);
    pthread_mutex_lock(&out_mx);
    out_flush();
    write_all(2, x->b, (size_t)x->len);
    write_all(2, "\n", 1);
    pthread_mutex_unlock(&out_mx);
    return UNIT;
}
/* The process status for `(exit n)`: n when it fits a status byte (0..=255), otherwise 255. A
 * status is only 8 bits, so passing n through would make `(exit 256)` look like success. */
static int exit_status(int64_t n) { return n >= 0 && n <= 255 ? (int)n : 255; }
W rt_p_exit(int32_t fid, W n) {
    int64_t code = want_int(fid, n);
    pthread_mutex_lock(&end_mx);
    pthread_mutex_lock(&out_mx);
    out_flush();
    _exit(exit_status(code));
}

/* ---- fibers ---------------------------------------------------------------------------- */
/* A fiber's context is its saved stack pointer; ctx_switch saves the callee-saved registers on
 * the current stack, stores sp in *save, switches to `to` and restores the registers saved there.
 * fiber_start (a task's fiber) and body_start (a handled body's fiber, V7), a fiber's outermost
 * frame, say in their CFI that their return address is undefined: the end of the stack, for the
 * unwinder. */
void ctx_switch(void **save, void *to);
void fiber_start(void);
void fiber_main(void *arg);
void body_start(void);
void body_main(void *arg);
#ifdef __APPLE__
#define ASM_SYM(x) "_" #x
#else
#define ASM_SYM(x) #x
#endif
#ifdef MAP_NORESERVE
#define MAP_NORESERVE_ MAP_NORESERVE
#else
#define MAP_NORESERVE_ 0
#endif
#if defined(__aarch64__)
__asm__(".text\n.p2align 2\n.globl " ASM_SYM(ctx_switch) "\n" ASM_SYM(ctx_switch) ":\n"
        "  sub sp, sp, #160\n"
        "  stp x19, x20, [sp, #0]\n  stp x21, x22, [sp, #16]\n  stp x23, x24, [sp, #32]\n"
        "  stp x25, x26, [sp, #48]\n  stp x27, x28, [sp, #64]\n  stp x29, x30, [sp, #80]\n"
        "  stp d8, d9, [sp, #96]\n  stp d10, d11, [sp, #112]\n  stp d12, d13, [sp, #128]\n  stp d14, d15, [sp, #144]\n"
        "  mov x2, sp\n  str x2, [x0]\n  mov sp, x1\n"
        "  ldp x19, x20, [sp, #0]\n  ldp x21, x22, [sp, #16]\n  ldp x23, x24, [sp, #32]\n"
        "  ldp x25, x26, [sp, #48]\n  ldp x27, x28, [sp, #64]\n  ldp x29, x30, [sp, #80]\n"
        "  ldp d8, d9, [sp, #96]\n  ldp d10, d11, [sp, #112]\n  ldp d12, d13, [sp, #128]\n  ldp d14, d15, [sp, #144]\n"
        "  add sp, sp, #160\n  ret\n"
        ".globl " ASM_SYM(fiber_start) "\n" ASM_SYM(fiber_start) ":\n"
        "  .cfi_startproc\n  .cfi_undefined x30\n"
        "  mov x0, x19\n  bl " ASM_SYM(fiber_main) "\n  brk #1\n"
        "  .cfi_endproc\n"
        ".globl " ASM_SYM(body_start) "\n" ASM_SYM(body_start) ":\n"
        "  .cfi_startproc\n  .cfi_undefined x30\n"
        "  mov x0, x19\n  bl " ASM_SYM(body_main) "\n  brk #1\n"
        "  .cfi_endproc\n");
#elif defined(__x86_64__)
__asm__(".text\n.globl " ASM_SYM(ctx_switch) "\n" ASM_SYM(ctx_switch) ":\n"
        "  pushq %rbp\n  pushq %rbx\n  pushq %r12\n  pushq %r13\n  pushq %r14\n  pushq %r15\n"
        "  movq %rsp, (%rdi)\n  movq %rsi, %rsp\n"
        "  popq %r15\n  popq %r14\n  popq %r13\n  popq %r12\n  popq %rbx\n  popq %rbp\n  ret\n"
        ".globl " ASM_SYM(fiber_start) "\n" ASM_SYM(fiber_start) ":\n"
        "  .cfi_startproc\n  .cfi_undefined rip\n"
        "  movq %r12, %rdi\n  call " ASM_SYM(fiber_main) "\n  ud2\n"
        "  .cfi_endproc\n"
        ".globl " ASM_SYM(body_start) "\n" ASM_SYM(body_start) ":\n"
        "  .cfi_startproc\n  .cfi_undefined rip\n"
        "  movq %r12, %rdi\n  call " ASM_SYM(body_main) "\n  ud2\n"
        "  .cfi_endproc\n");
#else
#error "alang native fibers support aarch64 and x86_64"
#endif

#define ROOT_STACK ((size_t)1 << 30)  /* the root task: main's depth is unchanged (A1) */
#define TASK_STACK ((size_t)64 << 20) /* a spawned task (A1) */
#define STACK_POOL 64
#define ROOT_POOL 4 /* root-size body stacks (H34): a `handle` in a loop in main maps none */
typedef struct Stack {
    char *base;
    size_t size;
    struct Stack *next;
} Stack;
static Stack *stack_pool, *root_pool;
static int stack_pooled, root_pooled;
static pthread_mutex_t stack_mx = PTHREAD_MUTEX_INITIALIZER;

/* The initial frame of a new fiber: its first switch "returns" into `entry` (fiber_start or
 * body_start) with `arg` in a callee-saved register (x19 / r12), which it passes to fiber_main or
 * body_main. */
#if defined(__aarch64__)
static void *fiber_init(Stack *s, void *arg, void (*entry)(void)) {
    uint64_t *sp = (uint64_t *)(((uintptr_t)(s->base + s->size) & ~(uintptr_t)15) - 160);
    memset(sp, 0, 160);
    sp[0] = (uint64_t)(uintptr_t)arg;    /* x19 */
    sp[11] = (uint64_t)(uintptr_t)entry; /* x30 */
    return sp;
}
#else
/* ctx_switch's `ret` pops the entry's address and leaves rsp % 16 == 0 (the aligned top), so the
 * entry's call enters fiber_main with rsp % 16 == 8, as the SysV ABI requires. */
static void *fiber_init(Stack *s, void *arg, void (*entry)(void)) {
    uint64_t *sp = (uint64_t *)((uintptr_t)(s->base + s->size) & ~(uintptr_t)15);
    *--sp = (uint64_t)(uintptr_t)entry;
    *--sp = 0; /* rbp */
    *--sp = 0; /* rbx */
    *--sp = (uint64_t)(uintptr_t)arg; /* r12 */
    *--sp = 0; /* r13 */
    *--sp = 0; /* r14 */
    *--sp = 0; /* r15 */
    return sp;
}
#endif

/* A stack of `size` bytes with a PROT_NONE guard page at its low end; the OS commits pages as they
 * are touched. Task-size and root-size stacks come from their pool when it has one; the two sizes
 * are pooled apart. A failed mapping is blamed on `fid` and names `what`. */
static Stack *stack_take(size_t size, int32_t fid, const char *what) {
    if (size == TASK_STACK || size == ROOT_STACK) {
        Stack **pool = size == TASK_STACK ? &stack_pool : &root_pool;
        pthread_mutex_lock(&stack_mx);
        Stack *p = *pool;
        if (p) {
            *pool = p->next;
            if (size == TASK_STACK) stack_pooled--; else root_pooled--;
        }
        pthread_mutex_unlock(&stack_mx);
        if (p) return p;
    }
    Stack *s = malloc(sizeof *s);
    if (!s) OOM(-1);
    s->base = mmap(NULL, size, PROT_READ | PROT_WRITE, MAP_PRIVATE | MAP_ANON | MAP_NORESERVE_, -1, 0);
    if (s->base == MAP_FAILED) rt_fault(fid, "eval.out_of_memory", "mapping a %s of %zu bytes failed", what, size);
    mprotect(s->base, (size_t)getpagesize(), PROT_NONE);
    s->size = size;
    return s;
}
static Stack *stack_get(size_t size) { return stack_take(size, -1, "task stack"); }
static void stack_put(Stack *s) {
    if (s->size == TASK_STACK || s->size == ROOT_STACK) {
        int task = s->size == TASK_STACK;
        pthread_mutex_lock(&stack_mx);
        if (task ? stack_pooled < STACK_POOL : root_pooled < ROOT_POOL) {
            Stack **pool = task ? &stack_pool : &root_pool;
            s->next = *pool;
            *pool = s;
            if (task) stack_pooled++; else root_pooled++;
            s = NULL;
        }
        pthread_mutex_unlock(&stack_mx);
        if (!s) return;
    }
    munmap(s->base, s->size);
    free(s);
}

/* ---- work-stealing deque --------------------------------------------------------------- */
typedef struct DqArr { int64_t size; struct DqArr *old; _Atomic(void *) buf[]; } DqArr;
typedef struct { _Atomic int64_t top, bottom; _Atomic(DqArr *) arr; } Deque;
#define DQ_ABORT ((void *)1)

static DqArr *dq_arr(int64_t size, DqArr *old) {
    DqArr *a = malloc(sizeof *a + (size_t)size * sizeof(void *));
    if (!a) OOM(-1);
    a->size = size;
    a->old = old; /* kept until exit: a thief may still read it (A10) */
    return a;
}
static void dq_init(Deque *q, int64_t size) {
    atomic_init(&q->top, 0);
    atomic_init(&q->bottom, 0);
    atomic_init(&q->arr, dq_arr(size, NULL));
}
/* Owner only. */
static void dq_push(Deque *q, void *x) {
    int64_t b = atomic_load_explicit(&q->bottom, memory_order_relaxed);
    int64_t t = atomic_load_explicit(&q->top, memory_order_acquire);
    DqArr *a = atomic_load_explicit(&q->arr, memory_order_relaxed);
    if (b - t > a->size - 1) {
        DqArr *n = dq_arr(a->size * 2, a);
        for (int64_t i = t; i < b; i++)
            atomic_store_explicit(&n->buf[i % n->size], atomic_load_explicit(&a->buf[i % a->size], memory_order_relaxed), memory_order_relaxed);
        atomic_store_explicit(&q->arr, n, memory_order_release);
        a = n;
    }
    atomic_store_explicit(&a->buf[b % a->size], x, memory_order_relaxed);
    /* A release store, not a release fence and a relaxed store: the two order the same, but
     * ThreadSanitizer does not model standalone fences, so only this shows it the edge from the
     * pusher's writes to `x` to a thief's acquire load of `bottom`. */
    atomic_store_explicit(&q->bottom, b + 1, memory_order_release);
}
/* Owner only: the newest item, or NULL. */
static void *dq_take(Deque *q) {
    int64_t b = atomic_load_explicit(&q->bottom, memory_order_relaxed) - 1;
    DqArr *a = atomic_load_explicit(&q->arr, memory_order_relaxed);
    atomic_store_explicit(&q->bottom, b, memory_order_relaxed);
    atomic_thread_fence(memory_order_seq_cst);
    int64_t t = atomic_load_explicit(&q->top, memory_order_relaxed);
    void *x = NULL;
    if (t <= b) {
        x = atomic_load_explicit(&a->buf[b % a->size], memory_order_relaxed);
        if (t == b) {
            if (!atomic_compare_exchange_strong_explicit(&q->top, &t, t + 1, memory_order_seq_cst, memory_order_relaxed)) x = NULL;
            atomic_store_explicit(&q->bottom, b + 1, memory_order_relaxed);
        }
    } else {
        atomic_store_explicit(&q->bottom, b + 1, memory_order_relaxed);
    }
    return x;
}
/* Any thread: the oldest item, NULL when empty, or DQ_ABORT when it lost a race (retry). */
static void *dq_steal(Deque *q) {
    int64_t t = atomic_load_explicit(&q->top, memory_order_acquire);
    atomic_thread_fence(memory_order_seq_cst);
    int64_t b = atomic_load_explicit(&q->bottom, memory_order_acquire);
    if (t >= b) return NULL;
    DqArr *a = atomic_load_explicit(&q->arr, memory_order_acquire);
    void *x = atomic_load_explicit(&a->buf[t % a->size], memory_order_relaxed);
    if (!atomic_compare_exchange_strong_explicit(&q->top, &t, t + 1, memory_order_seq_cst, memory_order_relaxed)) return DQ_ABORT;
    return x;
}
static int dq_empty(Deque *q) {
    return atomic_load(&q->bottom) <= atomic_load(&q->top);
}

/* ---- scheduler ------------------------------------------------------------------------- */
/* Every program runs as the root task, a fiber on a 1 GiB stack, scheduled over `nworkers`
 * worker threads (ALANG_THREADS, default: the number of cores). The OS main thread only starts
 * the workers and waits for the root to retire. */

/* One of a task's fibers (V7, H34): its own (Task.main), or a handled body's (Handler.body).
 * Kept small, without padding: it is part of every Task (H36). */
typedef struct Fiber {
    struct _Unwind_Exception exc; /* each fiber unwinds with its own */
    uintptr_t catch_fp;           /* run_task's or body_run's frame: where an unwind of it stops */
    void *tsan;                   /* its TSan fiber (NULL without TSan) */
#ifdef ALANG_ASAN
    const void *asan_lo;          /* its stack's bounds, for ASan */
    size_t asan_size;
#endif
    int dropping;                 /* unwinding for a drop: DROP_DROP or DROP_ABANDON (H29) */
    _Atomic int sfaults;          /* N7a: scopes opened on it whose task faulted, not yet raised */
} Fiber;
/* A drop unwinds a dropped continuation's body in its owner (DROP_DROP); a drop whose owner has
 * ended abandons it in place (DROP_ABANDON): nothing drains or waits (H29). */
enum { DROP_NONE, DROP_DROP, DROP_ABANDON };
/* A `handle`'s record (H34), malloc'd. While attached it is on its task's chain (Task.handlers,
 * innermost first, through `parent`); while its body is suspended it is owned by a continuation.
 * Its side is the fiber that ran `handle` or last resumed the body: `parent`'s body fiber, or the
 * task's own when `parent` is NULL. `side` points at where that fiber's context is saved. */
typedef struct Handler {
    int64_t effect;          /* Program.effects index */
    int64_t n;               /* clauses */
    W *clauses;              /* owned, operation order (a copy: the emitter's alloca dies) */
    W ret;                   /* owned return clause, or 0 (the identity) */
    W body_thunk;            /* owned until body_run applies it */
    Fiber body;              /* the body's fiber */
    Stack *stack;            /* the body fiber's stack */
    void *sp;                /* the body fiber's initial context */
    void **side;
    struct Handler *parent;  /* the next handler out while attached */
    int status;              /* H_RETURN, H_PERFORM, H_UNWOUND, H_DROPPED */
    /* the message across a switch: a perform's operation, arguments (malloc'd) and
     * continuation, or the body's value */
    int64_t index, nargs;
    W *args;
    W k, value;
    /* A `within`'s record (N7a): its task, whether a deadline was armed (`tpos`: 1 + its slot in
     * the timer heap, under tlock), whether the deadline has passed, and whether it is the record
     * the task's expiry unwind stops at. */
    struct Task *wtask;
    size_t tpos;
    int armed, wtarget;
    _Atomic int expired;
} Handler;
enum { H_RETURN, H_PERFORM, H_UNWOUND, H_DROPPED };
/* Catch points (N7a) are handler records of these pseudo-effects, which no perform matches. The
 * thunk runs on the record's body fiber, so an unwind of it stops there (body_unwound), and a
 * captured continuation carries the record as it carries a handler. */
enum { EFF_CATCH = -1, EFF_WITHIN = -2 };
enum { K_SUSPENDED, K_RESUMED, K_DROPPING };
/* A continuation (T_CONT, mutable so never sendable): the suspended chain from `inner` (the
 * performing body's handler) out to `outer` (the handler it performed to), owned by the task that
 * captured it, which it keeps alive (Task.refs). `sp` is the performing body's context; `value`
 * the resumption's argument; `dnext` links it on a task's queued drops. */
struct ContO {
    Hdr h;
    struct Handler *outer, *inner;
    struct Task *owner;
    void *sp;
    int state, abandon;
    W value;
    struct ContO *dnext;
};

struct Task {
    void *sp;              /* saved context while switched out */
    Stack *stack;          /* NULL until the task first runs */
    uint64_t id;           /* the root is 0 */
    int32_t lock_depth;    /* with-mutex nesting (§4.4) */
    int32_t resume_fid;    /* V7: the function that called a continuation (rt_closure_fn) */
    const char *wait_what; /* while parked: what for, and where (deadlock reports) */
    int32_t wait_fid;
    Lock dlock;            /* V7: guards drops and ended: other tasks queue drops on a live owner */
    Task *wnext;           /* wait-queue link, under that queue's lock */
    WaitQ *inq;            /* the wait queue it is on, or NULL (under that queue's lock) */
    Task *rnext;           /* injection-queue link, under sched_mx: a lockless wake (cancel)
                            * may queue a task that a wait queue still holds */
    _Atomic int cancel;    /* cancellation requested (spec 6.1) */
    _Atomic int permit;    /* a wake arrived: the next park returns at once (plan B6) */
    _Atomic int parked;    /* switched out in park, and nobody has queued it yet */
    int32_t canon_depth;   /* canonical calls running one inside another (L1 A6; in padding) */
    size_t tpos;           /* 1 + its armed timer's index in the timer heap, or 0 (under tlock) */
    Lock rlock;            /* guards `receiving` for leave_channel */
    _Atomic int interrupts; /* N7a: its expired withins and faulted scopes, attached or not */
    W receiving;           /* the channel it is registered on as a receiver, or 0 */
    Task *gnext, *gprev;   /* its group's running tasks (ScopeO.kids), under the group's lock */
    int gidx;              /* its index in its group (a race's 0 or 1), for ScopeO.first */
    int ended;             /* V7: its last drop has run: later drops of its continuations abandon */
    W thunk;               /* owned until the task starts */
    W handle;              /* owned TaskO */
    W scope;               /* owned ScopeO it was spawned into */
    Task *parent;          /* the spawner, kept alive by `refs` (A12) */
    _Atomic int32_t refs;  /* 1 until retired, plus 1 per child and per continuation it owns */
    int32_t site;          /* fid of the spawn, for fault messages */
    Task *anext, *aprev;   /* the live-task list, in spawn order, under tasks_lock */
    int unw;               /* UNW_NONE, or what it is unwinding with */
    int captured;          /* V7: it has owned a continuation: other tasks may queue drops on it */
    Fault *fault;          /* UNW_FAULT's payload (owned) */
    W result;              /* a spawned task's value, owned until published */
    /* V7 (H34). The scheduler saves whichever fiber the task is on in `sp`. The V7 ints sit in
     * the padding above: a Task past 320 bytes makes spawning measurably slower (H36). */
    Fiber *fib;            /* the fiber it runs on */
    Fiber main;            /* its own fiber (its TSan fiber while it has a stack) */
    Handler *handlers;     /* the attached handlers, innermost first */
    ContO *_Atomic drops;  /* dropped continuations to unwind at its next drop point (H29) */
    ContO *drops_tail;
};
#if defined(__APPLE__) && defined(__LP64__)
#ifdef ALANG_ASAN
_Static_assert(sizeof(Task) <= 320 + 16, "a Task past 320 bytes, plus ASan's stack bounds");
#else
_Static_assert(sizeof(Task) <= 320, "a Task past 320 bytes makes spawning measurably slower (H36)");
#endif
#endif
/* UNW_EXPIRE (N7a): a `within`'s deadline passed; that within's record (Handler.wtarget) stops the
 * unwind, and every other catch point passes it. UNW_CANCEL is a cancellation, or the unwind to a
 * scope whose task faulted (the scope turns it into that fault). */
enum { UNW_NONE, UNW_CANCEL, UNW_FAULT, UNW_EXPIRE };
/* Wait queues, each under the lock of what it waits on. */
static void wq_push(WaitQ *q, Task *t) {
    t->wnext = NULL;
    t->inq = q;
    if (q->tail) q->tail->wnext = t; else q->head = t;
    q->tail = t;
}
static Task *wq_pop(WaitQ *q) {
    Task *t = q->head;
    if (t) {
        q->head = t->wnext;
        if (!q->head) q->tail = NULL;
        t->inq = NULL;
    }
    return t;
}
/* Removes `t` if it is still on `q` (a waker may have popped it already). Every wait loop calls
 * this once it has re-taken q's lock after a park, since wakes may be spurious (plan B6). */
static void wq_remove(WaitQ *q, Task *t) {
    if (t->inq != q) return;
    Task **p = &q->head, *prev = NULL;
    while (*p != t) {
        prev = *p;
        p = &(*p)->wnext;
    }
    *p = t->wnext;
    if (q->tail == t) q->tail = prev;
    t->inq = NULL;
}
/* The injection queue's links (rnext), under sched_mx. */
typedef struct { Task *head, *tail; } RunQ;
static void rq_push(RunQ *q, Task *t) {
    t->rnext = NULL;
    if (q->tail) q->tail->rnext = t; else q->head = t;
    q->tail = t;
}
static Task *rq_pop(RunQ *q) {
    Task *t = q->head;
    if (t) {
        q->head = t->rnext;
        if (!q->head) q->tail = NULL;
    }
    return t;
}

/* What a worker's scheduler does once its current task has switched out. */
enum { AFTER_NONE, AFTER_UNLOCK, AFTER_YIELD, AFTER_RETIRE };
struct Worker {
    int index;
    Deque dq;
    void *sched_sp;   /* the worker's own context, on its thread stack */
    Task *cur;
    int after;
    Lock *after_lock; /* for AFTER_UNLOCK */
    uint64_t rng;     /* victim choice (xorshift) */
    unsigned tick;
    Fiber sched;      /* the worker thread's own fiber: its TSan fiber and stack bounds */
    void *alt;        /* its signal stack (alt_stack): held here, so it stays reachable */
    Stack *body_stacks; /* cached task-size body stacks (H34), at most BODY_CACHE */
    int nbody;
};

/* Every context switch goes through here: the scheduler to a task (worker_main), a task back to
 * its scheduler (park, yield_now, fiber_end), and between a task's fibers (V7). `f` is the target
 * fiber, announced to the sanitizers; `last` when the running fiber is never resumed. */
static inline void switch_fiber(void **save, void *to, Fiber *f, int last) {
#ifdef ALANG_ASAN
    void *fake = NULL;
    /* A final switch skips its frames' epilogues: their poison is cleared now, since the stack
     * is pooled and reused. */
    if (last) __asan_handle_no_return();
    __sanitizer_start_switch_fiber(last ? NULL : &fake, f->asan_lo, f->asan_size);
#else
    (void)last;
#endif
#ifdef ALANG_TSAN
    __tsan_switch_to_fiber(f->tsan, 0);
#endif
    (void)f;
    ctx_switch(save, to);
#ifdef ALANG_ASAN
    __sanitizer_finish_switch_fiber(fake, NULL, NULL);
#endif
}
static void switch_to(void **save, void *to, Fiber *f) { switch_fiber(save, to, f, 0); }
/* A new fiber's first act: it is running now (ASan). */
static inline void fiber_entered(void) {
#ifdef ALANG_ASAN
    __sanitizer_finish_switch_fiber(NULL, NULL, NULL);
#endif
}
#ifdef ALANG_ASAN
/* The running thread's stack bounds, for its Fiber. */
static void asan_thread_stack(Fiber *f) {
    pthread_t me = pthread_self();
#if defined(__APPLE__)
    size_t n = pthread_get_stacksize_np(me);
    f->asan_lo = (char *)pthread_get_stackaddr_np(me) - n;
    f->asan_size = n;
#else
    pthread_attr_t a;
    void *lo = NULL;
    size_t n = 0;
    if (pthread_getattr_np(me, &a) != 0 || pthread_attr_getstack(&a, &lo, &n) != 0)
        die(-1, "internal", "cannot read a thread's stack bounds");
    pthread_attr_destroy(&a);
    f->asan_lo = lo;
    f->asan_size = n;
#endif
}
#endif
static Worker *workers;
static int nworkers;
static Task root_task;
/* The injection queue: wakes from threads that are not workers, and yields (A10). */
static pthread_mutex_t sched_mx = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t sched_cv = PTHREAD_COND_INITIALIZER;
static RunQ injected;               /* under sched_mx */
static _Atomic int injected_n;
static _Atomic int nidle;
static _Atomic int64_t pending;    /* armed timers and pool requests in flight (A11) */
static _Atomic int64_t tasks_alive; /* tasks not yet retired, the root included */
/* Expired withins the timer thread has popped but not yet finished with (timer_main): its
 * interrupt_wake may still drop a channel reference after the task itself has retired. */
static _Atomic int64_t expiring;
static _Atomic uint64_t next_id = 1;  /* spawned tasks' ids; the root is 0 */
/* The main thread waits on these for tasks_alive and expiring to reach 0. */
static pthread_mutex_t done_mx = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t done_cv = PTHREAD_COND_INITIALIZER;

/* Every wake pushes and then notifies an idle worker. The pusher's seq_cst read of `nidle`
 * pairs with an idling worker's seq_cst increment and recheck in next_task, so no wake is lost. */
static void notify(void) {
    if (atomic_load(&nidle) > 0) {
        pthread_mutex_lock(&sched_mx);
        pthread_cond_signal(&sched_cv);
        pthread_mutex_unlock(&sched_mx);
    }
}
static void inject(Task *t) {
    pthread_mutex_lock(&sched_mx);
    rq_push(&injected, t);
    atomic_fetch_add(&injected_n, 1);
    pthread_cond_signal(&sched_cv);
    pthread_mutex_unlock(&sched_mx);
}
/* Makes a task runnable: onto the calling worker's deque, or the injection queue. */
static void push_runnable(Task *t) {
    Worker *w = thr()->worker;
    if (w) {
        dq_push(&w->dq, t);
        atomic_thread_fence(memory_order_seq_cst);
        notify();
    } else {
        inject(t);
    }
}
/* Wakes `t` if it is parked, or makes its next park return at once (plan B6): exactly one of the
 * waker and the parking scheduler queues it. The caller holds a lock that `t` must take before it
 * can leave its wait, so `t` is alive. */
static void wake(Task *t) {
    atomic_store(&t->permit, 1);
    if (atomic_exchange(&t->parked, 0)) push_runnable(t);
}
/* Parks the current task; `l` (held) is released once its context is saved (A15). Wakes may be
 * spurious: the caller re-takes `l`, leaves its wait queue and re-checks its condition. */
static void park(Lock *l, const char *what, int32_t fid) {
    Worker *w = thr()->worker;
    Task *t = w->cur;
    t->wait_what = what;
    t->wait_fid = fid;
    w->after = AFTER_UNLOCK;
    w->after_lock = l;
    switch_to(&t->sp, w->sched_sp, &w->sched);
    t->wait_what = NULL; /* resumed, maybe on another worker: never reuse `w` (A14) */
    atomic_store(&t->permit, 0); /* consumed; whatever woke us is re-checked by the caller */
}
/* Puts the current task at the back of the injection queue and runs others. */
static void yield_now(void) {
    Worker *w = thr()->worker;
    w->after = AFTER_YIELD;
    Task *t = w->cur;
    switch_to(&t->sp, w->sched_sp, &w->sched);
}

static Task *take_injected(void) {
    if (atomic_load(&injected_n) == 0) return NULL;
    pthread_mutex_lock(&sched_mx);
    Task *t = rq_pop(&injected);
    if (t) atomic_fetch_sub(&injected_n, 1);
    pthread_mutex_unlock(&sched_mx);
    return t;
}
static Task *take_local(Worker *w) {
    if (nworkers == 1) { /* FIFO with one worker, so tasks run in spawn order (A10) */
        void *x;
        while ((x = dq_steal(&w->dq)) == DQ_ABORT) {}
        return x;
    }
    return dq_take(&w->dq);
}
static Task *steal(Worker *w) {
    for (int round = 0; round < 2 * nworkers; round++) {
        w->rng ^= w->rng << 13;
        w->rng ^= w->rng >> 7;
        w->rng ^= w->rng << 17;
        Worker *v = &workers[w->rng % (uint64_t)nworkers];
        if (v == w) continue;
        void *x = dq_steal(&v->dq);
        if (x && x != DQ_ABORT) return x;
    }
    return NULL;
}
static int all_queues_empty(void) {
    if (atomic_load(&injected_n) > 0) return 0;
    for (int i = 0; i < nworkers; i++)
        if (!dq_empty(&workers[i].dq)) return 0;
    return 1;
}
__attribute__((noreturn)) static void deadlock(void);
/* Takes a task to run, idling when there is none. The last worker to go idle declares a deadlock
 * if no queue holds a task and nothing is pending (A11). Every live task is then parked: a task in
 * transit is either in a queue, or held by a worker (which is not idle: a worker only idles once
 * its switched-out task is unlocked, injected or retired), or held by the timer thread or the
 * pool (which keep it pending until its wake is queued). `pending` is read before the queues are
 * rescanned, since a wake is queued before `pending` drops; and whoever drops `pending` notifies
 * an idle worker, which rechecks. */
static Task *next_task(Worker *w) {
    for (;;) {
        Task *t = NULL;
        if (++w->tick % 61 == 0) t = take_injected(); /* so the injection queue can't starve */
        if (!t) t = take_local(w);
        if (!t) t = take_injected();
        if (!t) t = steal(w);
        if (t) return t;
        pthread_mutex_lock(&sched_mx);
        if (atomic_fetch_add(&nidle, 1) + 1 == nworkers && atomic_load(&pending) == 0
            && all_queues_empty() && atomic_load(&tasks_alive) > 0)
            deadlock();
        if (all_queues_empty()) pthread_cond_wait(&sched_cv, &sched_mx);
        atomic_fetch_sub(&nidle, 1);
        pthread_mutex_unlock(&sched_mx);
    }
}

/* A timer or pool request has queued its task's wake: it is no longer pending. An idle worker
 * rechecks for deadlock, since the woken task may already have run and parked for good. */
static void pending_done(void) {
    atomic_fetch_sub(&pending, 1);
    notify();
}

/* The live-task list, in spawn order (ids increase), for deadlock reports. */
static Lock tasks_lock;
static Task *live_head, *live_tail;
static void live_list_add(Task *t) {
    lock(&tasks_lock);
    t->anext = NULL;
    t->aprev = live_tail;
    if (live_tail) live_tail->anext = t; else live_head = t;
    live_tail = t;
    unlock(&tasks_lock);
}
static void live_list_remove(Task *t) {
    lock(&tasks_lock);
    if (t->aprev) t->aprev->anext = t->anext; else live_head = t->anext;
    if (t->anext) t->anext->aprev = t->aprev; else live_tail = t->aprev;
    t->anext = t->aprev = NULL;
    unlock(&tasks_lock);
}

/* Every live task is parked (see next_task). Runs on a worker's scheduler context, holding
 * sched_mx, so there is no current task and fault_tail adds no task suffix. The text matches the
 * interpreter's: one line per parked task, in spawn order. */
__attribute__((noreturn)) static void deadlock(void) {
    fault_head("deadlock");
    fputs("every task is blocked:", stderr);
    lock(&tasks_lock);
    for (Task *t = live_head; t; t = t->anext) {
        if (!t->wait_what) continue;
        if (t == &root_task) fputs("\n  the main task", stderr);
        else fprintf(stderr, "\n  a task spawned in `%s`", def_of(t->site));
        fprintf(stderr, " waits for %s in `%s`", t->wait_what, def_of(t->wait_fid));
    }
    fault_tail(-1);
}

/* Drops one reference to `t`. A task that is freed drops the reference it held to its parent
 * (A12). The root is static and never freed. */
static void task_unref(Task *t) {
    while (t != &root_task && atomic_fetch_sub(&t->refs, 1) == 1) {
        Task *p = t->parent;
        free(t);
        t = p;
    }
}

/* The task's fiber is done: its stack goes back, a spawned task drops its own reference, and the
 * main thread may be waiting for it. */
static void retire(Task *t) {
#ifdef ALANG_TSAN
    __tsan_destroy_fiber(t->main.tsan);
#endif
    t->main.tsan = NULL;
    stack_put(t->stack);
    t->stack = NULL;
    live_list_remove(t);
    if (t != &root_task) task_unref(t);
    /* The decrement and broadcast must stay the last action: main may exit right after. */
    pthread_mutex_lock(&done_mx);
    atomic_fetch_sub(&tasks_alive, 1);
    pthread_cond_broadcast(&done_cv);
    pthread_mutex_unlock(&done_mx);
}

static void run_spawned(Task *t);
static void task_finish(Task *t);

/* ---- unwinding (C4 plan, B1) -------------------------------------------------------------- */
/* A task-local fault or a cancellation unwinds the task's running fiber with
 * _Unwind_ForcedUnwind: every frame's cleanup runs (alang landing pads, C cleanup attributes), and
 * at the first frame above the fiber's catch point (see unwind_stop) the task ends, or, on a
 * handled body's fiber (V7), the unwind goes on from the handler's side (body_unwound). A drop
 * unwinds a dropped continuation's body fibers the same way (H29, H34). */
/* tests/rt/{unwind,handlers}.c only: inspects the catch (then may replace what follows) */
static void (*on_caught)(Fiber *, _Unwind_Action, struct _Unwind_Context *);
__attribute__((noreturn)) static void fiber_end(Task *t);
__attribute__((noreturn)) static void body_unwound(Handler *h);
static Task *cur_task(void);
static int run_drops(Task *t);
/* Stops at the first frame above the fiber's catch_fp: run_task's frame pointer, or body_run's.
 * _Unwind_GetCFA is the frame's true CFA under libgcc, which stops at run_task's own frame (it has
 * no cleanups), and the frame's SP under libunwind (Apple, LLVM), which stops at fiber_main's: its
 * SP is run_task's CFA. Either way the catch is at a real frame with unwind info, before
 * fiber_start ends the stack (body_run, body_main and body_start likewise). The unwinder's own
 * frames stay on the fiber stack, which is retired with it. Reaching the end of the stack without
 * a match cannot happen; if it did, it is treated as caught. */
static _Unwind_Reason_Code unwind_stop(int version, _Unwind_Action actions, _Unwind_Exception_Class cls,
                                       struct _Unwind_Exception *e, struct _Unwind_Context *ctx, void *param) {
    (void)version;
    (void)cls;
    (void)e;
    Fiber *f = param;
    if ((actions & _UA_END_OF_STACK) || (uintptr_t)_Unwind_GetCFA(ctx) > f->catch_fp) {
        if (on_caught) on_caught(f, actions, ctx);
        Task *t = cur_task(); /* the unwind may have parked in a cleanup and moved (A14) */
        if (f == &t->main) fiber_end(t);
        body_unwound((Handler *)(void *)((char *)f - offsetof(Handler, body)));
    }
    return _URC_NO_REASON;
}
/* Unwinds the task's running fiber, with that fiber's own exception object. */
__attribute__((noreturn, noinline)) static void raise_unwind(Task *t) {
    Fiber *f = t->fib;
    memset(&f->exc, 0, sizeof f->exc);
    f->exc.exception_class = 0x414C414E47000000ULL; /* "ALANG" */
    _Unwind_ForcedUnwind(&f->exc, unwind_stop, f);
    die(-1, "internal", "unwinding failed");
}
/* Unwinds the running fiber for a drop (H29): only its frames' releases run, and at its catch
 * the drop goes on to the next body fiber out (body_unwound). */
__attribute__((noreturn)) static void raise_drop(Task *t, int mode) {
    t->fib->dropping = mode;
    raise_unwind(t);
}
__attribute__((noreturn)) static void raise_fault(Task *t, Fault *f) {
    t->unw = UNW_FAULT;
    t->fault = f;
    raise_unwind(t);
}
__attribute__((noreturn)) static void raise_cancel(Task *t) {
    t->unw = UNW_CANCEL;
    raise_unwind(t);
}
/* Whether a scope opened on one of the task's attached fibers (its own, and its handlers' and
 * catch points' bodies) has a faulted task whose fault it has not raised yet (interpreter:
 * scope_faulted). A scope in a suspended continuation does not count until it is resumed. */
static int scope_interrupt(Task *t) {
    if (atomic_load(&t->main.sfaults)) return 1;
    for (Handler *h = t->handlers; h; h = h->parent)
        if (atomic_load(&h->body.sfaults)) return 1;
    return 0;
}
/* The outermost attached `within` whose deadline has passed, or NULL (interpreter: interrupt). */
static Handler *expired_within(Task *t) {
    Handler *w = NULL;
    for (Handler *h = t->handlers; h; h = h->parent)
        if (h->effect == EFF_WITHIN && atomic_load(&h->expired)) w = h;
    return w;
}
/* An unwind is pending at the task's yield points (interpreter: interrupt): `t` is not already
 * unwinding, and it was cancelled, or a scope on its stack has a faulted task, or a within on its
 * stack has expired. The last two are looked for only while Task.interrupts counts any. */
static int interrupt_pending(Task *t) {
    if (t->unw != UNW_NONE) return 0;
    if (atomic_load(&t->cancel)) return 1;
    if (!atomic_load(&t->interrupts)) return 0;
    return scope_interrupt(t) || expired_within(t);
}
/* Begins the pending unwind (interrupt_pending): a cancellation (or a faulted scope's, which the
 * scope turns into its fault), else the expiry of the outermost expired within. */
__attribute__((noreturn)) static void raise_interrupt(Task *t) {
    if (atomic_load(&t->cancel) || scope_interrupt(t)) raise_cancel(t);
    Handler *w = expired_within(t);
    if (!w) die(-1, "internal", "an interrupt with nothing to unwind to");
    /* Only `w` stops the unwind, so wtarget is reset on every attached record: an inner within may
     * still hold wtarget = 1 from an earlier expiry unwind that a scope or a drop turned into a
     * fault, which a catch-fault inside it then caught. */
    for (Handler *h = t->handlers; h; h = h->parent) h->wtarget = h == w;
    t->unw = UNW_EXPIRE;
    raise_unwind(t);
}

/* fiber_start's target: runs a task, then switches out for good. A unit test that drives fibers
 * by hand defines its own fiber_main (a weak symbol cannot be overridden inside one translation
 * unit) and says so before including this file. */
#ifndef ALANG_OWN_FIBER_MAIN
/* Runs the task's body. Its frame pointer is the stop function's catch point, so an unwind is
 * caught at this frame or at fiber_main's, never at the trampoline; it holds no cleanups. */
static __attribute__((noinline)) void run_task(Task *t) {
    t->main.catch_fp = (uintptr_t)__builtin_frame_address(0);
    if (t == &root_task) {
        W r = alang_entry();
        rt_dec(r);
    } else {
        run_spawned(t);
    }
}
void fiber_main(void *arg) {
    fiber_entered();
    Task *t = arg;
    run_task(t);
    fiber_end(t);
}
#endif
static Fault *root_fault; /* the root's fault, reported by run_to_end once every task retired (B5) */
/* The task is done, normally or unwound: the drops queued until now run (H29, point 3), then its
 * outcome is published and it switches out for good. A drop queued after `ended` is set is
 * abandoned by whichever task drops it (H29, the ended-owner case). */
__attribute__((noreturn)) static void fiber_end(Task *t) {
    /* Only a task that has owned a continuation can have drops queued by another task, or have
     * `ended` read by one (cont_zero): one that never did skips the lock (code without handlers
     * pays nothing here, H36). Its own queue (an abandon it dropped) is checked without the lock:
     * only it writes that. */
    for (; t->captured || atomic_load_explicit(&t->drops, memory_order_relaxed);) {
        run_drops(t);
        t = cur_task(); /* a drop may have parked (A14) */
        lock(&t->dlock);
        int more = t->drops != NULL;
        if (!more) t->ended = 1;
        unlock(&t->dlock);
        if (!more) break;
    }
    if (t->unw != UNW_NONE && t->result) { /* a drop's fault replaced the value */
        rt_dec(t->result);
        t->result = 0;
    }
    if (t == &root_task) {
        if (t->unw == UNW_FAULT) root_fault = t->fault;
        else if (t->unw == UNW_CANCEL) die(-1, "internal", "the main task was cancelled");
        else if (t->unw == UNW_EXPIRE) die(-1, "internal", "a within's expiry unwound the main task");
    } else {
        task_finish(t);
    }
    Worker *w = thr()->worker; /* fetched now: the task may have moved (A14) */
    w->after = AFTER_RETIRE;
    switch_fiber(&t->sp, w->sched_sp, &w->sched, 1);
    abort(); /* a retired fiber is never resumed */
}

/* A guard-page fault on a fiber's stack is handled on this thread's own signal stack. Workers
 * never exit, so it lives as long as the process; the worker holds it, so LeakSanitizer sees it
 * reachable and does not report it as a leak. */
static void alt_stack(Worker *w) {
    size_t n = 1 << 16;
    void *p = malloc(n);
    if (!p) OOM(-1);
    w->alt = p;
    stack_t ss = {.ss_sp = p, .ss_size = n, .ss_flags = 0};
    if (sigaltstack(&ss, NULL) != 0) {
        fprintf(stderr, "error[internal]: cannot install a signal stack\n");
        _exit(101);
    }
}

/* The worker loop runs on the worker's thread stack, never alang code; it is the only place
 * stacks are mapped and retired. */
static void *worker_main(void *arg) {
    Worker *w = arg;
    thr_register();
    thr()->worker = w;
#ifdef ALANG_TSAN
    w->sched.tsan = __tsan_get_current_fiber();
#endif
#ifdef ALANG_ASAN
    asan_thread_stack(&w->sched);
#endif
    alt_stack(w);
    for (;;) {
        Task *t = next_task(w);
        w->cur = t;
        if (!t->stack) {
            t->stack = stack_get(t == &root_task ? ROOT_STACK : TASK_STACK);
            t->sp = fiber_init(t->stack, t, fiber_start);
            t->fib = &t->main;
#ifdef ALANG_TSAN
            t->main.tsan = __tsan_create_fiber(0);
#endif
#ifdef ALANG_ASAN
            t->main.asan_lo = t->stack->base;
            t->main.asan_size = t->stack->size;
#endif
        }
        /* The fiber the task switched out on: its own, or a handled body's (I4). */
        switch_to(&w->sched_sp, t->sp, t->fib);
        w->cur = NULL;
        switch (w->after) {
        case AFTER_UNLOCK:
            /* Before the unlock, so a waker that needs this lock sees `parked`; a lockless waker
             * that came first left a permit (plan B6). */
            atomic_store(&t->parked, 1);
            if (atomic_load(&t->permit) && atomic_exchange(&t->parked, 0)) push_runnable(t);
            unlock(w->after_lock);
            break;
        case AFTER_YIELD: inject(t); break;
        case AFTER_RETIRE: retire(t); break;
        default: abort(); /* every switch-out sets w->after */
        }
        w->after = AFTER_NONE;
    }
    return NULL;
}

/* Reads ALANG_THREADS (an integer 1..=1024, otherwise the number of cores), queues the root task
 * and starts the workers, each on a 1 MiB thread stack (alang code runs only on fibers). */
static void start_runtime(void) {
    const char *e = getenv("ALANG_THREADS");
    char *end = NULL;
    long n = e ? strtol(e, &end, 10) : 0;
    if (!e || !*e || *end || n < 1 || n > 1024) n = sysconf(_SC_NPROCESSORS_ONLN);
    nworkers = n < 1 ? 1 : (int)n;
    workers = calloc((size_t)nworkers, sizeof *workers);
    if (!workers) OOM(-1);
    atomic_store(&tasks_alive, 1);
    atomic_init(&root_task.refs, 1);
    live_list_add(&root_task);
    inject(&root_task);
    pthread_attr_t at;
    pthread_attr_init(&at);
    pthread_attr_setstacksize(&at, (size_t)1 << 20);
    for (int i = 0; i < nworkers; i++) {
        workers[i].index = i;
        workers[i].rng = 0x9E3779B97F4A7C15ULL * (uint64_t)(i + 1);
        dq_init(&workers[i].dq, 256);
    }
    for (int i = 0; i < nworkers; i++) {
        pthread_t t;
        if (pthread_create(&t, &at, worker_main, &workers[i]) != 0) {
            fprintf(stderr, "error[internal]: cannot start worker threads\n");
            _exit(101);
        }
        pthread_detach(t);
    }
    pthread_attr_destroy(&at);
}

/* ---- CAFs ------------------------------------------------------------------------------- */
/* The running task: the worker's, or off the workers the stand-in (H34), if any. */
static Task *cur_task(void) {
    Thr *me = thr();
    Worker *w = me->worker;
    return w ? w->cur : me->stand_in;
}
/* Where the current task was spawned, or INT32_MIN in the root task and off the workers. */
static int32_t task_site(void) {
    Task *t = cur_task();
    return t && t != &root_task ? t->site : INT32_MIN;
}

/* Codes that end the run at once instead of unwinding (C4 plan, B3; interpreter R8). Out of
 * memory may be raised through rt_fault (allocation limits, OOM), but it never unwinds. */
static int run_ending(const char *code) {
    return !strcmp(code, "internal") || !strcmp(code, "eval.out_of_memory") || !strcmp(code, "deadlock");
}
/* Raises `f` in the current task. With no task to unwind, or when it is already unwinding (a
 * fault in a cleanup), it prints the fault and ends the run instead. */
__attribute__((noreturn)) static void raise_owned(Fault *f) {
    Task *t = cur_task();
    if (!t || t->unw != UNW_NONE) {
        fault_head(f->code);
        fault_body(f);
    }
    raise_fault(t, f);
}
void rt_fault(int32_t fid, const char *code, const char *fmt, ...) {
    va_list ap;
    va_start(ap, fmt);
    if (run_ending(code)) die_v(fid, code, fmt, ap);
    va_list ap2;
    va_copy(ap2, ap);
    int n = vsnprintf(NULL, 0, fmt, ap);
    va_end(ap);
    if (n < 0) die(fid, "internal", "cannot format a fault message");
    Fault *f = malloc(sizeof *f);
    char *m = malloc((size_t)n + 1);
    if (!f || !m) OOM(fid);
    vsnprintf(m, (size_t)n + 1, fmt, ap2);
    va_end(ap2);
    *f = (Fault){ code, m, (size_t)n, fid, task_site() };
    raise_owned(f);
}

/* ---- tasks and scopes ------------------------------------------------------------------- */
/* Called first by every yielding primitive (A9): a drop point (H29: the queued drops run first),
 * then the with-mutex lock rule (spec 4.4), then an interrupt: a cancellation (spec 6.1), a scope's
 * faulted task or an expired within (N7a, interrupt_pending), in the interpreter's order. */
static void yield_point(int32_t fid) {
    Task *t = cur_task();
    if (!t) return;
    if (atomic_load_explicit(&t->drops, memory_order_relaxed)) {
        if (run_drops(t)) raise_unwind(cur_task());
        t = cur_task(); /* a drop may have parked (A14) */
    }
    if (t->lock_depth > 0)
        rt_fault(fid, "mutex.yield_while_locked",
                 "a with-mutex callback reached a yield point (IO, sleep, yield, await, send, recv, "
                 "scope, timeout, race or with-mutex)");
    if (interrupt_pending(t)) raise_interrupt(t);
}

static void wake_all(WaitQ *q) {
    for (Task *t; (t = wq_pop(q));) wake(t);
}
/* Wakes the first task waiting on `q`, if any. A channel event wakes one waiter per unit of
 * change (a value, or room for one); a woken waiter that leaves without using it (cancelled)
 * passes the wake on, so no wake is lost (F2: wake_all on every event was quadratic). Close and a
 * task's end still wake all. */
static void wake_one(WaitQ *q) {
    Task *t = wq_pop(q);
    if (t) wake(t);
}
/* Registers `t` as a receiver on channel `c` (0: none). Under the channel's lock; `rlock` lets
 * leave_channel read it without that lock. */
static void set_receiving(Task *t, W c) {
    lock(&t->rlock);
    t->receiving = c;
    unlock(&t->rlock);
}
static void leave_channel(Task *t, long pause_ms);
/* `t` has an interrupt to act on at its next yield point (a cancellation, a faulted scope's or an
 * expired within): a registered receiver leaves its channel at once, since it will never take a
 * value (interpreter: leave_channel), and a parked `t` is woken. The caller keeps `t` alive. */
static void interrupt_wake(Task *t) {
    leave_channel(t, 0);
    wake(t);
}
/* Asks `t` to unwind at its next yield point (spec 6.1), waking it if it waits (interpreter:
 * request_cancel). The caller holds a lock that keeps `t` alive (plan B6). */
static void request_cancel(Task *t) {
    atomic_store(&t->cancel, 1);
    interrupt_wake(t);
}

static W new_shared(int32_t fid, uint16_t tag, size_t bytes) {
    Hdr *h = obj_new(fid, tag, 0, bytes);
    memset((char *)h + sizeof(Hdr), 0, bytes - sizeof(Hdr));
    h->shared = 1;
    return (W)(intptr_t)h;
}

__attribute__((noreturn)) static void not_sendable_fault(int32_t fid, const char *what) {
    rt_fault(fid, "task.not_sendable", "%s holds a Ref or Array, so it cannot be shared with another task", what);
}
static void not_sendable(int32_t fid, W v, const char *what) {
    if (IS_PTR(v) && HDR(v)->mut) not_sendable_fault(fid, what);
}

/* Under g->lock: cancels the tasks of `g`, and any spawned into it later (R16). */
static void cancel_children_locked(ScopeO *g) {
    g->cancelled = 1;
    for (Task *k = g->kids; k; k = k->gnext) request_cancel(k); /* linked, so alive (B6) */
}
/* Parks the owner of `g` (under g->lock, which it holds again on return) until a child's end may
 * have changed `pending`. */
static void scope_park(ScopeO *g, const char *what, int32_t fid) {
    g->waiting = 1;
    park(&g->lock, what, fid);
    lock(&g->lock);
    g->waiting = 0;
}
/* Leaving `g` (spec 6.1): cancels its remaining tasks and waits until they have all ended, then
 * closes it. Not cancellable. With no tasks left it only closes the group. Called and returns
 * with g->lock held, so the owner's decision to leave and `closing` are one step. */
static void group_drain_locked(ScopeO *g, const char *what, int32_t fid) {
    if (!g->closing) {
        g->closing = 1;
        cancel_children_locked(g);
    }
    while (g->pending > 0) scope_park(g, what, fid);
    g->open = 0;
}
/* A scope's owner takes its fault out, or abandons it (N7a): the scope no longer interrupts the
 * owner (see task_finish). Under g->lock. */
static void scope_fault_taken_locked(ScopeO *g) {
    if (g->kind == G_SCOPE && g->fault && !g->abandoned) {
        atomic_fetch_sub(&g->host->sfaults, 1);
        atomic_fetch_sub(&g->owner->interrupts, 1);
    }
}
/* The group's first fault, taken out of it with its count; NULL if none. Under g->lock. */
static Fault *group_fault_locked(ScopeO *g) {
    scope_fault_taken_locked(g);
    Fault *f = g->fault;
    g->fault = NULL;
    return f ? with_suppressed(f, g->suppressed) : NULL;
}
/* Undoes a scope whose body unwinds (a C cleanup, armed while the body runs): its tasks are
 * cancelled and waited for (interpreter: drain). A fault of one of them replaces a cancellation;
 * a fault the owner is already unwinding stays, and the child's is counted in its message.
 * Unwinding a dropped continuation (H29), it does not wait when the drop is an abandon, nor when
 * waiting would park while the task holds a mutex: that faults with mutex.yield_while_locked
 * instead (C3, Q7). Then nobody waits for the scope's tasks, already cancelled: it is abandoned. */
typedef struct { W s; int32_t fid; int armed; } ScopeGuard;
static void scope_unwind(ScopeGuard *sg) {
    if (!sg->armed) return;
    ScopeO *g = AS(ScopeO, sg->s);
    Task *me = cur_task();
    int mode = me->fib->dropping;
    lock(&g->lock);
    if (mode == DROP_ABANDON || (mode == DROP_DROP && me->lock_depth > 0 && g->pending > 0)) {
        if (!g->closing) {
            g->closing = 1;
            cancel_children_locked(g);
        }
        g->open = 0;
        scope_fault_taken_locked(g);
        g->abandoned = 1;
        unlock(&g->lock);
        if (mode == DROP_DROP) {
            if (me->unw == UNW_FAULT) {
                me->fault = with_suppressed(me->fault, 1);
            } else {
                static const char m[] = "a with-mutex callback reached a yield point: dropping a continuation "
                                        "had to wait for the tasks of a scope it held";
                me->fault = fault_new("mutex.yield_while_locked", sg->fid, task_site(), m, sizeof m - 1);
                me->unw = UNW_FAULT;
            }
        }
        rt_dec(sg->s);
        return;
    }
    group_drain_locked(g, "the tasks of a scope it is leaving", sg->fid);
    scope_fault_taken_locked(g);
    Fault *f = g->fault; /* raw: the count goes on whichever fault stays */
    g->fault = NULL;
    int64_t n = g->suppressed;
    unlock(&g->lock);
    me = cur_task(); /* the drain may have parked */
    if (f && me->unw != UNW_FAULT) {
        me->unw = UNW_FAULT;
        me->fault = with_suppressed(f, n);
    } else if (f) {
        fault_free(f);
        me->fault = with_suppressed(me->fault, n + 1);
    }
    rt_dec(sg->s);
}
/* A new group of `kind`, owned by the current task. */
static W group_new(int32_t fid, int kind) {
    W s = new_shared(fid, T_SCOPE, sizeof(ScopeO));
    ScopeO *g = AS(ScopeO, s);
    g->kind = kind;
    g->open = 1;
    g->first = -1;
    g->owner = cur_task();
    g->host = g->owner->fib;
    return s;
}
/* `(scope f)`: runs `(f s)`, then waits for every task spawned into `s`. That wait is cancellable
 * (interpreter: group_wait), and a child's fault ends it too: the remaining tasks are cancelled
 * and waited for, and then the first fault (counting the others) is raised, or the owner unwinds
 * if it was cancelled, even when the tasks had all ended (close_group). */
W rt_p_scope(int32_t fid, W f) {
    yield_point(fid);
    W s = group_new(fid, G_SCOPE);
    ScopeO *g = AS(ScopeO, s);
    rt_inc(f);
    rt_inc(s);
    ScopeGuard sg __attribute__((cleanup(scope_unwind))) = { s, fid, 1 };
    W v = alang_apply_at(fid, f, s); /* consumes f and one reference to s */
    Task *me = cur_task();
    /* A drop point (H29) before the wait, as in the interpreter (Ret::Scope): a continuation the
     * body dropped may hold a mutex one of the scope's tasks waits for, and a native mutex stays
     * held until the drop runs. A drop's fault unwinds as a fault of the body. */
    if (run_drops(me)) {
        rt_dec(v);
        raise_unwind(cur_task());
    }
    sg.armed = 0;
    me = cur_task();
    lock(&g->lock);
    while (g->pending > 0 && !g->fault && !interrupt_pending(me)) {
        scope_park(g, "the tasks it started", fid);
        me = cur_task();
    }
    /* Ready (interpreter: group_wait): the remaining tasks are cancelled in the same step. */
    group_drain_locked(g, "the tasks it started", fid);
    Fault *e = group_fault_locked(g); /* every task has ended: this is final */
    unlock(&g->lock);
    me = cur_task(); /* the drain may have parked */
    rt_dec(s);
    if (e || interrupt_pending(me)) {
        rt_dec(v);
        if (e) raise_fault(me, e);
        raise_interrupt(me);
    }
    return v;
}

/* Locks `g`, or faults (unlocked) if it has closed. */
static void lock_open_scope(ScopeO *g, int32_t fid) {
    lock(&g->lock);
    if (!g->open) {
        unlock(&g->lock);
        rt_fault(fid, "scope.closed", "spawn into a scope that has already finished");
    }
}
/* Starts a task that runs `(f unit)` in group `s` at index `idx`, and returns its handle with
 * rc 2 (the caller's, and the task's until it ends). Called with the group's lock held, the group
 * open and `f` checked sendable; returns with the lock released. */
static W spawn_into(int32_t fid, W s, W f, int idx) {
    ScopeO *g = AS(ScopeO, s);
    g->pending++; /* only now, so a fault never leaves the group waiting */
    unlock(&g->lock);
    mark_shared(f);
    rt_inc(f);
    rt_inc(s);
    W h = new_shared(fid, T_TASK, sizeof(TaskO));
    HDR(h)->rc = 2;
    Task *t = calloc(1, sizeof *t);
    if (!t) OOM(fid);
    Task *me = cur_task();
    t->id = atomic_fetch_add(&next_id, 1);
    t->thunk = f;
    t->handle = h;
    t->scope = s;
    t->parent = me;
    atomic_fetch_add(&me->refs, 1);
    atomic_init(&t->refs, 1);
    t->site = fid;
    t->gidx = idx;
    atomic_fetch_add(&tasks_alive, 1);
    live_list_add(t);
    AS(TaskO, h)->task = t; /* TS_RUNNING (zeroed) */
    lock(&g->lock); /* still open: `pending` counts this task */
    t->gnext = g->kids;
    if (g->kids) g->kids->gprev = t;
    g->kids = t;
    if (g->cancelled) atomic_store(&t->cancel, 1); /* R16: it starts cancelled */
    unlock(&g->lock);
    push_runnable(t);
    return h;
}
/* `(spawn f s)`: a new task runs `(f unit)`. The scope is checked before sendability, as in the
 * interpreter. */
W rt_p_spawn(int32_t fid, W f, W s) {
    if (!IS_PTR(s) || HDR(s)->tag != T_SCOPE) INTERNAL(fid, "expected a Scope");
    ScopeO *g = AS(ScopeO, s);
    lock_open_scope(g, fid);
    unlock(&g->lock);
    not_sendable(fid, f, "`spawn`'s thunk");
    lock_open_scope(g, fid); /* again: it may have closed meanwhile */
    return spawn_into(fid, s, f, 0);
}

/* `(await t)`: t's value, or its fault (a copy), or task.cancelled. Cancellable: after every wake,
 * a cancellation is checked before the task's state, as in the interpreter. */
W rt_p_await(int32_t fid, W h) {
    yield_point(fid);
    if (!IS_PTR(h) || HDR(h)->tag != T_TASK) INTERNAL(fid, "expected a Task");
    TaskO *o = AS(TaskO, h);
    Task *me = cur_task();
    lock(&o->lock);
    for (;;) {
        if (interrupt_pending(me)) {
            unlock(&o->lock);
            raise_interrupt(me);
        }
        if (o->state != TS_RUNNING) break;
        wq_push(&o->waiters, me);
        park(&o->lock, "await", fid);
        me = cur_task();
        lock(&o->lock);
        wq_remove(&o->waiters, me);
    }
    switch (o->state) {
    case TS_VALUE: {
        W v = o->result;
        unlock(&o->lock);
        rt_inc(v);
        return v;
    }
    case TS_CANCELLED:
        unlock(&o->lock);
        rt_fault(fid, "task.cancelled", "awaited a task that was cancelled");
    default: {
        Fault *f = fault_copy(o->fault);
        unlock(&o->lock);
        raise_fault(me, f);
    }
    }
}

W rt_p_yield(int32_t fid, W u) {
    (void)u;
    yield_point(fid);
    yield_now();
    return UNIT;
}

/* A spawned task's body: runs the thunk and keeps its value for task_finish. The result's static
 * type is checked sendable; this catches closures capturing a Ref (R2): the task then ends
 * faulted, blamed on the spawn site (interpreter: Ret::Task). It is inlined into run_task, whose
 * frame an unwind may stop at before any cleanup there runs, so it must hold no cleanups
 * (unwind_stop). */
static void run_spawned(Task *t) {
    W f = t->thunk;
    t->thunk = 0;
    W v = alang_apply(f, UNIT);
    if (IS_PTR(v) && HDR(v)->mut) {
        rt_dec(v);
        static const char m[] = "a task's result holds a Ref or Array, so it cannot be shared with another task";
        t->fault = fault_new("task.not_sendable", t->site, t->site, m, sizeof m - 1);
        t->unw = UNW_FAULT;
        return;
    }
    mark_shared(v);
    t->result = v;
}
/* A spawned task has ended, normally or unwound (plan B8, interpreter: end_task). First, under the
 * group's lock: a fault fails the group (kept as its first fault or counted), cancels the other
 * tasks and, in a scope, tells the owner to unwind to the scope (R9), waking it: the scope's first
 * fault counts on the fiber the scope was opened on (Fiber.sfaults) and in the owner's
 * Task.interrupts until the owner takes it out (scope_fault_taken_locked). That is not a
 * cancellation of the owner, so a catch-fault around (outside) the scope catches the fault the
 * scope raises (N7a; interpreter: request_scope_unwind). The first task to end wins a race. Only
 * then is the outcome published and the awaiters woken, so a sibling woken from `await` already
 * sees its cancel request. Last, the task leaves the group, waking a waiting owner. */
static void task_finish(Task *t) {
    ScopeO *g = AS(ScopeO, t->scope);
    lock(&g->lock);
    if (g->first < 0) g->first = t->gidx; /* only a timeout or race reads it */
    if (t->unw == UNW_FAULT) {
        int first = !g->fault;
        if (first) g->fault = fault_copy(t->fault);
        else if (!fault_eq(g->fault, t->fault)) g->suppressed++;
        cancel_children_locked(g);
        /* The owner can't leave its group before pending is 0 and we hold g->lock: alive (B6),
         * and so is the fiber the scope is on, unless the group was abandoned (H29), when they may
         * be gone. */
        if (g->kind == G_SCOPE && !g->abandoned) {
            if (first) {
                atomic_fetch_add(&g->host->sfaults, 1);
                atomic_fetch_add(&g->owner->interrupts, 1);
            }
            interrupt_wake(g->owner);
        }
    } else if (g->kind == G_RACE) {
        cancel_children_locked(g);
    }
    unlock(&g->lock);
    TaskO *o = AS(TaskO, t->handle);
    lock(&o->lock);
    switch (t->unw) {
    case UNW_NONE:
        o->result = t->result;
        o->state = TS_VALUE;
        break;
    case UNW_CANCEL: o->state = TS_CANCELLED; break;
    case UNW_EXPIRE: die(-1, "internal", "a within's expiry unwound a whole task");
    default:
        o->fault = t->fault;
        o->state = TS_FAULTED;
    }
    t->result = 0;
    t->fault = NULL;
    o->task = NULL; /* from here on, cancel leaves `t` alone */
    wake_all(&o->waiters);
    unlock(&o->lock);
    lock(&g->lock);
    if (t->gprev) t->gprev->gnext = t->gnext; else g->kids = t->gnext;
    if (t->gnext) t->gnext->gprev = t->gprev;
    t->gnext = t->gprev = NULL;
    /* A scope's owner waits for all its tasks; a timeout's or race's for any end. */
    if ((--g->pending == 0 || g->kind != G_SCOPE) && g->waiting && !g->abandoned) wake(g->owner);
    unlock(&g->lock);
    rt_dec(t->handle);
    rt_dec(t->scope);
}

/* `(cancel t)`: idempotent; nothing happens to a finished task (spec 6.1). The handle's lock
 * keeps the task alive while it runs (plan B6): it publishes its end under that lock. */
W rt_p_cancel(int32_t fid, W h) {
    if (!IS_PTR(h) || HDR(h)->tag != T_TASK) INTERNAL(fid, "expected a Task");
    TaskO *o = AS(TaskO, h);
    lock(&o->lock);
    if (o->state == TS_RUNNING) request_cancel(o->task);
    unlock(&o->lock);
    return UNIT;
}

/* ---- channels ------------------------------------------------------------------------- */
static ChanO *want_chan(int32_t fid, W c) {
    if (!IS_PTR(c) || HDR(c)->tag != T_CHAN) INTERNAL(fid, "expected a Chan");
    return AS(ChanO, c);
}

/* Doubles the ring (from 4 slots), unrolling it to start at 0. Under the channel's lock. */
static void chan_grow(int32_t fid, ChanO *ch) {
    int64_t n = ch->bcap ? ch->bcap * 2 : 4;
    W *b = malloc((size_t)n * sizeof(W));
    if (!b) OOM(fid);
    for (int64_t i = 0; i < ch->len; i++) b[i] = ch->buf[(ch->head + i) % ch->bcap];
    free(ch->buf);
    ch->buf = b;
    ch->head = 0;
    ch->bcap = n;
}

/* `(chan n)`. */
W rt_p_chan(int32_t fid, W n) {
    int64_t k = want_int(fid, n);
    if (k < 0) rt_fault(fid, "chan.bad_capacity", "channel capacity %lld is negative", (long long)k);
    W c = new_shared(fid, T_CHAN, sizeof(ChanO));
    AS(ChanO, c)->cap = k;
    return c;
}

/* `(send v c)`: waits while the buffer holds cap + (registered receivers) values (R7). As in the
 * interpreter, sendability is checked before the channel is closed. Takes ownership of neither.
 * Cancellable: after every wake, a cancellation is checked first. A woken sender either uses the
 * room, parks again only when there is none, or (cancelled) passes the room's wake on: it may
 * have been woken for it, possibly while still queued after its cancel (wake_one). */
W rt_p_send(int32_t fid, W v, W c) {
    yield_point(fid);
    not_sendable(fid, v, "the value sent on a channel");
    ChanO *ch = want_chan(fid, c);
    mark_shared(v);
    Task *me = cur_task();
    lock(&ch->lock);
    for (;;) {
        if (interrupt_pending(me)) {
            if (ch->len < ch->cap + ch->receivers) wake_one(&ch->senders); /* pass the room on */
            unlock(&ch->lock);
            raise_interrupt(me);
        }
        if (ch->closed) {
            unlock(&ch->lock);
            rt_fault(fid, "chan.closed", "send on a closed channel");
        }
        if (ch->len < ch->cap + ch->receivers) break;
        wq_push(&ch->senders, me);
        park(&ch->lock, "send", fid);
        me = cur_task();
        lock(&ch->lock);
        wq_remove(&ch->senders, me);
    }
    if (ch->len == ch->bcap) chan_grow(fid, ch);
    ch->buf[(ch->head + ch->len++) % ch->bcap] = v;
    rt_inc(v);
    wake_one(&ch->recvs);
    unlock(&ch->lock);
    return UNIT;
}

/* `(recv c)`: `(Some v)`, or `(None)` once the channel is closed and drained. A waiting receiver
 * counts toward the buffer's room (R7) from when it registers until it retries, or until it is
 * cancelled (leave_channel). Cancellable: after every wake, a cancellation is checked first.
 *
 * Wakes (wake_one): a send wakes one receiver. A woken receiver takes a value, parks again only
 * when the buffer is empty, or (cancelled) passes a value's wake on to the next receiver, so a
 * value never sits in the buffer while receivers stay parked. That pass-on doesn't depend on
 * `was_waiting`: a cancelled receiver stays queued until it runs (leave_channel only unregisters
 * it), so a send may pop it after leave_channel. Taking a value wakes one sender for its room, as
 * does a new registration (a receiver counts toward the room); a retry's re-registration only
 * restores the room its unregistering took, so it wakes nobody. */
W rt_p_recv(int32_t fid, W c) {
    yield_point(fid);
    ChanO *ch = want_chan(fid, c);
    Task *me = cur_task();
    lock(&ch->lock);
    for (;;) {
        /* `receiving` changes only under the channel's lock, which we hold. */
        int was_waiting = me->receiving != 0;
        if (was_waiting) {
            ch->receivers--;
            set_receiving(me, 0);
        }
        if (interrupt_pending(me)) {
            /* Pass a value's wake on: another receiver takes it. (The room this receiver gave
             * shrank, which lets no sender proceed.) */
            if (ch->len > 0) wake_one(&ch->recvs);
            unlock(&ch->lock);
            raise_interrupt(me);
        }
        if (ch->len > 0) {
            W v = ch->buf[ch->head];
            ch->head = (ch->head + 1) % ch->bcap;
            ch->len--;
            wake_one(&ch->senders);
            unlock(&ch->lock);
            return mk_ctor1(fid, P_SOME, v);
        }
        if (ch->closed) {
            unlock(&ch->lock);
            return mk_ctor0(P_NONE);
        }
        ch->receivers++;
        set_receiving(me, c);
        /* A sender blocked on a full rendezvous may proceed now. Only a new receiver can change
         * that: waking on a retry would let two receivers wake each other forever. */
        if (!was_waiting) wake_one(&ch->senders);
        wq_push(&ch->recvs, me);
        park(&ch->lock, "recv", fid);
        me = cur_task();
        lock(&ch->lock);
        wq_remove(&ch->recvs, me);
    }
}

/* A cancelled receiver leaves its channel at once (interpreter: leave_channel), so a later send
 * doesn't count on it. `t` is kept alive by the caller (plan B6). While `t` is registered it is
 * inside rt_p_recv and holds a reference to the channel, so under `rlock` the channel can be
 * pinned; `receiving` is then re-checked under the channel's lock. The final rt_dec may free the
 * channel: once `rlock` is released, `t` can leave rt_p_recv and drop its own reference first.
 * So a caller that is not a task which retires after this returns (the timer thread) must be
 * waited for before the leak check (timer_main: expiring).
 *
 * Leaving passes a value's wake on early (wake_one): `t` may have been woken for a value it will
 * never take, here possibly on the timer thread for an expired `within`. Liveness doesn't need
 * this one: `t` is woken right after and passes the wake on itself when it runs, which also
 * covers a send that pops it, still queued, after this. The room `t` gave only
 * shrinks, which lets no sender proceed.
 *
 * `pause_ms` is test-only: the timer thread passes ALANG_TEST_EXPIRE_PAUSE_MS (unsupported), a
 * pause before that rt_dec, so tests/catch.rs can widen the window the task retires in. */
static void leave_channel(Task *t, long pause_ms) {
    lock(&t->rlock);
    W c = t->receiving;
    if (c) rt_inc(c); /* 0 is not a word */
    unlock(&t->rlock);
    if (!c) return;
    ChanO *ch = AS(ChanO, c);
    lock(&ch->lock);
    lock(&t->rlock); /* `receiving` is only written under both locks; read it under rlock too */
    int still = t->receiving == c;
    unlock(&t->rlock);
    if (still) {
        ch->receivers--;
        set_receiving(t, 0);
        if (ch->len > 0) wake_one(&ch->recvs);
    }
    unlock(&ch->lock);
    if (pause_ms > 0) {
        struct timespec ts = { pause_ms / 1000, (pause_ms % 1000) * 1000000L };
        while (nanosleep(&ts, &ts) != 0 && errno == EINTR) {}
    }
    rt_dec(c);
}

/* `(close c)`. */
W rt_p_close(int32_t fid, W c) {
    ChanO *ch = want_chan(fid, c);
    lock(&ch->lock);
    if (ch->closed) {
        unlock(&ch->lock);
        rt_fault(fid, "chan.closed", "close of a closed channel");
    }
    ch->closed = 1;
    wake_all(&ch->senders);
    wake_all(&ch->recvs);
    unlock(&ch->lock);
    return UNIT;
}

/* ---- mutexes ------------------------------------------------------------------------- */
static MutexO *want_mutex(int32_t fid, W m) {
    if (!IS_PTR(m) || HDR(m)->tag != T_MUTEX) INTERNAL(fid, "expected a Mutex");
    return AS(MutexO, m);
}

/* `(mutex v)`. */
W rt_p_mutex(int32_t fid, W v) {
    not_sendable(fid, v, "the value stored in a mutex");
    mark_shared(v);
    rt_inc(v);
    W m = new_shared(fid, T_MUTEX, sizeof(MutexO));
    AS(MutexO, m)->v = v;
    return m;
}

/* Releases the mutex, storing `a` as its new contents if `store` is set. */
static void mutex_release(MutexO *o, int store, W a) {
    lock(&o->lock);
    W old = o->v;
    if (store) o->v = a;
    o->held = 0;
    wake_all(&o->waiters);
    unlock(&o->lock);
    if (store) rt_dec(old);
}
/* Undoes a with-mutex whose callback unwinds (a C cleanup): the contents are unchanged (R6). */
typedef struct { MutexO *o; int armed; } MutexGuard;
static void mutex_unwind(MutexGuard *mg) {
    if (!mg->armed) return;
    /* An abandoned continuation's lock was its ended owner's: it is released, and the task
     * abandoning it keeps its own count (H29). */
    Task *me = cur_task();
    if (me->fib->dropping != DROP_ABANDON) me->lock_depth--;
    mutex_release(mg->o, 0, 0);
}
/* `(with-mutex f m)`: `f` gets a shared reference to the contents and returns `(Pair new out)`;
 * the contents are replaced only on a normal return (R6). Takes ownership of neither. */
W rt_p_with_mutex(int32_t fid, W f, W m) {
    yield_point(fid);
    MutexO *o = want_mutex(fid, m);
    Task *me = cur_task();
    lock(&o->lock);
    for (;;) { /* cancellable: after every wake, a cancellation is checked first */
        if (interrupt_pending(me)) {
            unlock(&o->lock);
            raise_interrupt(me);
        }
        if (!o->held) break;
        wq_push(&o->waiters, me);
        park(&o->lock, "with-mutex", fid);
        me = cur_task();
        lock(&o->lock);
        wq_remove(&o->waiters, me);
    }
    /* From here until the guard is armed, nothing may raise: the mutex would stay held. */
    o->held = 1;
    W v = o->v;
    rt_inc(v);
    unlock(&o->lock);
    cur_task()->lock_depth++;
    rt_inc(f);
    MutexGuard mg __attribute__((cleanup(mutex_unwind))) = { o, 1 };
    W p = alang_apply_at(fid, f, v);
    mg.armed = 0;
    cur_task()->lock_depth--;
    W a = rt_field(fid, p, 0), b = rt_field(fid, p, 1);
    rt_dec(p);
    if (IS_PTR(a) && HDR(a)->mut) { /* released before the fault, the contents unchanged */
        rt_dec(a);
        rt_dec(b);
        mutex_release(o, 0, 0);
        not_sendable_fault(fid, "the value stored in a mutex");
    }
    mark_shared(a);
    mutex_release(o, 1, a);
    return b;
}
enum { CAF_UNINIT = 0, CAF_DONE = 1, CAF_DONE_MAIN = 2 };
/* A global being computed: by `owner`, which had spawned no task with an id >= `first` yet. */
typedef struct CafInit { Task *owner; uint64_t first; Lock lock; WaitQ waiters; struct CafInit *next; } CafInit;
/* Every init record, kept until exit (rt_global), so LeakSanitizer sees them reachable. */
static CafInit *_Atomic caf_inits;
/* Whether `t` descends from a task that `a` spawned with an id >= `first`, i.e. while `a` was
 * computing a global (mirrors the interpreter's `spawned_while`). Parents stay alive (A12). */
static int spawned_while(Task *a, uint64_t first, Task *t) {
    for (Task *x = t; x->parent; x = x->parent)
        if (x->parent == a) return x->id >= first;
    return 0;
}
/* A global holding a Ref or Array is readable by the main task only (A7). */
static W caf_value(int32_t fid, int64_t s, W *val, const char *name) {
    if (s == CAF_DONE_MAIN && cur_task() != &root_task)
        rt_fault(fid, "task.not_sendable", "`%s` holds a Ref or Array, so only the main task can read it",
                 name);
    W v = *val;
    rt_inc(v);
    return v;
}
/* Undoes a global whose initializer unwinds (a C cleanup): it is uncomputed again, and its
 * waiters retry (interpreter: GState::Uninit and wake(Key::Global)). */
typedef struct { _Atomic int64_t *state; CafInit *ci; int armed; } CafGuard;
static void caf_unwind(CafGuard *cg) {
    if (!cg->armed) return;
    lock(&cg->ci->lock);
    atomic_store_explicit(cg->state, CAF_UNINIT, memory_order_release);
    wake_all(&cg->ci->waiters);
    unlock(&cg->ci->lock);
}
/* The slow path of a global's accessor: computes it, or waits for the task computing it.
 * Returns an owned reference. Init records are never freed: a waiter may still be reading one. */
W rt_global(int32_t fid, _Atomic int64_t *state, W *val, W (*init)(void), const char *name) {
    for (;;) {
        int64_t s = atomic_load_explicit(state, memory_order_acquire);
        if (s == CAF_DONE || s == CAF_DONE_MAIN) return caf_value(fid, s, val, name);
        if (s == CAF_UNINIT) {
            CafInit *ci = calloc(1, sizeof *ci);
            if (!ci) OOM(fid);
            ci->owner = cur_task();
            ci->first = atomic_load(&next_id);
            int64_t expect = CAF_UNINIT;
            if (!atomic_compare_exchange_strong(state, &expect, (int64_t)(intptr_t)ci)) { free(ci); continue; }
            ci->next = atomic_load_explicit(&caf_inits, memory_order_relaxed);
            while (!atomic_compare_exchange_weak_explicit(&caf_inits, &ci->next, ci, memory_order_release,
                                                          memory_order_relaxed)) {}
            CafGuard cg __attribute__((cleanup(caf_unwind))) = { state, ci, 1 };
            W v = init();
            cg.armed = 0;
            int mut = IS_PTR(v) && HDR(v)->mut;
            if (!mut) mark_shared(v);
            *val = v;
            int64_t done = mut ? CAF_DONE_MAIN : CAF_DONE;
            lock(&ci->lock);
            atomic_store_explicit(state, done, memory_order_release);
            wake_all(&ci->waiters);
            unlock(&ci->lock);
            return caf_value(fid, done, val, name);
        }
        /* Someone is computing it. While the state still names this record (checked under its
         * lock, which the owner takes to publish), the owner is alive, so comparing it is sound. */
        CafInit *ci = (CafInit *)(intptr_t)s;
        lock(&ci->lock);
        if (atomic_load_explicit(state, memory_order_acquire) != s) { unlock(&ci->lock); continue; }
        Task *me = cur_task();
        int self = ci->owner == me, cyclic = !self && spawned_while(ci->owner, ci->first, me);
        unlock(&ci->lock);
        if (self) rt_fault(fid, "eval.cyclic_init", "`%s` needs its own value while computing it", name);
        if (cyclic)
            rt_fault(fid, "global.cyclic_init", "`%s` is needed by a task started while computing it", name);
        /* Waiting for another task's initializer is a yield point (the lock rule, then
         * cancellation); after a wake the state is re-read first, as in the interpreter. */
        yield_point(fid);
        lock(&ci->lock);
        if (atomic_load_explicit(state, memory_order_acquire) == s) {
            wq_push(&ci->waiters, me);
            park(&ci->lock, "a global's value", fid);
            me = cur_task();
            lock(&ci->lock); /* init records are never freed */
            wq_remove(&ci->waiters, me);
        }
        unlock(&ci->lock);
    }
}

/* ---- effect handlers (V7, H34) ------------------------------------------------------------ */
/* A `handle` runs its body on a fiber of its own; a perform switches from the body back to the
 * handler's side, and a resume switches into the body again. The dispatch after a switch back is
 * emitted tailcc IR (alang_handle, alang_resume, alang_dispatch) ending in musttail calls, so the
 * handler side leaves no frame behind (C2). Every C helper here returns before the next switch.
 * After every switch the task may run on another worker: thr() and cur_task() are fetched again
 * (A14). */
#define BODY_CACHE 8

/* Whether a root-size body stack is out (at most one at a time). */
static _Atomic int root_body_out;
/* A body's stack. In the root task it is root-size while no other root-size body is alive (so a
 * top-level catch-fault or within in main takes it, N7a, as a `handle` there does), so
 * recursion in a body (typically the one handle main runs under) goes as deep as in main, and
 * many suspended bodies (generators) don't run out of address space (H34, Task 16 review).
 * Otherwise it is task-size (A1), from the worker's cache first, so a `handle` in a loop takes no
 * lock. */
static Stack *body_stack_get(Task *t, int32_t fid) {
    if (t == &root_task && !atomic_exchange(&root_body_out, 1)) return stack_take(ROOT_STACK, fid, "body stack");
    Worker *w = thr()->worker;
    if (w && w->body_stacks) {
        Stack *s = w->body_stacks;
        w->body_stacks = s->next;
        w->nbody--;
        return s;
    }
    return stack_take(TASK_STACK, fid, "body stack");
}
/* Into the cache of whichever worker frees it, or the global pool (off the workers, too). */
static void body_stack_put(Stack *s) {
    if (s->size == ROOT_STACK) {
        stack_put(s);
        atomic_store(&root_body_out, 0);
        return;
    }
    Worker *w = thr()->worker;
    if (s->size == TASK_STACK && w && w->nbody < BODY_CACHE) {
        s->next = w->body_stacks;
        w->body_stacks = s;
        w->nbody++;
        return;
    }
    stack_put(s);
}

/* The fiber `h`'s side runs on while `h` is attached. */
static Fiber *side_of(Task *t, Handler *h) { return h->parent ? &h->parent->body : &t->main; }
/* Detaches `h`, whose body is running, and switches to its side, saving the body's context in
 * `*save`. */
static void to_side(Task *t, Handler *h, void **save, int last) {
    Fiber *to = side_of(t, h);
    t->handlers = h->parent;
    t->fib = to;
    switch_fiber(save, *h->side, to, last);
}

static void within_end(Handler *h);
/* Everything a handler record owns, released; its body's fiber is done. */
static void handler_free(Handler *h) {
    if (h->effect == EFF_WITHIN) within_end(h);
    for (int64_t i = 0; i < h->n; i++) rt_dec(h->clauses[i]);
    free(h->clauses);
    if (h->ret) rt_dec(h->ret);
    if (h->body_thunk) rt_dec(h->body_thunk);
    for (int64_t i = 0; i < h->nargs; i++) rt_dec(h->args[i]);
    free(h->args);
    if (h->k) rt_dec(h->k);
    body_stack_put(h->stack);
#ifdef ALANG_TSAN
    __tsan_destroy_fiber(h->body.tsan);
#endif
    free(h);
}

/* A continuation's object is freed: it no longer keeps its owner alive. */
static void cont_free(ContO *k) {
    task_unref(k->owner);
    free(k);
    live_add(-1);
}
/* Under t->dlock. */
static void queue_drop(Task *t, ContO *k) {
    k->dnext = NULL;
    if (t->drops_tail) t->drops_tail->dnext = k;
    else atomic_store_explicit(&t->drops, k, memory_order_release);
    t->drops_tail = k;
}
/* rt_dec of a continuation reached zero (H29). A resumed one is freed (returns 0). A suspended one
 * is queued on its owner while the owner runs, so the drop runs in the task that captured it
 * (I1); once its owner has ended, it is abandoned in place by the task that dropped it, at that
 * task's next drop point (the ended-owner case). Nothing runs now: rt_dec never raises. */
static int cont_zero(ContO *k) {
    if (k->state != K_SUSPENDED) {
        task_unref(k->owner);
        return 0;
    }
    Task *o = k->owner;
    lock(&o->dlock);
    if (!o->ended) {
        queue_drop(o, k);
        unlock(&o->dlock);
        return 1;
    }
    unlock(&o->dlock);
    Task *c = cur_task();
    if (!c) die(-1, "internal", "a continuation was dropped outside any task");
    k->abandon = 1;
    lock(&c->dlock);
    queue_drop(c, k);
    unlock(&c->dlock);
    return 1;
}
static ContO *take_drop(Task *t) {
    if (!atomic_load_explicit(&t->drops, memory_order_acquire)) return NULL;
    lock(&t->dlock);
    ContO *k = t->drops;
    if (k) {
        atomic_store_explicit(&t->drops, k->dnext, memory_order_relaxed);
        if (!k->dnext) t->drops_tail = NULL;
    }
    unlock(&t->dlock);
    return k;
}
/* Unwinds the dropped continuation `k`'s body fibers, innermost first: its chain is attached with
 * this context as the outer handler's side, and the performing body, switched into, raises a drop
 * (rt_perform). Each body fiber's catch passes the drop out to the next (body_unwound,
 * rt_unwound, which frees the inner handlers); the outermost switches back here, and its handler
 * is freed here. */
static void drop_one(Task *t, ContO *k) {
    void *here;
    Handler *outer = k->outer;
    k->state = K_DROPPING;
    outer->parent = t->handlers;
    outer->side = &here;
    t->handlers = k->inner;
    t->fib = &k->inner->body;
    switch_to(&here, k->sp, &k->inner->body);
    handler_free(outer);
    cont_free(k);
}
/* A drop point (H29): runs the task's queued drops. Returns 1 when they left a fault where there
 * was none (a scope's child faulted while it drained, or C3); the caller releases what it consumes
 * and raises it. */
static int run_drops(Task *t) {
    if (!atomic_load_explicit(&t->drops, memory_order_relaxed)) return 0;
    int none = t->unw == UNW_NONE;
    for (ContO *k; (k = take_drop(t));) {
        drop_one(t, k);
        t = cur_task();
    }
    return none && t->unw == UNW_FAULT;
}

/* A body's outermost C frames. body_run's frame pointer is its fiber's catch point, so it holds no
 * cleanups (unwind_stop). Its value goes to the side, and the fiber is done. */
static __attribute__((noinline)) void body_run(Handler *h) {
    h->body.catch_fp = (uintptr_t)__builtin_frame_address(0);
    W b = h->body_thunk;
    h->body_thunk = 0;
    W v = alang_apply(b, UNIT);
    Task *t = cur_task();
    h->status = H_RETURN;
    h->value = v;
    to_side(t, h, &h->sp, 1);
}
void body_main(void *arg) {
    fiber_entered();
    body_run(arg);
    abort(); /* a finished body is never resumed */
}
/* A body fiber's unwind reached its catch: a task's unwind (a fault or a cancel) goes on from the
 * side after the queued drops have run (H29, point 4); a drop goes on to the next fiber out. */
__attribute__((noreturn)) static void body_unwound(Handler *h) {
    Task *t = cur_task();
    if (!h->body.dropping) {
        run_drops(t);
        t = cur_task();
    }
    h->status = h->body.dropping ? H_DROPPED : H_UNWOUND;
    to_side(t, h, &h->sp, 1);
    abort(); /* an unwound body is never resumed */
}

/* A new record of `effect` whose body fiber will run `(body unit)`, from the worker's pool of body
 * stacks (body_stack_get). Consumes body. */
static Handler *body_new(Task *t, int32_t fid, int64_t effect, W body) {
    Handler *h = calloc(1, sizeof *h);
    if (!h) OOM(fid);
    h->effect = effect;
    h->body_thunk = body;
    h->stack = body_stack_get(t, fid);
    h->sp = fiber_init(h->stack, h, body_start);
#ifdef ALANG_TSAN
    h->body.tsan = __tsan_create_fiber(0);
#endif
#ifdef ALANG_ASAN
    h->body.asan_lo = h->stack->base;
    h->body.asan_size = h->stack->size;
#endif
    return h;
}
/* Attaches `h` innermost and runs its body, until the body switches back (returns, performs past
 * it, unwinds or is dropped). */
static void body_enter(Task *t, Handler *h) {
    void *here;
    h->parent = t->handlers;
    t->handlers = h;
    h->side = &here;
    t->fib = &h->body;
    switch_to(&here, h->sp, &h->body);
}

/* `handle` (alang_handle): attaches a new handler of `effect` with the `n` clauses at `cl` (copied)
 * and return clause `ret` (0: none), and runs `body` on its own fiber. Returns the handler once the
 * body switches back, for alang_dispatch. A drop point. Consumes body, the clauses and ret. */
Handler *rt_handle_enter(int32_t fid, int64_t effect, W body, W *cl, int64_t n, W ret) {
    Task *t = cur_task();
    if (run_drops(t)) {
        rt_dec(body);
        for (int64_t i = 0; i < n; i++) rt_dec(cl[i]);
        if (ret) rt_dec(ret);
        raise_unwind(cur_task());
    }
    t = cur_task();
    W *c = n ? malloc((size_t)n * sizeof(W)) : NULL;
    if (n && !c) OOM(fid);
    if (n) memcpy(c, cl, (size_t)n * sizeof(W));
    Handler *h = body_new(t, fid, effect, body);
    h->n = n;
    h->clauses = c;
    h->ret = ret;
    body_enter(t, h);
    return h;
}

/* `(op args…)` of `effect`: suspends the running body up to the nearest handler of `effect`
 * into a new continuation, and posts the operation to that handler's side. Returns the value it
 * is resumed with, or unwinds when it is dropped. A drop point. Consumes the n args. */
W rt_perform(int32_t fid, int64_t effect, int64_t index, int64_t n, W *args) {
    Task *t = cur_task();
    if (run_drops(t)) {
        for (int64_t i = 0; i < n; i++) rt_dec(args[i]);
        raise_unwind(cur_task());
    }
    t = cur_task();
    Handler *h = t->handlers;
    while (h && h->effect != effect) h = h->parent;
    if (!h) { /* the backstop (H30): checked programs can't reach it */
        for (int64_t i = 0; i < n; i++) rt_dec(args[i]);
        int known = effect >= 0 && effect < alang_effect_count;
        rt_fault(fid, "eval.unhandled_effect", "no handler for `%s` of `%s` is installed",
                 known ? alang_effect_ops[effect][index] : "?", known ? alang_effect_names[effect] : "?");
    }
    ContO *k = obj_new(fid, T_CONT, 0, sizeof(ContO));
    W *a = n ? malloc((size_t)n * sizeof(W)) : NULL;
    if (n && !a) OOM(fid);
    if (n) memcpy(a, args, (size_t)n * sizeof(W));
    k->outer = h;
    k->inner = t->handlers;
    k->owner = t;
    t->captured = 1;
    atomic_fetch_add(&t->refs, 1);
    k->sp = NULL;
    k->state = K_SUSPENDED;
    k->abandon = 0;
    k->value = 0;
    k->dnext = NULL;
    h->status = H_PERFORM;
    h->index = index;
    h->nargs = n;
    h->args = a;
    h->k = (W)(intptr_t)k;
    to_side(t, h, &k->sp, 0);
    t = cur_task();
    /* Resumed (the resumer keeps k alive until we switch back), or dropped (queued until its drop
     * is done). */
    if (k->state == K_DROPPING) raise_drop(t, k->abandon ? DROP_ABANDON : DROP_DROP);
    return k->value;
}

/* rt_closure_fn on a continuation: alang_resume, blamed on the caller (H30). Never raises. */
static void *cont_fn(int32_t fid) {
    Task *t = cur_task();
    if (t) t->resume_fid = fid;
    return (void *)alang_resume;
}

/* `(k v)` (alang_resume): re-attaches k's chain on the running fiber's and switches into its body
 * with `v`. Returns the handler that switched back (k's outer one), for alang_dispatch. A drop
 * point. Consumes k and v. */
Handler *rt_resume_enter(W kw, W v) {
    Task *t = cur_task();
    int32_t fid = t->resume_fid; /* first: the drops may resume other code */
    t->resume_fid = -1;
    if (run_drops(t)) {
        rt_dec(kw);
        rt_dec(v);
        raise_unwind(cur_task());
    }
    t = cur_task();
    ContO *k = AS(ContO, kw);
    if (k->state != K_SUSPENDED) {
        rt_dec(kw);
        rt_dec(v);
        rt_fault(fid, "eval.resumed_twice", "this continuation was already resumed: a resumption runs at most once");
    }
    if (k->owner != t) { /* reachable through a CAF only (H28, Q3) */
        rt_dec(kw);
        rt_dec(v);
        rt_fault(fid, "task.not_sendable", "a continuation belongs to the task that captured it");
    }
    void *here;
    Handler *outer = k->outer;
    outer->parent = t->handlers;
    outer->side = &here;
    t->handlers = k->inner;
    k->value = v;
    k->state = K_RESUMED;
    t->fib = &k->inner->body;
    switch_to(&here, k->sp, &k->inner->body);
    rt_dec(kw);
    return outer;
}

/* What `h`'s body posted when it switched back. */
int64_t rt_status(Handler *h) { return h->status; }
/* H_RETURN: the return clause (0: the identity), taken out of `h`. */
W rt_take_ret(Handler *h) {
    W c = h->ret;
    h->ret = 0;
    return c;
}
/* H_RETURN: the body's value; the handler is freed. */
W rt_take_return(Handler *h) {
    W v = h->value;
    h->value = 0;
    handler_free(h);
    return v;
}
/* H_PERFORM: the continuation, taken out of `h`, which it now owns. */
W rt_take_k(Handler *h) {
    W k = h->k;
    h->k = 0;
    return k;
}
/* H_PERFORM: the operation's clause applied to its arguments (all but the resumption: these
 * applications only build closures and return). */
W rt_take_clause(Handler *h) {
    W c = h->clauses[h->index];
    rt_inc(c);
    W *a = h->args;
    int64_t n = h->nargs;
    h->args = NULL;
    h->nargs = 0;
    for (int64_t i = 0; i < n; i++) c = alang_apply(c, a[i]);
    free(a);
    return c;
}
/* H_UNWOUND or H_DROPPED: frees the handler, then goes on unwinding the running fiber, with the
 * task's fault or cancellation, or the drop. */
__attribute__((noreturn)) void rt_unwound(Handler *h) {
    Task *t = cur_task();
    int drop = h->status == H_DROPPED, mode = h->body.dropping;
    handler_free(h);
    if (drop) raise_drop(t, mode);
    raise_unwind(t);
}

/* ---- process -------------------------------------------------------------------------- */
static int g_argc;
static struct timespec t0;
static char **g_argv;
#ifndef ALANG_FMT_TEST

static void on_overflow(int sig) {
    (void)sig;
    static const char m[] = "error[eval.stack_overflow]: the call stack overflowed\n";
    out_flush();
    write_all(2, m, sizeof m - 1);
    _exit(101);
}

/* Waits for every task to retire and for the timer thread to finish with every expired within
 * (timer_main: expiring), then flushes, checks for leaks and exits. The leak check runs
 * after a fault in main too: unwinding must have released everything (C4 plan, B5). */
__attribute__((noreturn)) static void run_to_end(void) {
    pthread_mutex_lock(&done_mx);
    while (atomic_load(&tasks_alive) > 0 || atomic_load(&expiring) > 0)
        pthread_cond_wait(&done_cv, &done_mx);
    pthread_mutex_unlock(&done_mx);
    pthread_mutex_lock(&out_mx);
    out_flush();
    pthread_mutex_unlock(&out_mx);
    const char *chk = getenv("ALANG_CHECK_LEAKS");
    if (chk && strcmp(chk, "1") == 0) {
        /* Continuations the globals hold are abandoned (H30): their bodies are force-unwound on
         * this thread, with the retired root standing in as the current task. */
        thr()->stand_in = &root_task;
        root_task.fib = &root_task.main;
        root_task.handlers = NULL;
#ifdef ALANG_TSAN
        root_task.main.tsan = __tsan_get_current_fiber();
#endif
#ifdef ALANG_ASAN
        asan_thread_stack(&root_task.main);
#endif
        for (int64_t i = 0; i < alang_global_count; i++)
            {
            int64_t st = atomic_load(alang_global_states[i]);
            if (st == CAF_DONE || st == CAF_DONE_MAIN) rt_dec(*alang_global_vals[i]);
        }
        run_drops(&root_task);
        if (live_total() != 0) {
            fprintf(stderr, "error[internal]: %lld objects leaked\n", (long long)live_total());
            exit(101);
        }
        /* A descriptor leaked without an object (plan A21): the check above covers the rest. */
        if (atomic_load(&socks_open) != 0) {
            fprintf(stderr, "error[internal]: %lld sockets still open\n", (long long)atomic_load(&socks_open));
            exit(101);
        }
    }
    if (root_fault) {
        fault_head(root_fault->code);
        fault_body(root_fault);
    }
    exit(0);
}

int main(int argc, char **argv) {
    thr_register();
    clock_gettime(CLOCK_MONOTONIC, &t0);
    g_argc = argc;
    g_argv = argv;
    out_tty = isatty(1);
    signal(SIGPIPE, SIG_IGN);
    struct sigaction sa;
    memset(&sa, 0, sizeof sa);
    sa.sa_handler = on_overflow;
    sa.sa_flags = SA_ONSTACK;
    sigaction(SIGSEGV, &sa, NULL);
    sigaction(SIGBUS, &sa, NULL);
    start_runtime();
    run_to_end();
}
#endif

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
/* Float math (B1): libm, IEEE results outside the domain. `round` is half away from zero. */
#define F1(name, expr) W name(int32_t fid, W a) { double x = want_float(fid, a); return expr; }
F1(rt_p_sqrt, mk_float(fid, sqrt(x)))
F1(rt_p_floor, mk_float(fid, floor(x)))
F1(rt_p_ceil, mk_float(fid, ceil(x)))
F1(rt_p_round, mk_float(fid, round(x)))
F1(rt_p_trunc, mk_float(fid, trunc(x)))
F1(rt_p_exp, mk_float(fid, exp(x)))
F1(rt_p_log, mk_float(fid, log(x)))
F1(rt_p_log2, mk_float(fid, log2(x)))
F1(rt_p_log10, mk_float(fid, log10(x)))
F1(rt_p_sin, mk_float(fid, sin(x)))
F1(rt_p_cos, mk_float(fid, cos(x)))
F1(rt_p_tan, mk_float(fid, tan(x)))
F1(rt_p_asin, mk_float(fid, asin(x)))
F1(rt_p_acos, mk_float(fid, acos(x)))
F1(rt_p_atan, mk_float(fid, atan(x)))
F1(rt_p_is_nan, mk_bool(isnan(x)))
F1(rt_p_is_infinite, mk_bool(isinf(x)))
F1(rt_p_is_finite, mk_bool(isfinite(x)))
#undef F1
FOP(rt_p_powf, mk_float(fid, pow(x, y)))
FOP(rt_p_atan2, mk_float(fid, atan2(x, y)))

/* Mirrors alang_syntax's floattext `is_float_text`: -?D+(.D+)?([eE][+-]?D+)? */
static int float_grammar(const char *s, int64_t n) {
    int64_t i = 0, d;
    if (i < n && s[i] == '-') i++;
    for (d = i; i < n && s[i] >= '0' && s[i] <= '9'; i++) {}
    if (i == d) return 0;
    if (i < n && s[i] == '.') {
        i++;
        for (d = i; i < n && s[i] >= '0' && s[i] <= '9'; i++) {}
        if (i == d) return 0;
    }
    if (i < n && (s[i] == 'e' || s[i] == 'E')) {
        i++;
        if (i < n && (s[i] == '+' || s[i] == '-')) i++;
        for (d = i; i < n && s[i] >= '0' && s[i] <= '9'; i++) {}
        if (i == d) return 0;
    }
    return i == n;
}
/* `(Some x)` for float text (alang_syntax::parse_float_text), else `(None)`. strtod is correctly
 * rounded and, since the runtime never calls setlocale, reads in the C locale; every Str is
 * NUL-terminated, and the grammar stops strtod at its end. */
W rt_p_string_to_float(int32_t fid, W a) {
    Str *s = want_str(fid, a);
    double x;
    uint64_t nan_bits = 0x7FF8000000000000ULL; /* Rust's f64::NAN */
    if (s->len == 3 && !memcmp(s->b, "nan", 3)) memcpy(&x, &nan_bits, 8);
    else if (s->len == 3 && !memcmp(s->b, "inf", 3)) x = INFINITY;
    else if (s->len == 4 && !memcmp(s->b, "-inf", 4)) x = -INFINITY;
    else if (float_grammar(s->b, s->len)) x = strtod(s->b, NULL);
    else return mk_ctor0(P_NONE);
    return mk_ctor1(fid, P_SOME, mk_float(fid, x));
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
W rt_p_string_char_at(int32_t fid, W i, W a) {
    Str *s = want_str(fid, a);
    int64_t k = want_int(fid, i);
    if (k < 0 || k >= s->len || !is_boundary(s, k))
        rt_fault(fid, "eval.string_index", "%lld is not the start of a character in a string of %lld bytes", (long long)k, (long long)s->len);
    return mk_char(decode_at(s, k));
}
W rt_p_substring(int32_t fid, W i, W j, W a) {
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
/* The out-of-line failure of an array bounds check, inline in the IR (P2) or below. */
__attribute__((noreturn)) void rt_array_oob(int32_t fid, int64_t i, int64_t len) {
    rt_fault(fid, "eval.index_out_of_bounds", "index %lld is out of bounds for length %lld", (long long)i, (long long)len);
}
static int64_t index_in(int32_t fid, int64_t len, int64_t i) {
    if (i < 0 || i >= len) rt_array_oob(fid, i, len);
    return i;
}
static inline int is_bool_word(W w) { return (w & 31) == (W)mk_bool(0); }
static inline int is_char_word(W w) { return (w & 31) == (W)mk_char(0); }
/* Element i of `a`, as a word (not counted). */
static inline W arr_load(Arr *a, int64_t i) {
    if (a->h.arity == ARR_BITS) return mk_bool((((unsigned char *)a->buf)[i >> 3] >> (i & 7)) & 1);
    if (a->h.arity == ARR_U32) return mk_char(((uint32_t *)a->buf)[i]);
    return ((W *)a->buf)[i];
}
/* Stores `v` (not counted) as element i of `a`; in a bit-packed array `v` must be a Bool, in a
 * packed Char array (P4) a Char. The emitter's inline array-set! (P2) does the same for a scalar
 * value but skips this check: it relies on the scalars pass plus typing to guarantee that a value
 * stored in a packed array is a word of its element type. */
static inline void arr_store(int32_t fid, Arr *a, int64_t i, W v) {
    if (a->h.arity == ARR_BITS) {
        if (!is_bool_word(v)) INTERNAL(fid, "a non-Bool stored in a packed array");
        unsigned char *b = (unsigned char *)a->buf + (i >> 3), m = (unsigned char)(1u << (i & 7));
        *b = (unsigned char)(imm_payload(v) & 1 ? *b | m : *b & ~m);
    } else if (a->h.arity == ARR_U32) {
        if (!is_char_word(v)) INTERNAL(fid, "a non-Char stored in a packed Char array");
        ((uint32_t *)a->buf)[i] = (uint32_t)imm_payload(v);
    } else ((W *)a->buf)[i] = v;
}
/* The bytes a buffer of `cap` elements takes in `layout`. */
static size_t arr_bytes(uint16_t layout, int64_t cap) {
    if (layout == ARR_BITS) return ((size_t)cap + 7) / 8;
    if (layout == ARR_U32) return (size_t)cap * sizeof(uint32_t);
    return (size_t)cap * sizeof(W);
}
static W mk_array_of(int32_t fid, int64_t n, uint16_t layout) {
    Arr *a = obj_new(fid, T_ARRAY, layout, sizeof(Arr));
    a->len = n;
    a->cap = n > 0 ? n : 4;
    a->buf = malloc(arr_bytes(layout, a->cap));
    if (!a->buf) rt_fault(fid, "eval.out_of_memory", "allocating an array of %lld failed", (long long)n);
    return (W)(intptr_t)a;
}
/* A word array of n elements, to be filled through arr_words. */
static W mk_array(int32_t fid, int64_t n) { return mk_array_of(fid, n, ARR_WORDS); }
static inline W *arr_words(W a) { return (W *)AS(Arr, a)->buf; }
W rt_p_array_new(int32_t fid, W n, W x) {
    int64_t k = want_int(fid, n);
    if (k < 0) rt_fault(fid, "eval.index_out_of_bounds", "cannot make an array of length %lld", (long long)k);
    if (k > MAX_ALLOC) rt_fault(fid, "eval.out_of_memory", "an array of %lld is larger than the limit of %lld", (long long)k, MAX_ALLOC);
    if (is_bool_word(x)) { /* every element of the array is a Bool, for its whole life */
        W a = mk_array_of(fid, k, ARR_BITS);
        memset(AS(Arr, a)->buf, imm_payload(x) ? 0xFF : 0, arr_bytes(ARR_BITS, AS(Arr, a)->cap));
        return a;
    }
    if (is_char_word(x)) { /* every element of the array is a Char, for its whole life (P4) */
        W a = mk_array_of(fid, k, ARR_U32);
        uint32_t c = (uint32_t)imm_payload(x);
        for (int64_t i = 0; i < k; i++) ((uint32_t *)AS(Arr, a)->buf)[i] = c;
        return a;
    }
    W a = mk_array(fid, k);
    for (int64_t i = 0; i < k; i++) arr_words(a)[i] = x;
    inc_by(x, (uint64_t)k);
    return a;
}
W rt_p_array_length(int32_t fid, W a) { return mk_int(want_arr(fid, a)->len); }
W rt_p_array_get(int32_t fid, W i, W a) {
    Arr *x = want_arr(fid, a);
    W v = arr_load(x, index_in(fid, x->len, want_int(fid, i)));
    rt_inc(v);
    return v;
}
W rt_p_array_set(int32_t fid, W i, W v, W a) {
    Arr *x = want_arr(fid, a);
    int64_t k = index_in(fid, x->len, want_int(fid, i));
    if (x->h.arity != ARR_WORDS) { arr_store(fid, x, k, v); return UNIT; } /* a Bool or Char: not counted */
    W old = ((W *)x->buf)[k];
    ((W *)x->buf)[k] = v;
    rt_inc(v); /* before the dec: storing a value over itself must not free it */
    rt_dec(old);
    return UNIT;
}
W rt_p_array_push(int32_t fid, W v, W a) {
    Arr *x = want_arr(fid, a);
    if (x->len + 1 > MAX_ALLOC) rt_fault(fid, "eval.out_of_memory", "an array of %lld is larger than the limit of %lld", (long long)(x->len + 1), MAX_ALLOC);
    if (x->len == x->cap) {
        /* The array keeps its old buffer until the new one exists: a fault must not leave it
         * with a NULL one that a later decrement would walk (R14). */
        void *grown = realloc(x->buf, arr_bytes(x->h.arity, x->cap * 2));
        if (!grown) rt_fault(fid, "eval.out_of_memory", "growing an array failed");
        x->buf = grown;
        x->cap *= 2;
    }
    /* arr_store's layout check is fatal (INTERNAL), so bumping len first leaves no bad element
     * observable. */
    arr_store(fid, x, x->len++, v);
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
W rt_p_ref_set(int32_t fid, W v, W r) {
    RefO *x = want_ref(fid, r);
    W old = x->v;
    x->v = v;
    rt_inc(v);
    rt_dec(old);
    return UNIT;
}

/* ---- bytes ---------------------------------------------------------------------------- */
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
W rt_p_bytes_length(int32_t fid, W a) { return mk_int(want_bytes(fid, a)->len); }
W rt_p_bytes_get(int32_t fid, W i, W a) {
    Byt *x = want_bytes(fid, a);
    return mk_int(x->b[index_in(fid, x->len, want_int(fid, i))]);
}
W rt_p_bytes_slice(int32_t fid, W i, W j, W a) {
    Byt *s = want_bytes(fid, a);
    int64_t x = want_int(fid, i), y = want_int(fid, j);
    if (x < 0 || y > s->len || x > y)
        rt_fault(fid, "eval.index_out_of_bounds", "%lld..%lld is not a range of bytes of length %lld", (long long)x, (long long)y, (long long)s->len);
    return mk_bytes(fid, s->b + x, y - x);
}
/* bytes-append and bytes-from-array are limited by MAX_ALLOC bytes like string-append, and
 * bytes-to-array by MAX_ALLOC elements like array-new, so they fault at the interpreter's sizes. */
W rt_p_bytes_append(int32_t fid, W a, W b) {
    Byt *x = want_bytes(fid, a), *y = want_bytes(fid, b);
    int64_t n = x->len + y->len;
    if (n > MAX_ALLOC) rt_fault(fid, "eval.out_of_memory", "a byte string of %lld is larger than the limit of %lld", (long long)n, MAX_ALLOC);
    Byt *s = obj_new(fid, T_BYTES, 0, sizeof(Byt) + (size_t)n);
    s->len = n;
    if (x->len) memcpy(s->b, x->b, (size_t)x->len);
    if (y->len) memcpy(s->b + x->len, y->b, (size_t)y->len);
    return (W)(intptr_t)s;
}
W rt_p_string_to_bytes(int32_t fid, W a) { Str *s = want_str(fid, a); return mk_bytes(fid, s->b, s->len); }
W rt_p_bytes_to_string(int32_t fid, W a) {
    Byt *x = want_bytes(fid, a);
    if (!valid_utf8(x->b, (size_t)x->len)) return mk_ctor0(P_NONE);
    return mk_ctor1(fid, P_SOME, mk_str(fid, (const char *)x->b, x->len));
}
W rt_p_bytes_from_array(int32_t fid, W a) {
    Arr *x = want_arr(fid, a);
    if (x->len > MAX_ALLOC) rt_fault(fid, "eval.out_of_memory", "a byte string of %lld is larger than the limit of %lld", (long long)x->len, MAX_ALLOC);
    for (int64_t k = 0; k < x->len; k++) {
        int64_t v = want_int(fid, arr_load(x, k)); /* an (Array Int): words */
        if (v < 0 || v > 255) rt_fault(fid, "eval.bad_byte", "element %lld is %lld, which is not a byte (0..=255)", (long long)k, (long long)v);
    }
    Byt *s = obj_new(fid, T_BYTES, 0, sizeof(Byt) + (size_t)x->len);
    s->len = x->len;
    for (int64_t k = 0; k < x->len; k++) s->b[k] = (unsigned char)int_of(arr_load(x, k));
    return (W)(intptr_t)s;
}
W rt_p_bytes_to_array(int32_t fid, W a) {
    Byt *x = want_bytes(fid, a);
    if (x->len > MAX_ALLOC) rt_fault(fid, "eval.out_of_memory", "an array of %lld is larger than the limit of %lld", (long long)x->len, MAX_ALLOC);
    W r = mk_array(fid, x->len);
    for (int64_t k = 0; k < x->len; k++) arr_words(r)[k] = mk_int(x->b[k]);
    return r;
}

/* ---- IO --------------------------------------------------------------------------------- */

/* ---- the blocking file pool (spec §5.3, A3) ----------------------------------------------- */
/* File and stdin IO runs on ALANG_IO_THREADS pool threads (1..=64, default 4), so a task waiting
 * on IO parks and its worker runs other tasks. A pool thread does only syscalls and malloc: it
 * never touches the alang heap and never faults. The task builds alang values once it resumes. */
enum { REQ_READ_FILE, REQ_WRITE, REQ_APPEND, REQ_LIST_DIR, REQ_STAT, REQ_READ_LINE, REQ_RESOLVE, REQ_REALPATH };
typedef struct Req {
    int kind;
    const char *path, *data; size_t dlen;      /* borrowed from the parked task's frame */
    int err;                                   /* errno, -1 for a short write, or 0 */
    int oom;                                   /* malloc failed: the task faults */
    char *buf; size_t len;                     /* READ_FILE, READ_LINE (buf NULL: end of input),
                                                * REALPATH (realpath's malloc'd result) */
    char **names; size_t n;                    /* LIST_DIR */
    struct stat st;                            /* STAT */
    struct sockaddr_storage *addrs; size_t naddrs; /* RESOLVE (err -2: HostNotFound) */
    Lock lock;                                 /* guards `done`; the task re-takes it after a wake */
    int done;                                  /* performed: the task may go on */
    int abandoned;                             /* RESOLVE: its task was cancelled and left; the
                                                * pool thread frees it (pool_resolve) */
    Task *t;
    struct Req *next;
} Req;
static pthread_mutex_t pool_mx = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t pool_cv = PTHREAD_COND_INITIALIZER;
static Req *pool_head, *pool_tail;
static pthread_once_t pool_once = PTHREAD_ONCE_INIT;

/* stdin's buffer, touched only by pool threads under in_mx. */
static pthread_mutex_t in_mx = PTHREAD_MUTEX_INITIALIZER;
static char ibuf[1 << 16];
static size_t ipos, iend;
static int ieof;
/* Refills ibuf; 0 at the end of input or on a read error (treated as the end, as in the interpreter). */
static int in_fill(void) {
    if (ieof) return 0;
    for (;;) {
        ssize_t r = read(0, ibuf, sizeof ibuf);
        if (r < 0 && errno == EINTR) continue;
        if (r <= 0) { ieof = 1; return 0; }
        ipos = 0;
        iend = (size_t)r;
        return 1;
    }
}
static void req_read_line(Req *r) {
    pthread_mutex_lock(&in_mx);
    char *line = NULL;
    size_t len = 0, cap = 0;
    for (;;) {
        if (ipos == iend && !in_fill()) break;
        char *nl = memchr(ibuf + ipos, '\n', iend - ipos);
        size_t n = nl ? (size_t)(nl - (ibuf + ipos)) : iend - ipos;
        if (len + n + 1 > cap) {
            cap = (len + n + 1) * 2;
            char *g = realloc(line, cap);
            if (!g) { r->oom = 1; break; }
            line = g;
        }
        memcpy(line + len, ibuf + ipos, n);
        len += n;
        ipos += n;
        if (nl) { ipos++; break; }
    }
    pthread_mutex_unlock(&in_mx);
    r->buf = line; /* non-NULL once any byte (or newline) was read */
    r->len = len;
}
static void req_read_file(Req *r) {
    FILE *f = fopen(r->path, "rb");
    if (!f) { r->err = errno; return; }
    char *buf = NULL;
    size_t len = 0, cap = 0, n;
    enum { CHUNK = 65536 };
    char *chunk = malloc(CHUNK);
    if (!chunk) { fclose(f); r->oom = 1; return; }
    while ((n = fread(chunk, 1, CHUNK, f)) > 0) {
        if (len + n > cap) {
            cap = (len + n) * 2;
            char *g = realloc(buf, cap);
            if (!g) { r->oom = 1; break; }
            buf = g;
        }
        memcpy(buf + len, chunk, n);
        len += n;
    }
    r->err = ferror(f) ? errno : 0;
    free(chunk);
    fclose(f);
    r->buf = buf;
    r->len = len;
}
static void req_write(Req *r) {
    int fd = open(r->path, O_WRONLY | O_CREAT | O_CLOEXEC | (r->kind == REQ_APPEND ? O_APPEND : O_TRUNC), 0666);
    if (fd < 0) { r->err = errno; return; }
    const char *b = r->data;
    size_t n = r->dlen;
    while (n > 0) {
        ssize_t w = write(fd, b, n);
        if (w < 0 && errno == EINTR) continue;
        if (w < 0) { r->err = errno; close(fd); return; }
        if (w == 0) { r->err = -1; close(fd); return; }
        b += w;
        n -= (size_t)w;
    }
    if (close(fd) != 0) r->err = errno;
}
static void req_list_dir(Req *r) {
    DIR *d = opendir(r->path);
    if (!d) { r->err = errno; return; }
    char **names = NULL;
    size_t n = 0, cap = 0;
    struct dirent *e;
    errno = 0;
    while ((e = readdir(d)) != NULL) {
        if (!strcmp(e->d_name, ".") || !strcmp(e->d_name, "..")) continue;
        if (n == cap) {
            cap = cap ? cap * 2 : 16;
            char **g = realloc(names, cap * sizeof *names);
            if (!g) { r->oom = 1; break; }
            names = g;
        }
        names[n] = strdup(e->d_name);
        if (!names[n]) { r->oom = 1; break; }
        n++;
        errno = 0;
    }
    r->err = r->oom ? 0 : errno;
    closedir(d);
    r->names = names;
    r->n = n;
}
/* getaddrinfo with Rust's ToSocketAddrs hints (plan A9): results in resolver order, without
 * deduplication, ports and scope ids cleared. An error or zero results is err -2 (HostNotFound). */
static void req_resolve(Req *r) {
    /* ALANG_TEST_RESOLVE_DELAY_MS: test-only and unsupported, a slow resolver for tests/net.rs. */
    const char *delay = getenv("ALANG_TEST_RESOLVE_DELAY_MS");
    long ms = delay ? strtol(delay, NULL, 10) : 0;
    if (ms > 0) {
        struct timespec ts = { ms / 1000, (ms % 1000) * 1000000L };
        while (nanosleep(&ts, &ts) != 0 && errno == EINTR) {}
    }
    struct addrinfo hints, *res = NULL;
    memset(&hints, 0, sizeof hints);
    hints.ai_family = AF_UNSPEC;
    hints.ai_socktype = SOCK_STREAM;
    if (getaddrinfo(r->path, NULL, &hints, &res) != 0) { r->err = -2; return; }
    size_t n = 0;
    for (struct addrinfo *a = res; a; a = a->ai_next)
        if (a->ai_family == AF_INET || a->ai_family == AF_INET6) n++;
    struct sockaddr_storage *v = n ? calloc(n, sizeof *v) : NULL;
    if (n && !v) { freeaddrinfo(res); r->oom = 1; return; }
    size_t i = 0;
    for (struct addrinfo *a = res; a; a = a->ai_next) {
        if (a->ai_family == AF_INET) {
            struct sockaddr_in *d = (struct sockaddr_in *)&v[i++];
            d->sin_family = AF_INET;
            d->sin_addr = ((struct sockaddr_in *)a->ai_addr)->sin_addr;
        } else if (a->ai_family == AF_INET6) {
            struct sockaddr_in6 *d = (struct sockaddr_in6 *)&v[i++];
            d->sin6_family = AF_INET6;
            d->sin6_addr = ((struct sockaddr_in6 *)a->ai_addr)->sin6_addr;
        }
    }
    freeaddrinfo(res);
    if (n == 0) { r->err = -2; return; }
    r->addrs = v;
    r->naddrs = n;
}
static void req_perform(Req *r) {
    switch (r->kind) {
    case REQ_READ_FILE: req_read_file(r); break;
    case REQ_WRITE:
    case REQ_APPEND: req_write(r); break;
    case REQ_LIST_DIR: req_list_dir(r); break;
    case REQ_STAT: if (stat(r->path, &r->st) != 0) r->err = errno; break;
    case REQ_READ_LINE: req_read_line(r); break;
    case REQ_RESOLVE: req_resolve(r); break;
    case REQ_REALPATH:
        r->buf = realpath(r->path, NULL);
        if (!r->buf) {
            if (errno == ENOMEM) r->oom = 1; /* the task faults, as read_file does */
            else r->err = errno;
        }
        break;
    }
}
/* Frees an abandoned resolution (pool_resolve), which the pool thread owns, and ends its wait. */
static void req_drop_abandoned(Req *r) {
    free(r->addrs);
    free((char *)r->path);
    free(r);
    pending_done();
}
static void *pool_main(void *arg) {
    (void)arg;
    thr_register();
    for (;;) {
        pthread_mutex_lock(&pool_mx);
        while (!pool_head) pthread_cond_wait(&pool_cv, &pool_mx);
        Req *r = pool_head;
        pool_head = r->next;
        if (!pool_head) pool_tail = NULL;
        pthread_mutex_unlock(&pool_mx);
        lock(&r->lock);
        int gone = r->abandoned; /* abandoned while queued: skip the lookup */
        unlock(&r->lock);
        if (gone) {
            req_drop_abandoned(r);
            continue;
        }
        req_perform(r);
        lock(&r->lock); /* the task has switched out, or is spinning to re-check (A15) */
        if (r->abandoned) { /* a cancelled resolution: nobody waits, and the request is ours */
            unlock(&r->lock);
            req_drop_abandoned(r);
            continue;
        }
        r->done = 1;
        wake(r->t); /* under r->lock, which the task takes before it leaves (B6) */
        unlock(&r->lock); /* `r` may be gone from here on: it lives on the task's stack */
        pending_done(); /* after the wake is visible (A11) */
    }
    return NULL;
}
static void pool_start(void) {
    const char *e = getenv("ALANG_IO_THREADS");
    char *end = NULL;
    long n = e ? strtol(e, &end, 10) : 0;
    if (!e || !*e || *end || n < 1 || n > 64) n = 4;
    for (long i = 0; i < n; i++) {
        pthread_t th;
        if (pthread_create(&th, NULL, pool_main, NULL) != 0) {
            fputs("error[internal]: cannot start the file pool\n", stderr);
            _exit(101);
        }
        pthread_detach(th);
    }
}
/* Queues `r` for the pool, which counts in `pending` until it is done; returns holding r->lock. */
static void pool_submit(Req *r) {
    pthread_once(&pool_once, pool_start);
    r->t = cur_task();
    atomic_fetch_add(&pending, 1);
    lock(&r->lock);
    pthread_mutex_lock(&pool_mx);
    r->next = NULL;
    if (pool_tail) pool_tail->next = r; else pool_head = r;
    pool_tail = r;
    pthread_cond_signal(&pool_cv);
    pthread_mutex_unlock(&pool_mx);
}
/* Runs `r` on the pool and parks until it is done. `r` lives on the task's stack, so the wait is
 * not cancellable (plan B7): the request runs to completion. Then, if a cancellation is pending,
 * what the request allocated is freed and the task unwinds (spec 6.1: its result is discarded). */
static void pool_run(Req *r, const char *what, int32_t fid) {
    pool_submit(r);
    while (!r->done) { /* a wake before `done` is spurious (a cancellation) */
        park(&r->lock, what, fid);
        lock(&r->lock);
    }
    unlock(&r->lock);
    Task *me = cur_task();
    if (interrupt_pending(me)) {
        free(r->buf);
        for (size_t i = 0; i < r->n; i++) free(r->names[i]);
        free(r->names);
        free(r->addrs);
        raise_interrupt(me);
    }
}
/* Resolves `host` on the pool (N4 plan A9), cancellably, unlike the file requests (spec §3.3: a
 * `timeout` around a connect to a slow name must end on time). The request is malloc'd and owns a
 * copy of the host, so a cancelled task can leave at once: under r->lock it marks the request
 * abandoned and unwinds, and the pool thread frees the request and its result when getaddrinfo
 * returns, or skips the lookup if it is still queued (it still calls pending_done). So while an
 * abandoned lookup is in flight `pending` stays above 0, and a deadlock that follows the abandon
 * is reported only once the lookup returns. An abandoned request in flight at exit holds no alang object: run_to_end waits for tasks only, and the leak
 * check counts alang objects and sockets. 0 with the addresses in `*out` (the caller frees them),
 * or -2 for HostNotFound. */
static int pool_resolve(const char *host, const char *what, int32_t fid, struct sockaddr_storage **out, size_t *n) {
    Req *r = calloc(1, sizeof *r);
    char *h = strdup(host);
    if (!r || !h) OOM(fid);
    r->kind = REQ_RESOLVE;
    r->path = h;
    pool_submit(r);
    while (!r->done) {
        park(&r->lock, what, fid);
        lock(&r->lock);
        Task *me = cur_task();
        if (!r->done && interrupt_pending(me)) {
            r->abandoned = 1; /* from here on the pool thread owns `r` */
            unlock(&r->lock);
            raise_interrupt(me);
        }
    }
    unlock(&r->lock); /* done: the pool thread no longer touches `r` */
    int oom = r->oom, err = r->err;
    *out = r->addrs;
    *n = r->naddrs;
    free(h);
    free(r);
    Task *me = cur_task();
    if (oom || err || interrupt_pending(me)) {
        free(*out);
        *out = NULL;
        if (oom) OOM(fid);
        if (err) return -2;
        raise_interrupt(me);
    }
    return 0;
}

W rt_p_read_line(int32_t fid, W u) {
    yield_point(fid);
    (void)u;
    pthread_mutex_lock(&out_mx);
    out_flush(); /* a prompt is visible before we block */
    pthread_mutex_unlock(&out_mx);
    Req r = { .kind = REQ_READ_LINE };
    pool_run(&r, "read-line", fid);
    if (r.oom) { free(r.buf); OOM(fid); }
    if (!r.buf) return mk_ctor0(P_NONE);
    if (!valid_utf8((const unsigned char *)r.buf, r.len)) {
        free(r.buf);
        rt_fault(fid, "eval.io", "cannot read stdin: stdin did not contain valid UTF-8");
    }
    W s = mk_str(fid, r.buf, (int64_t)r.len);
    free(r.buf);
    return mk_ctor1(fid, P_SOME, s);
}
static int has_nul(Str *s) { return (int64_t)strlen(s->b) != s->len; }
/* (Err (Other m)), with `m` a C string. */
static W io_other(int32_t fid, const char *m) {
    return mk_ctor1(fid, P_ERR, mk_ctor1(fid, P_OTHER, mk_str(fid, m, (int64_t)strlen(m))));
}
/* strerror_r in either flavour (XSI returns int, GNU returns char *) into a caller buffer. */
static const char *err_text(int e, char *b, size_t n) {
#if defined(__GLIBC__) && defined(_GNU_SOURCE)
    return strerror_r(e, b, n);
#else
    if (strerror_r(e, b, n) != 0) snprintf(b, n, "Unknown error %d", e);
    return b;
#endif
}
/* Rust's io::Error Display for an OS error, `<strerror> (os error N)`, into `b`. */
static const char *os_text(int e, char *b, size_t n) {
    char eb[200];
    snprintf(b, n, "%s (os error %d)", err_text(e, eb, sizeof eb), e);
    return b;
}
/* (Err e) for an errno, mapped as alang-interp/src/os.rs maps io::Error. EPERM and EACCES both
   map to PermissionDenied, as Rust's ErrorKind does; the default arm's text matches Rust's
   io::Error Display. */
static W io_err(int32_t fid, int e) {
    int p;
    switch (e) {
    case ENOENT: p = P_NOT_FOUND; break;
    case EACCES:
    case EPERM: p = P_PERMISSION_DENIED; break;
    case EEXIST: p = P_ALREADY_EXISTS; break;
    case EISDIR: p = P_IS_DIRECTORY; break;
    default: {
        char m[256];
        return io_other(fid, os_text(e, m, sizeof m));
    }
    }
    return mk_ctor1(fid, P_ERR, mk_ctor0(p));
}
#define NUL_PATH "file name contained an unexpected NUL byte"

/* read-file, or read-file-bytes when `raw`: the same request, without the UTF-8 check. */
static W read_file(int32_t fid, W p, int raw) {
    Str *path = want_str(fid, p);
    if (has_nul(path)) return io_other(fid, NUL_PATH);
    pthread_mutex_lock(&out_mx);
    out_flush(); /* output so far is visible before a read that may block (a fifo, a terminal) */
    pthread_mutex_unlock(&out_mx);
    Req q = { .kind = REQ_READ_FILE, .path = path->b };
    pool_run(&q, raw ? "read-file-bytes" : "read-file", fid);
    if (q.oom) { free(q.buf); OOM(fid); }
    const char *b = q.buf ? q.buf : "";
    W r;
    if (q.err) r = io_err(fid, q.err);
    else if (raw) r = mk_ctor1(fid, P_OK, mk_bytes(fid, b, (int64_t)q.len));
    else if (!valid_utf8((const unsigned char *)b, q.len)) r = io_other(fid, "invalid utf-8");
    else r = mk_ctor1(fid, P_OK, mk_str(fid, b, (int64_t)q.len));
    free(q.buf);
    return r;
}
W rt_p_read_file(int32_t fid, W p) {
    yield_point(fid);
    return read_file(fid, p, 0);
}
W rt_p_read_file_bytes(int32_t fid, W p) {
    yield_point(fid);
    return read_file(fid, p, 1);
}
/* Writes d[0..n): `d` is borrowed from a String or Bytes the parked task's frame keeps alive. */
static W write_file(int32_t fid, W p, const void *d, int64_t n, int append, const char *what) {
    Str *path = want_str(fid, p);
    if (has_nul(path)) return io_other(fid, NUL_PATH);
    Req q = { .kind = append ? REQ_APPEND : REQ_WRITE, .path = path->b, .data = d, .dlen = (size_t)n };
    pool_run(&q, what, fid);
    if (q.err == -1) return io_other(fid, "failed to write whole buffer");
    if (q.err) return io_err(fid, q.err);
    return mk_ctor1(fid, P_OK, UNIT);
}
W rt_p_write_file(int32_t fid, W s, W p) {
    yield_point(fid);
    Str *x = want_str(fid, s);
    return write_file(fid, p, x->b, x->len, 0, "write-file");
}
W rt_p_append_file(int32_t fid, W s, W p) {
    yield_point(fid);
    Str *x = want_str(fid, s);
    return write_file(fid, p, x->b, x->len, 1, "append-file");
}
W rt_p_write_file_bytes(int32_t fid, W b, W p) {
    yield_point(fid);
    Byt *x = want_bytes(fid, b);
    return write_file(fid, p, x->b, x->len, 0, "write-file-bytes");
}
static int cmp_cstr(const void *a, const void *b) { return strcmp(*(char *const *)a, *(char *const *)b); }
W rt_p_list_dir(int32_t fid, W p) {
    yield_point(fid);
    Str *path = want_str(fid, p);
    if (has_nul(path)) return io_other(fid, NUL_PATH);
    Req q = { .kind = REQ_LIST_DIR, .path = path->b };
    pool_run(&q, "list-dir", fid);
    char **names = q.names;
    size_t n = q.n;
    if (q.oom) {
        for (size_t i = 0; i < n; i++) free(names[i]);
        free(names);
        OOM(fid);
    }
    W r;
    int bad = 0;
    for (size_t i = 0; i < n; i++)
        if (!valid_utf8((const unsigned char *)names[i], strlen(names[i]))) bad = 1;
    if (q.err) r = io_err(fid, q.err);
    else if (bad) r = io_other(fid, "invalid utf-8");
    else {
        if (n > 1) qsort(names, n, sizeof *names, cmp_cstr);
        W a = mk_array(fid, (int64_t)n);
        for (size_t i = 0; i < n; i++) arr_words(a)[i] = mk_str(fid, names[i], (int64_t)strlen(names[i]));
        r = mk_ctor1(fid, P_OK, a);
    }
    for (size_t i = 0; i < n; i++) free(names[i]);
    free(names);
    return r;
}
W rt_p_file_info(int32_t fid, W p) {
    yield_point(fid);
    Str *path = want_str(fid, p);
    if (has_nul(path)) return io_other(fid, NUL_PATH);
    Req q = { .kind = REQ_STAT, .path = path->b };
    pool_run(&q, "file-info", fid);
    if (q.err) return io_err(fid, q.err);
    struct stat st = q.st;
#ifdef __APPLE__
    int64_t ts = st.st_mtimespec.tv_sec, tn = st.st_mtimespec.tv_nsec;
#else
    int64_t ts = st.st_mtim.tv_sec, tn = st.st_mtim.tv_nsec;
#endif
    /* Milliseconds since the epoch, truncated toward zero like alang-interp's os::file_info:
       tn is always >= 0, so before the epoch the floor must be bumped up by one. */
    int64_t mt = ts * 1000 + tn / 1000000;
    if (ts < 0 && tn % 1000000 != 0) mt += 1;
    W info = rt_alloc_ctor(fid, alang_prelude_ctors[P_FILE_INFO], 3);
    rt_init_field(info, 0, mk_int((int64_t)st.st_size));
    rt_init_field(info, 1, mk_bool(S_ISDIR(st.st_mode)));
    rt_init_field(info, 2, mk_int(mt));
    return mk_ctor1(fid, P_OK, info);
}
/* `(real-path p)` (N7a): realpath(3), as alang-interp's os::real_path (std::fs::canonicalize). */
W rt_p_real_path(int32_t fid, W p) {
    yield_point(fid);
    Str *path = want_str(fid, p);
    if (has_nul(path)) return io_other(fid, NUL_PATH);
    Req q = { .kind = REQ_REALPATH, .path = path->b };
    pool_run(&q, "real-path", fid);
    if (q.oom) OOM(fid);
    if (q.err) return io_err(fid, q.err);
    W r;
    if (!valid_utf8((const unsigned char *)q.buf, strlen(q.buf))) r = io_other(fid, "invalid utf-8");
    else r = mk_ctor1(fid, P_OK, mk_str(fid, q.buf, (int64_t)strlen(q.buf)));
    free(q.buf);
    return r;
}
W rt_p_env_var(int32_t fid, W n) {
    yield_point(fid);
    Str *name = want_str(fid, n);
    if (name->len == 0 || has_nul(name) || memchr(name->b, '=', (size_t)name->len)) return mk_ctor0(P_NONE);
    const char *v = getenv(name->b);
    if (!v || !valid_utf8((const unsigned char *)v, strlen(v))) return mk_ctor0(P_NONE);
    return mk_ctor1(fid, P_SOME, mk_str(fid, v, (int64_t)strlen(v)));
}
W rt_p_cwd(int32_t fid, W u) {
    yield_point(fid);
    (void)u;
    char *d = getcwd(NULL, 0);
    if (!d) {
        int e = errno;
        char eb[200];
        rt_fault(fid, "eval.io", "cannot read the working directory: %s (os error %d)", err_text(e, eb, sizeof eb), e);
    }
    if (!valid_utf8((const unsigned char *)d, strlen(d))) {
        free(d);
        rt_fault(fid, "eval.io", "cannot read the working directory: the working directory is not valid UTF-8");
    }
    W s = mk_str(fid, d, (int64_t)strlen(d));
    free(d);
    return s;
}
/* ---- the timer thread (A3) ---------------------------------------------------------------- */
/* A timer wakes `t`, or (N7a) expires the within whose record is `w` (then `t` is NULL). */
typedef struct { int64_t at; uint64_t seq; Task *t; Handler *w; } Timer;
static Lock tlock; /* the heap */
static Timer *theap;
static size_t tn, tcap;
static uint64_t tseq;
static pthread_mutex_t tmx = PTHREAD_MUTEX_INITIALIZER;
static pthread_cond_t tcv; /* CLOCK_MONOTONIC where supported */
static int tkick;
static pthread_once_t tonce = PTHREAD_ONCE_INIT;

static int64_t mono_ms(void) {
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (int64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000;
}
static struct timespec abs_deadline(int64_t at) {
    struct timespec ts;
#ifdef __APPLE__
    /* no pthread_condattr_setclock here: express the monotonic deadline on the realtime clock */
    int64_t d = at - mono_ms();
    if (d < 0) d = 0;
    /* At most a day: macOS's pthread_cond_timedwait may overflow on a far deadline (a saturated
     * INT_MAX63 one) and spin the timer thread. The timer loop re-checks the heap when it wakes. */
    if (d > 86400000) d = 86400000;
    clock_gettime(CLOCK_REALTIME, &ts);
    int64_t ns = (int64_t)ts.tv_nsec + (d % 1000) * 1000000;
    ts.tv_sec += (time_t)(d / 1000 + ns / 1000000000);
    ts.tv_nsec = (long)(ns % 1000000000);
#else
    ts.tv_sec = (time_t)(at / 1000);
    ts.tv_nsec = (long)(at % 1000) * 1000000L;
#endif
    return ts;
}
static int timer_less(Timer a, Timer b) { return a.at < b.at || (a.at == b.at && a.seq < b.seq); }
/* The heap is a binary min-heap under tlock. Each armed task knows its slot (Task.tpos), so a
 * timer is removed in O(log n); a task has at most one armed timer. A within's record knows its
 * own (Handler.tpos): a task in a `sleep` under `within`s has several. */
static size_t *tpos_of(Timer x) { return x.w ? &x.w->tpos : &x.t->tpos; }
static void theap_set(size_t i, Timer x) {
    theap[i] = x;
    *tpos_of(x) = i + 1;
}
static void theap_up(size_t i, Timer x) {
    while (i > 0) {
        size_t p = (i - 1) / 2;
        if (!timer_less(x, theap[p])) break;
        theap_set(i, theap[p]);
        i = p;
    }
    theap_set(i, x);
}
static void theap_down(size_t i, Timer x) {
    for (;;) {
        size_t c = 2 * i + 1;
        if (c >= tn) break;
        if (c + 1 < tn && timer_less(theap[c + 1], theap[c])) c++;
        if (!timer_less(theap[c], x)) break;
        theap_set(i, theap[c]);
        i = c;
    }
    theap_set(i, x);
}
static void theap_push(Timer x) {
    if (tn == tcap) {
        tcap = tcap ? tcap * 2 : 16;
        theap = realloc(theap, tcap * sizeof(Timer));
        if (!theap) {
            fputs("error[eval.out_of_memory]: the runtime ran out of memory\n", stderr);
            _exit(101);
        }
    }
    theap_up(tn++, x);
}
/* Removes the timer in slot `i` and returns it; its task (or record) is then unarmed. */
static Timer theap_remove(size_t i) {
    Timer top = theap[i], x = theap[--tn];
    *tpos_of(top) = 0;
    if (i < tn) {
        if (i > 0 && timer_less(x, theap[(i - 1) / 2])) theap_up(i, x);
        else theap_down(i, x);
    }
    return top;
}
/* Fires due timers. Each is popped and its task woken under tlock, which the task takes before it
 * leaves its wait (plan B6). The lock order is tlock, then sched_mx.
 *
 * A within's deadline (N7a) is popped and marked expired under tlock, which its record takes before
 * it is freed (within_end), so the record is alive then, and so is its task (the record is in the
 * task's frames, or in a continuation, which holds a reference to the task). Its task, pinned by a
 * reference, is then told to unwind as for a cancellation: it leaves its channel and is woken
 * (interpreter: expire_within, interrupt_wake). That is done after tlock is released, so tlock
 * stays a short spinlock and no tlock -> rlock or channel-lock order is added.
 *
 * The task can leave its wait, unwind and retire while this thread is still inside
 * interrupt_wake, whose leave_channel then drops the last channel reference here. So each expiry
 * counts in `expiring` from tlock (while its task is still alive, so before tasks_alive can reach
 * 0) to the end of its task_unref, and run_to_end waits for both counts before the leak check.
 * A scope's fault (task_finish) and a cancel (request_cancel) need no such count: their
 * interrupt_wake runs on a task that retires only after it returns. */
#define EXPIRE_BATCH 16
static void *timer_main(void *arg) {
    (void)arg;
    thr_register();
    const char *pause = getenv("ALANG_TEST_EXPIRE_PAUSE_MS"); /* see leave_channel */
    long pause_ms = pause ? strtol(pause, NULL, 10) : 0;
    for (;;) {
        lock(&tlock);
        int64_t now = mono_ms(), next = -1;
        Task *expired[EXPIRE_BATCH];
        int nexp = 0;
        while (tn > 0 && theap[0].at <= now && nexp < EXPIRE_BATCH) {
            Timer x = theap_remove(0);
            if (x.w) {
                Task *o = x.w->wtask;
                atomic_store(&x.w->expired, 1);
                atomic_fetch_add(&o->interrupts, 1);
                atomic_fetch_add(&o->refs, 1);
                atomic_fetch_add(&expiring, 1);
                expired[nexp++] = o;
                continue;
            }
            wake(x.t);
            pending_done(); /* after the wake is visible (A11) */
        }
        if (tn > 0) next = theap[0].at;
        unlock(&tlock);
        for (int i = 0; i < nexp; i++) {
            leave_channel(expired[i], pause_ms); /* as interrupt_wake */
            wake(expired[i]);
            pending_done();
            /* This may free the Task here, on the timer thread, after retire() has signalled
             * done_cv: harmless, the task is off the live list by then and nothing reads it. */
            task_unref(expired[i]);
            pthread_mutex_lock(&done_mx);
            atomic_fetch_sub(&expiring, 1);
            pthread_cond_broadcast(&done_cv);
            pthread_mutex_unlock(&done_mx);
        }
        if (nexp == EXPIRE_BATCH) continue; /* more may be due */
        pthread_mutex_lock(&tmx);
        if (!tkick) {
            if (next < 0) {
                pthread_cond_wait(&tcv, &tmx);
            } else {
                struct timespec ts = abs_deadline(next);
                pthread_cond_timedwait(&tcv, &tmx, &ts);
            }
        }
        tkick = 0;
        pthread_mutex_unlock(&tmx);
    }
    return NULL;
}
static void timer_start(void) {
    pthread_condattr_t ca;
    pthread_condattr_init(&ca);
#ifndef __APPLE__
    pthread_condattr_setclock(&ca, CLOCK_MONOTONIC);
#endif
    pthread_cond_init(&tcv, &ca);
    pthread_condattr_destroy(&ca);
    pthread_t th;
    if (pthread_create(&th, NULL, timer_main, NULL) != 0) {
        fputs("error[internal]: cannot start the timer thread\n", stderr);
        _exit(101);
    }
    pthread_detach(th);
}
/* Tells the timer thread the heap changed, so it recomputes its wait. */
static void timer_kick(void) {
    pthread_mutex_lock(&tmx);
    tkick = 1;
    pthread_cond_signal(&tcv);
    pthread_mutex_unlock(&tmx);
}
/* Arms a timer waking `t` at `at` (monotonic ms). Under tlock; `t` has no armed timer, and the
 * timer thread was started (pthread_once, never under the tlock spinlock). */
static void arm_locked(Task *t, int64_t at) {
    atomic_fetch_add(&pending, 1);
    theap_push((Timer){ at, tseq++, t, NULL });
    timer_kick();
}
/* Arms the deadline of the within whose record is `h` at `at` (N7a). Under tlock, as arm_locked. */
static void arm_within_locked(Handler *h, int64_t at) {
    h->armed = 1;
    atomic_fetch_add(&pending, 1);
    theap_push((Timer){ at, tseq++, NULL, h });
    timer_kick();
}
/* A within's record is being freed (handler_free): its deadline is disarmed if it has not fired,
 * and once it has (or the within had expired at once), it no longer counts in its task's
 * interrupts. Takes tlock: after it, the timer thread is done with the record. */
static void within_end(Handler *h) {
    if (h->armed) {
        lock(&tlock);
        if (h->tpos) {
            theap_remove(h->tpos - 1);
            pending_done();
        }
        unlock(&tlock);
    }
    if (atomic_load(&h->expired)) atomic_fetch_sub(&h->wtask->interrupts, 1);
}
/* Removes `t`'s armed timer. Under tlock; 0 if it has none (it fired). */
static int disarm_locked(Task *t) {
    if (!t->tpos) return 0;
    theap_remove(t->tpos - 1);
    pending_done();
    return 1;
}
/* The monotonic ms `n` ms from now, rounded up: the truncated clock the timer thread reads must
 * not fire a whole ms early. At most INT_MAX63, as in the interpreter (deadline_after), so a huge
 * `n` can't overflow. */
static int64_t deadline_after(int64_t n) {
    struct timespec now;
    clock_gettime(CLOCK_MONOTONIC, &now);
    int64_t t = (int64_t)now.tv_sec * 1000 + (now.tv_nsec + 999999) / 1000000;
    return n > INT_MAX63 - t ? INT_MAX63 : t + n;
}
/* `(sleep ms)`. Cancellable: after every wake, a cancellation is checked before the deadline, as
 * in the interpreter; a spurious wake re-arms the same deadline. */
W rt_p_sleep(int32_t fid, W ms) {
    yield_point(fid);
    int64_t n = want_int(fid, ms);
    pthread_mutex_lock(&out_mx);
    out_flush();
    pthread_mutex_unlock(&out_mx);
    if (n <= 0) {
        yield_now();
        return UNIT;
    }
    int64_t at = deadline_after(n);
    pthread_once(&tonce, timer_start);
    lock(&tlock);
    arm_locked(cur_task(), at);
    for (;;) {
        park(&tlock, "sleep", fid);
        Task *me = cur_task();
        lock(&tlock);
        int fired = !disarm_locked(me);
        if (interrupt_pending(me)) {
            unlock(&tlock);
            raise_interrupt(me);
        }
        if (fired) break;
        arm_locked(me, at);
    }
    unlock(&tlock);
    return UNIT;
}
W rt_p_now_ms(int32_t fid, W u) {
    yield_point(fid);
    (void)u;
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    int64_t ns = (int64_t)(t.tv_sec - t0.tv_sec) * 1000000000LL + (int64_t)(t.tv_nsec - t0.tv_nsec);
    return mk_int(ns / 1000000);
}
W rt_p_wall_ms(int32_t fid, W u) {
    yield_point(fid);
    (void)u;
    struct timespec t;
    clock_gettime(CLOCK_REALTIME, &t);
    return mk_int((int64_t)t.tv_sec * 1000 + t.tv_nsec / 1000000);
}
/* 63 bits of OS entropy: `mk_int` drops bit 63. Not a yield point; a failure ends the run. */
W rt_p_random_seed(int32_t fid, W u) {
    (void)u;
    uint64_t v;
    if (getentropy(&v, sizeof v) != 0) INTERNAL(fid, "cannot read OS entropy");
    return mk_int((int64_t)v);
}
/* ---- networking (N4) --------------------------------------------------------------------- */
/* Eleven socket builtins on non-blocking descriptors (mirroring alang-interp/src/net.rs and
 * machine.rs's net_prim). Names resolve on the IO pool (REQ_RESOLVE); a task waiting on a socket
 * parks, and the poller thread below wakes it.
 *
 * Resolution is a pool request, but unlike the file requests (plan B7) a cancellation withdraws it
 * at once (pool_resolve): a `timeout` around a connect to a name whose lookup hangs ends on time.
 * IP literals and malformed hosts never reach the pool. */

/* ---- the poller (N4 plan A5) -----------------------------------------------------------
 * One thread, kqueue on macOS and epoll on Linux, with one-shot interest. An event's udata is
 * (slot << 32 | gen): the slot table maps it to the SockO under plock, and a stale event (the
 * socket was freed, or its slot reused) carries another gen and is ignored.
 *
 * Lock order: plock, then the socket's lock; then sched_mx (inside wake and pending_done). Nobody
 * takes plock while holding a socket's lock, so a socket gets its slot before it is locked, and a
 * socket's `gen` is copied into it when the slot is taken (sock_arm reads it under the socket's
 * lock alone).
 *
 * Waiting: under s->lock, an operation sets s->rwait or s->wwait to itself, counts in `pending`,
 * arms one-shot interest and parks (sock_wait). From the park until whoever clears the waiter
 * (the poller on an event, sock_close, or the task itself after a cancel's wake) calls
 * pending_done, the wait is pending, so the scheduler never calls it a deadlock. The waker clears
 * the waiter, wakes the task, then calls pending_done, all under s->lock (plan A14: a reader or
 * accepter that has been woken but hasn't run yet holds no slot; a writer keeps `writer` from
 * its write's start to its end). The woken task re-takes s->lock and retries its syscall; any
 * wake may be spurious.
 *
 * tcp-shutdown takes no slot: under a parked write it shuts the descriptor's write side, which
 * wakes the writer (the descriptor is writable), and its retried send fails with EPIPE, so the
 * write ends in (Err (Reset)) with the rest unsent.
 *
 * Freeing versus an event: sock_destroy releases the slot under plock (gen++), then takes and
 * drops s->lock before the free. The poller looks a slot up under plock and takes s->lock before
 * releasing plock, so once the slot is released either the poller already holds s->lock (and
 * sock_destroy waits for it) or it will find another gen. No waiter can exist when the object is
 * freed: a parked operation's frame holds a reference.
 *
 * Closing: sock_close (tcp-close, listener-close) closes the descriptor under s->lock and wakes
 * both waiters, which then see `closed`. kqueue and epoll drop a closed descriptor's interest; an
 * event already read for it finds the socket closed and no waiter.
 *
 * Two consequences of the lock order. (1) A bounded priority inversion: the poller spins on
 * s->lock while holding plock, so a task making or freeing another socket spins on plock until
 * that socket's holder is done; every hold of a socket's lock is a few syscalls, never a park (a
 * park releases it). A TlsConn's hold also makes alang_tls_* calls, which are Rust, never call
 * back into the runtime and do no IO; the one that can take long, the feed that runs the
 * certificate verifier (N6 plan A18), runs in tls-connect with the lock released. (2) Never
 * rt_dec while holding a socket's lock: rt_dec may free a socket, and sock_destroy takes plock.
 * (3) Nothing that can allocate a runtime value or fault runs under a socket's lock: an
 * eval.out_of_memory fault unwinds, and the unwind's cleanups (drop_word, writer_release) take
 * the lock again. Copy what the value needs out under the lock, unlock, then build it.
 *
 * kqueue: EV_ERROR is reported only for a changelist entry, and the poller's kevent has an empty
 * changelist, so it can't appear (it is treated as both directions anyway). EV_EOF needs nothing:
 * the woken task retries its syscall, which reports the end of input or the error. */
typedef struct { SockO *s; uint32_t gen; } PSlot;
static Lock plock;
static PSlot *pslots;
static uint32_t pslot_n, pslot_cap, *pslot_free, pslot_free_n, pslot_free_cap;
static int pfd = -1;
static pthread_once_t ponce = PTHREAD_ONCE_INIT;

/* Closes a socket descriptor. socks_open counts descriptors from their birth (socket(),
 * accept()) to this close, whether or not an object owns them yet (plan A21). The failures below
 * end the run with die/OOM (flushed, through fault_tail): safe on the poller thread, which holds
 * no output lock and has no task, and from rt_dec, which then never returns. */
static void fd_close(int fd) {
    close(fd);
    atomic_fetch_sub(&socks_open, 1);
}
/* Gives `s` a slot. Under plock. */
static void pslot_take(SockO *s) {
    uint32_t i;
    if (pslot_free_n) {
        i = pslot_free[--pslot_free_n];
    } else {
        if (pslot_n == pslot_cap) {
            pslot_cap = pslot_cap ? pslot_cap * 2 : 64;
            pslots = realloc(pslots, pslot_cap * sizeof *pslots);
            if (!pslots) OOM(-1);
        }
        i = pslot_n++;
        pslots[i].gen = 0;
    }
    pslots[i].s = s;
    s->slot = i;
    s->gen = pslots[i].gen;
}
/* Frees slot `i`: a later event for it carries the old gen. Under plock. */
static void pslot_release(uint32_t i) {
    pslots[i].s = NULL;
    pslots[i].gen++;
    if (pslot_free_n == pslot_free_cap) {
        pslot_free_cap = pslot_free_cap ? pslot_free_cap * 2 : 64;
        pslot_free = realloc(pslot_free, pslot_free_cap * sizeof *pslot_free);
        if (!pslot_free) OOM(-1);
    }
    pslot_free[pslot_free_n++] = i;
}
/* Arms one-shot interest for `s`'s waiters. Under s->lock, on an open socket; 0 or an errno.
 * kqueue: one filter per direction, so only `write`'s. epoll: one registration holds both
 * directions, so it is armed with the union of the directions that have a waiter. */
static int sock_arm(SockO *s, int write) {
    uint64_t u = ((uint64_t)s->slot << 32) | s->gen;
#ifdef ALANG_KQUEUE
    struct kevent ev;
    EV_SET(&ev, s->fd, write ? EVFILT_WRITE : EVFILT_READ, EV_ADD | EV_ONESHOT, 0, 0, (void *)(uintptr_t)u);
    return kevent(pfd, &ev, 1, NULL, 0, NULL) < 0 ? errno : 0;
#else
    (void)write;
    struct epoll_event ev;
    memset(&ev, 0, sizeof ev);
    ev.events = (s->rwait ? EPOLLIN : 0) | (s->wwait ? EPOLLOUT : 0);
    if (!ev.events) return 0;
    ev.events |= EPOLLONESHOT;
    ev.data.u64 = u;
    if (epoll_ctl(pfd, s->registered ? EPOLL_CTL_MOD : EPOLL_CTL_ADD, s->fd, &ev) < 0) return errno;
    s->registered = 1;
    return 0;
#endif
}
/* Clears and wakes `*slot`'s task, if any (plan A14). Under the socket's lock. */
static void sock_wake(Task **slot) {
    Task *t = *slot;
    if (!t) return;
    *slot = NULL;
    wake(t);
    pending_done(); /* after the wake is visible (A11) */
}
/* An event for udata `u`: readable (or an error/hangup) wakes the reader, writable the writer. */
static void poll_event(uint64_t u, int rd, int wr) {
    uint32_t i = (uint32_t)(u >> 32), g = (uint32_t)u;
    lock(&plock);
    SockO *s = i < pslot_n && pslots[i].gen == g ? pslots[i].s : NULL;
    if (!s) {
        unlock(&plock);
        return;
    }
    lock(&s->lock);
    unlock(&plock);
    if (rd) sock_wake(&s->rwait);
    if (wr) sock_wake(&s->wwait);
#ifndef ALANG_KQUEUE
    /* The one-shot registration fired for both directions: re-arm for a waiter left. */
    int e = !s->closed && (s->rwait || s->wwait) ? sock_arm(s, 0) : 0;
    if (e) die(-1, "internal", "cannot watch a socket: %s", strerror(e));
#endif
    unlock(&s->lock);
}
static void *poller_main(void *arg) {
    (void)arg;
    thr_register();
    for (;;) {
#ifdef ALANG_KQUEUE
        struct kevent ev[64];
        int n = kevent(pfd, NULL, 0, ev, 64, NULL);
        if (n < 0) {
            if (errno == EINTR) continue;
            die(-1, "internal", "the socket poller failed: %s", strerror(errno));
        }
        for (int i = 0; i < n; i++) {
            int err = (ev[i].flags & EV_ERROR) != 0;
            poll_event((uint64_t)(uintptr_t)ev[i].udata, err || ev[i].filter == EVFILT_READ,
                       err || ev[i].filter == EVFILT_WRITE);
        }
#else
        struct epoll_event ev[64];
        int n = epoll_wait(pfd, ev, 64, -1);
        if (n < 0) {
            if (errno == EINTR) continue;
            die(-1, "internal", "the socket poller failed: %s", strerror(errno));
        }
        for (int i = 0; i < n; i++) {
            uint32_t e = ev[i].events;
            poll_event(ev[i].data.u64, (e & (EPOLLIN | EPOLLHUP | EPOLLERR)) != 0,
                       (e & (EPOLLOUT | EPOLLHUP | EPOLLERR)) != 0);
        }
#endif
    }
    return NULL;
}
static void poller_start(void) {
#ifdef ALANG_KQUEUE
    pfd = kqueue();
    if (pfd >= 0) fcntl(pfd, F_SETFD, FD_CLOEXEC);
#else
    pfd = epoll_create1(EPOLL_CLOEXEC);
#endif
    if (pfd < 0) die(-1, "internal", "cannot start the socket poller: %s", strerror(errno));
    pthread_t th;
    if (pthread_create(&th, NULL, poller_main, NULL) != 0) die(-1, "internal", "cannot start the socket poller");
    pthread_detach(th);
}
/* Parks the current task until `s` may be ready in direction `write`, is closed, or the task is
 * cancelled. Under s->lock on entry and on return; the caller retries its syscall. On a
 * cancellation it clears its own waiter (if no waker did), unlocks and unwinds: the caller's
 * cleanups free what its frame holds. The poller was started (pthread_once, outside the lock). */
static void sock_wait(SockO *s, int write, const char *what, int32_t fid) {
    Task *me = cur_task();
    Task **slot = write ? &s->wwait : &s->rwait;
    *slot = me;
    atomic_fetch_add(&pending, 1);
    int e = sock_arm(s, write);
    if (e) die(fid, "internal", "cannot watch a socket: %s", strerror(e));
    park(&s->lock, what, fid);
    lock(&s->lock);
    me = cur_task();
    if (*slot == me) { /* woken by a cancel (or spuriously), not by the poller or a close */
        *slot = NULL;
        pending_done();
    }
    if (interrupt_pending(me)) {
        unlock(&s->lock);
        raise_interrupt(me);
    }
}
#ifdef ALANG_TLS
static void tls_shut(SockO *s);
static void tls_release(SockO *s);
#endif
/* Closes `s` once and wakes both waiters, which see `closed`. A TlsConn first queues close_notify
 * and makes one non-blocking attempt to send it (N6 plan A7). Under s->lock. */
static void sock_close_locked(SockO *s) {
    if (s->closed) return;
#ifdef ALANG_TLS
    if (s->tls) tls_shut(s);
#endif
    s->closed = 1;
    fd_close(s->fd);
    sock_wake(&s->rwait);
    sock_wake(&s->wwait);
}
/* rt_dec of the last reference (never parks). See the protocol above. A TlsConn closes as
 * tls-close does (N6 plan A7), then frees its AlangTls, which never calls back into the runtime,
 * so this is safe under the lock. */
static void sock_destroy(SockO *s) {
    lock(&plock);
    pslot_release(s->slot);
    unlock(&plock);
    lock(&s->lock); /* waits out a poller event that found `s` before the release */
    if (s->rwait || s->wwait || s->writer) INTERNAL(-1, "a socket was freed with a waiter");
    sock_close_locked(s);
#ifdef ALANG_TLS
    tls_release(s);
#endif
    unlock(&s->lock);
    free(s->sni);
}
/* tcp-close, listener-close (plan A15), tls-close (N6 plan A21). */
static void sock_close(SockO *s) {
    lock(&s->lock);
    sock_close_locked(s);
    unlock(&s->lock);
}

/* ---- sockets: making them, addresses, errors --------------------------------------------- */
/* A new socket object owning open (counted) descriptor `fd`, with its cached addresses (`peer` NULL: none). */
static W sock_obj(int32_t fid, uint16_t tag, int fd, const struct sockaddr_storage *local,
                  const struct sockaddr_storage *peer) {
    W w = new_shared(fid, tag, sizeof(SockO));
    SockO *s = AS(SockO, w);
    s->fd = fd;
    if (local) s->local = *local;
    if (peer) s->peer = *peer;
    lock(&plock);
    pslot_take(s);
    unlock(&plock);
    return w;
}
static void drop_word(W *w) { if (*w) rt_dec(*w); } /* a cleanup; 0: nothing to drop */
static void free_addrs(struct sockaddr_storage **p) { free(*p); }
static void free_buf(unsigned char **p) { free(*p); }

static socklen_t sa_len(const struct sockaddr_storage *a) {
    return a->ss_family == AF_INET6 ? (socklen_t)sizeof(struct sockaddr_in6) : (socklen_t)sizeof(struct sockaddr_in);
}
static int sa_port(const struct sockaddr_storage *a) {
    return ntohs(a->ss_family == AF_INET6 ? ((const struct sockaddr_in6 *)a)->sin6_port
                                          : ((const struct sockaddr_in *)a)->sin_port);
}
static void sa_set_port(struct sockaddr_storage *a, int port) {
    if (a->ss_family == AF_INET6) ((struct sockaddr_in6 *)a)->sin6_port = htons((uint16_t)port);
    else ((struct sockaddr_in *)a)->sin_port = htons((uint16_t)port);
}
/* Address text (plan A9), as Rust's IpAddr Display prints it: dotted decimal; RFC 5952 for IPv6
 * (lowercase hex, the first longest run of two or more zero groups as `::`), with only the
 * IPv4-mapped form (`::ffff:1.2.3.4`) in dotted decimal. inet_ntop also prints the deprecated
 * IPv4-compatible form (`::1.2.3.4`), which Rust prints as `::102:304`, so this is by hand.
 * Scope ids are dropped. `out` holds at least 48 bytes. */
static char *ip_text(const struct sockaddr_storage *a, char *out) {
    if (a->ss_family != AF_INET6) {
        const unsigned char *b = (const unsigned char *)&((const struct sockaddr_in *)a)->sin_addr;
        snprintf(out, 48, "%u.%u.%u.%u", b[0], b[1], b[2], b[3]);
        return out;
    }
    const unsigned char *b = ((const struct sockaddr_in6 *)a)->sin6_addr.s6_addr;
    unsigned w[8];
    for (int i = 0; i < 8; i++) w[i] = (unsigned)b[2 * i] << 8 | b[2 * i + 1];
    if (!w[0] && !w[1] && !w[2] && !w[3] && !w[4] && w[5] == 0xffff) {
        snprintf(out, 48, "::ffff:%u.%u.%u.%u", b[12], b[13], b[14], b[15]);
        return out;
    }
    int best = -1, blen = 0;
    for (int i = 0; i < 8;) {
        if (w[i]) { i++; continue; }
        int j = i;
        while (j < 8 && !w[j]) j++;
        if (j - i > blen) { best = i; blen = j - i; }
        i = j;
    }
    if (blen < 2) best = -1;
    char *p = out;
    for (int i = 0; i < 8;) {
        if (i == best) {
            *p++ = ':';
            *p++ = ':';
            i += blen;
            continue;
        }
        if (p != out && p[-1] != ':') *p++ = ':';
        p += sprintf(p, "%x", w[i]);
        i++;
    }
    *p = 0;
    return out;
}
/* `host:port`, IPv6 bracketed (plan A2). `out` holds at least 64 bytes. */
static char *addr_text(const struct sockaddr_storage *a, char *out) {
    char ip[48];
    ip_text(a, ip);
    snprintf(out, 64, a->ss_family == AF_INET6 ? "[%s]:%d" : "%s:%d", ip, sa_port(a));
    return out;
}
/* (Pair host port), the host as address text. */
static W addr_pair(int32_t fid, const struct sockaddr_storage *a) {
    char ip[48];
    ip_text(a, ip);
    W p = rt_alloc_ctor(fid, alang_prelude_ctors[P_PAIR], 2);
    rt_init_field(p, 0, mk_str(fid, ip, (int64_t)strlen(ip)));
    rt_init_field(p, 1, mk_int(sa_port(a)));
    return p;
}

static W net_ok(int32_t fid, W v) { return mk_ctor1(fid, P_OK, v); }
static W net_errc(int32_t fid, int p) { return mk_ctor1(fid, P_ERR, mk_ctor0(p)); }
/* The NetError for an errno by plan A10's table (as alang-interp's NetErr::from), or -2 for
 * HostNotFound. Any other errno is (NetOther "<strerror> (os error N)"), Rust's io::Error text. */
static W net_error(int32_t fid, int e) {
    int p;
    switch (e) {
    case -2: p = P_HOST_NOT_FOUND; break;
    case ECONNREFUSED: p = P_REFUSED; break;
    case ECONNRESET:
    case ECONNABORTED:
    case EPIPE: p = P_RESET; break;
    case ENETUNREACH:
    case EHOSTUNREACH:
    case ENETDOWN:
    case EHOSTDOWN: p = P_UNREACHABLE; break;
    case EADDRINUSE: p = P_ADDR_IN_USE; break;
    default: {
        char m[256];
        os_text(e, m, sizeof m);
        return mk_ctor1(fid, P_NET_OTHER, mk_str(fid, m, (int64_t)strlen(m)));
    }
    }
    return mk_ctor0(p);
}
/* (Err e) for an errno, as net_error. */
static W net_err(int32_t fid, int e) { return mk_ctor1(fid, P_ERR, net_error(fid, e)); }
/* A port argument: net.bad_port outside 0..=65535 (plan A11). */
static int want_port(int32_t fid, W w) {
    int64_t p = want_int(fid, w);
    if (p < 0 || p > 65535) rt_fault(fid, "net.bad_port", "port %lld is outside 0..=65535", (long long)p);
    return (int)p;
}
/* A tcp-read size: net.bad_size outside 1..=1048576 (plan A11). */
static int64_t want_size(int32_t fid, W w) {
    int64_t n = want_int(fid, w);
    if (n < 1 || n > 1048576) rt_fault(fid, "net.bad_size", "read size %lld is outside 1..=1048576", (long long)n);
    return n;
}
static SockO *want_sock(int32_t fid, W w, int tag) {
    if (!IS_PTR(w) || HDR(w)->tag != tag)
        INTERNAL(fid, tag == T_CONN ? "expected a Conn" : tag == T_TLS ? "expected a TlsConn" : "expected a Listener");
    return AS(SockO, w);
}
/* Plan A7: a host the resolver is never asked about. */
static int malformed_host(Str *h) {
    if (h->len == 0 || h->len > 253) return 1;
    for (int64_t i = 0; i < h->len; i++) {
        unsigned char c = (unsigned char)h->b[i];
        if (c <= 0x20 || c == 0x7f) return 1;
    }
    return 0;
}
/* Resolves `h` (plan A9) into a malloc'd array (`*out`, which the caller frees): an IP literal to
 * itself, any other host on the IO pool (cancellably: pool_resolve). 0, or -2 for HostNotFound.
 * Ports are 0. `what` is the builtin, for deadlock reports. */
static int resolve_host(int32_t fid, Str *h, const char *what, struct sockaddr_storage **out, size_t *n) {
    if (malformed_host(h)) return -2;
    struct sockaddr_storage a;
    memset(&a, 0, sizeof a);
    if (inet_pton(AF_INET, h->b, &((struct sockaddr_in *)&a)->sin_addr) == 1) {
        a.ss_family = AF_INET;
    } else if (inet_pton(AF_INET6, h->b, &((struct sockaddr_in6 *)&a)->sin6_addr) == 1) {
        a.ss_family = AF_INET6;
    } else {
        return pool_resolve(h->b, what, fid, out, n);
    }
    *out = malloc(sizeof a);
    if (!*out) OOM(fid);
    **out = a;
    *n = 1;
    return 0;
}
/* Makes a new socket or accepted descriptor close-on-exec and non-blocking, with SO_NOSIGPIPE on
 * macOS (plan A12, A13). Linux sets the first two at birth (SOCK_CLOEXEC, SOCK_NONBLOCK) and sends
 * with MSG_NOSIGNAL, so there it does nothing. 0 or an errno. */
static int fd_prepare(int fd) {
#ifdef __linux__
    (void)fd;
    return 0;
#else
    int fl = fcntl(fd, F_GETFL);
    if (fl < 0 || fcntl(fd, F_SETFL, fl | O_NONBLOCK) < 0 || fcntl(fd, F_SETFD, FD_CLOEXEC) < 0) return errno;
#ifdef SO_NOSIGPIPE
    int one = 1;
    if (setsockopt(fd, SOL_SOCKET, SO_NOSIGPIPE, &one, sizeof one) < 0) return errno;
#endif
    return 0;
#endif
}
/* A new, prepared TCP socket in `*fd`, counted in socks_open. 0 or an errno (then nothing is
 * open). */
static int sock_open(int family, int *fd) {
#ifdef __linux__
    *fd = socket(family, SOCK_STREAM | SOCK_NONBLOCK | SOCK_CLOEXEC, 0);
#else
    *fd = socket(family, SOCK_STREAM, 0);
#endif
    if (*fd < 0) return errno;
    atomic_fetch_add(&socks_open, 1);
    int e = fd_prepare(*fd);
    if (e) fd_close(*fd);
    return e;
}
#ifdef __linux__
#define SEND_FLAGS MSG_NOSIGNAL /* a write to a reset conn is EPIPE, not a signal (plan A13) */
#else
#define SEND_FLAGS 0 /* SO_NOSIGPIPE */
#endif

/* ---- the builtins ------------------------------------------------------------------------ */
/* Each yielding one starts with yield_point, then checks its arguments in plan A11's order. */
W rt_p_net_resolve(int32_t fid, W h) {
    yield_point(fid);
    Str *host = want_str(fid, h);
    struct sockaddr_storage *v __attribute__((cleanup(free_addrs))) = NULL;
    size_t n = 0;
    int e = resolve_host(fid, host, "net-resolve", &v, &n);
    if (e) return net_err(fid, e);
    W a = mk_array(fid, (int64_t)n);
    char ip[48];
    for (size_t i = 0; i < n; i++) arr_words(a)[i] = mk_str(fid, ip_text(&v[i], ip), (int64_t)strlen(ip));
    return net_ok(fid, a);
}
/* Plan A12: binds the first resolved address. */
W rt_p_tcp_listen(int32_t fid, W h, W p) {
    yield_point(fid);
    Str *host = want_str(fid, h);
    int port = want_port(fid, p);
    struct sockaddr_storage *v __attribute__((cleanup(free_addrs))) = NULL;
    size_t n = 0;
    int e = resolve_host(fid, host, "tcp-listen", &v, &n);
    if (e) return net_err(fid, e);
    struct sockaddr_storage a = v[0], local;
    sa_set_port(&a, port);
    int fd, one = 1;
    if ((e = sock_open(a.ss_family, &fd))) return net_err(fid, e);
    socklen_t ll = sizeof local;
    if (setsockopt(fd, SOL_SOCKET, SO_REUSEADDR, &one, sizeof one) < 0
        || (a.ss_family == AF_INET6 && setsockopt(fd, IPPROTO_IPV6, IPV6_V6ONLY, &one, sizeof one) < 0)
        || bind(fd, (struct sockaddr *)&a, sa_len(&a)) < 0 || listen(fd, SOMAXCONN) < 0
        || getsockname(fd, (struct sockaddr *)&local, &ll) < 0) {
        e = errno;
        fd_close(fd);
        return net_err(fid, e);
    }
    return net_ok(fid, sock_obj(fid, T_LISTENER, fd, &local, NULL));
}
/* Accepts a connection: the peer address is accept()'s own. A connection aborted before it was
 * accepted (ECONNABORTED; EPROTO on Linux) is skipped, as the interpreter's `accept` does. */
W rt_p_tcp_accept(int32_t fid, W l) {
    yield_point(fid);
    SockO *s = want_sock(fid, l, T_LISTENER);
    pthread_once(&ponce, poller_start);
    struct sockaddr_storage peer, local;
    int fd;
    lock(&s->lock);
    for (;;) {
        if (s->closed) { unlock(&s->lock); return net_errc(fid, P_CLOSED); }
        if (s->rwait) { unlock(&s->lock); return net_errc(fid, P_BUSY); }
        socklen_t pl = sizeof peer;
#ifdef __linux__
        fd = accept4(s->fd, (struct sockaddr *)&peer, &pl, SOCK_NONBLOCK | SOCK_CLOEXEC);
#else
        fd = accept(s->fd, (struct sockaddr *)&peer, &pl);
#endif
        if (fd >= 0) {
            atomic_fetch_add(&socks_open, 1);
            break;
        }
        int e = errno;
        if (e == EINTR || e == ECONNABORTED) continue;
#ifdef __linux__
        if (e == EPROTO) continue;
#endif
        if (e == EAGAIN || e == EWOULDBLOCK) {
            sock_wait(s, 0, "tcp-accept", fid);
            continue;
        }
        unlock(&s->lock);
        return net_err(fid, e);
    }
    unlock(&s->lock);
    socklen_t ll = sizeof local;
    int e = fd_prepare(fd);
    if (!e && getsockname(fd, (struct sockaddr *)&local, &ll) < 0) e = errno;
    if (e) {
        fd_close(fd);
        return net_err(fid, e);
    }
    return net_ok(fid, sock_obj(fid, T_CONN, fd, &local, &peer));
}
/* At most n bytes; #x"" at EOF. The buffer (up to 1 MiB) is allocated outside the lock and freed
 * before a park, so a parked read holds none; its cleanup frees it on every exit, a cancellation's
 * unwind included. */
W rt_p_tcp_read(int32_t fid, W n, W c) {
    yield_point(fid);
    SockO *s = want_sock(fid, c, T_CONN);
    int64_t k = want_size(fid, n);
    pthread_once(&ponce, poller_start);
    unsigned char *buf __attribute__((cleanup(free_buf))) = NULL;
    for (;;) {
        if (!buf && !(buf = malloc((size_t)k))) OOM(fid);
        lock(&s->lock);
        if (s->closed) { unlock(&s->lock); return net_errc(fid, P_CLOSED); }
        if (s->rwait) { unlock(&s->lock); return net_errc(fid, P_BUSY); }
        ssize_t r = recv(s->fd, buf, (size_t)k, 0);
        if (r >= 0) {
            unlock(&s->lock);
            return net_ok(fid, mk_bytes(fid, buf, (int64_t)r));
        }
        int e = errno;
        if (e == EINTR) {
            unlock(&s->lock);
            continue;
        }
        if (e == EAGAIN || e == EWOULDBLOCK) {
            free(buf);
            buf = NULL;
            sock_wait(s, 0, "tcp-read", fid);
            unlock(&s->lock);
            continue;
        }
        unlock(&s->lock);
        return net_err(fid, e);
    }
}
/* The write slot a tcp-write holds: its cleanup frees it on every exit, a cancellation's unwind
 * included. It runs with the socket's lock released (every exit unlocks first, and sock_wait
 * unlocks before raise_interrupt) and only takes that lock: no rt_dec. The frame owns `c`, so the
 * socket outlives it. */
typedef struct { SockO *s; Task *me; } WriterGuard;
static void writer_release(WriterGuard *g) {
    if (!g->me) return;
    lock(&g->s->lock);
    if (g->s->writer == g->me) g->s->writer = NULL;
    unlock(&g->s->lock);
}
/* Sends all of `b`, parking while the buffer is full. The progress is this frame's `off` (plan
 * A15): a write that ends in Busy or Closed reports only the error. It holds the write slot
 * (`writer`) from here until it returns (A14, refined at Task 13). The frame owns `b`. */
W rt_p_tcp_write(int32_t fid, W b, W c) {
    yield_point(fid);
    SockO *s = want_sock(fid, c, T_CONN);
    Byt *x = want_bytes(fid, b);
    pthread_once(&ponce, poller_start);
    int64_t off = 0;
    WriterGuard wg __attribute__((cleanup(writer_release))) = { s, NULL };
    lock(&s->lock);
    if (s->closed) { unlock(&s->lock); return net_errc(fid, P_CLOSED); }
    if (s->writer) { unlock(&s->lock); return net_errc(fid, P_BUSY); }
    s->writer = wg.me = cur_task();
    for (;;) {
        if (s->closed) { unlock(&s->lock); return net_errc(fid, P_CLOSED); }
        if (off >= x->len) { unlock(&s->lock); return net_ok(fid, UNIT); }
        ssize_t r = send(s->fd, x->b + off, (size_t)(x->len - off), SEND_FLAGS);
        if (r > 0) { off += r; continue; }
        int e = r == 0 ? EAGAIN : errno;
        if (e == EINTR) continue;
        if (e == EAGAIN || e == EWOULDBLOCK) {
            sock_wait(s, 1, "tcp-write", fid);
            continue;
        }
        unlock(&s->lock);
        return net_err(fid, e);
    }
}
W rt_p_tcp_shutdown(int32_t fid, W c) {
    yield_point(fid);
    SockO *s = want_sock(fid, c, T_CONN);
    lock(&s->lock);
    if (s->closed) { unlock(&s->lock); return net_errc(fid, P_CLOSED); }
    int e = shutdown(s->fd, SHUT_WR) < 0 ? errno : 0;
    unlock(&s->lock);
    return e ? net_err(fid, e) : net_ok(fid, UNIT);
}
/* After a wake for writability, under s->lock: 0 connected, -1 still in progress (a spurious
 * wake: park again), or the connect's errno. SO_ERROR first; then getpeername, whose ENOTCONN
 * means in progress. The connect can fail between the two calls: macOS then says EINVAL, and the
 * real error is in SO_ERROR (the interpreter's finish_connect). */
static int finish_connect(SockO *s) {
    int err = 0;
    socklen_t l = sizeof err;
    if (getsockopt(s->fd, SOL_SOCKET, SO_ERROR, &err, &l) < 0) return errno;
    if (err) return err;
    struct sockaddr_storage pa;
    socklen_t pl = sizeof pa;
    if (getpeername(s->fd, (struct sockaddr *)&pa, &pl) == 0) return 0;
    int e = errno;
    if (e == ENOTCONN) return -1;
    err = 0;
    l = sizeof err;
    if (getsockopt(s->fd, SOL_SOCKET, SO_ERROR, &err, &l) < 0) return errno;
    return err ? err : e;
}
/* Plan A13: each resolved address in order; the first success wins, else the last error. A
 * connect in progress owns its half-made conn (`o`, a cleanup), so a cancellation's unwind closes
 * it (plan A15); the address array is a cleanup too. */
W rt_p_tcp_connect(int32_t fid, W h, W p) {
    yield_point(fid);
    Str *host = want_str(fid, h);
    int port = want_port(fid, p);
    pthread_once(&ponce, poller_start);
    struct sockaddr_storage *v __attribute__((cleanup(free_addrs))) = NULL;
    size_t n = 0;
    int last = resolve_host(fid, host, "tcp-connect", &v, &n);
    if (last) return net_err(fid, last);
    last = -2;
    for (size_t i = 0; i < n; i++) {
        struct sockaddr_storage a = v[i];
        sa_set_port(&a, port);
        int fd, e = sock_open(a.ss_family, &fd);
        if (e) { last = e; continue; }
        W o __attribute__((cleanup(drop_word))) = sock_obj(fid, T_CONN, fd, NULL, NULL);
        SockO *s = AS(SockO, o);
        lock(&s->lock);
        e = connect(s->fd, (struct sockaddr *)&a, sa_len(&a)) < 0 ? errno : 0;
        if (e == EINPROGRESS || e == EINTR || e == EAGAIN) { /* EINTR: it goes on asynchronously */
            do sock_wait(s, 1, "tcp-connect", fid);
            while ((e = finish_connect(s)) == -1);
        }
        socklen_t ll = sizeof s->local, pl = sizeof s->peer;
        if (!e && (getsockname(s->fd, (struct sockaddr *)&s->local, &ll) < 0
                   || getpeername(s->fd, (struct sockaddr *)&s->peer, &pl) < 0))
            e = errno;
        unlock(&s->lock);
        if (!e) {
            W r = o;
            o = 0;
            return net_ok(fid, r);
        }
        last = e; /* `o` is dropped, closing it */
    }
    return net_err(fid, last);
}
W rt_p_tcp_close(int32_t fid, W c) {
    sock_close(want_sock(fid, c, T_CONN));
    return UNIT;
}
W rt_p_listener_close(int32_t fid, W l) {
    sock_close(want_sock(fid, l, T_LISTENER));
    return UNIT;
}
/* The cached addresses (plan A2), also after a close. */
W rt_p_conn_addrs(int32_t fid, W c) {
    SockO *s = want_sock(fid, c, T_CONN);
    W p = rt_alloc_ctor(fid, alang_prelude_ctors[P_PAIR], 2);
    rt_init_field(p, 0, addr_pair(fid, &s->local));
    rt_init_field(p, 1, addr_pair(fid, &s->peer));
    return p;
}
W rt_p_listener_addr(int32_t fid, W l) { return addr_pair(fid, &want_sock(fid, l, T_LISTENER)->local); }
/* ---- TLS (N6) ------------------------------------------------------------------------------ */
/* Five builtins over alang-tls's C ABI (libalang_tls.a, N6 plan A2), mirroring
 * alang-interp/src/tls.rs. The AlangTls never does IO: these move ciphertext between it and the
 * socket, parking on the poller as the N4 builtins do, so cancellation, the one-reader-one-writer
 * rule (plan A21) and socks_open stay N4's. Every call on an AlangTls is made under its socket's
 * lock. Compiled only with -DALANG_TLS, which driver.rs passes when the program calls one of them
 * (plan A10); otherwise the .ll only declares them. */
#ifdef ALANG_TLS
typedef struct AlangTls AlangTls;
AlangTls *alang_tls_new(const uint8_t *name, size_t name_len, const uint8_t *pem, size_t pem_len,
                        int has_pem, const uint8_t *alpn, size_t alpn_len);
int alang_tls_feed(AlangTls *, const uint8_t *p, size_t n);
size_t alang_tls_take(AlangTls *, const uint8_t **p);
void alang_tls_sent(AlangTls *, size_t n);
int64_t alang_tls_read(AlangTls *, uint8_t *p, size_t cap);
size_t alang_tls_write(AlangTls *, const uint8_t *p, size_t n);
void alang_tls_close(AlangTls *);
int alang_tls_wants(const AlangTls *);
int alang_tls_error(const AlangTls *, const uint8_t **msg, size_t *len);
void alang_tls_info(const AlangTls *, const uint8_t **ver, size_t *vl, const uint8_t **alpn, size_t *al);
void alang_tls_free(AlangTls *);
/* alang_tls_read's results. */
enum { TLS_AGAIN = 0, TLS_CLOSE_NOTIFY = -1, TLS_TRUNCATED = -2, TLS_FAILED = -3 };
/* alang_tls_error's kinds. */
enum { TLS_BAD_CERT = 1, TLS_NAME_MISMATCH, TLS_EXPIRED, TLS_UNTRUSTED_ROOT, TLS_HANDSHAKE, TLS_AFTER_HANDSHAKE };
/* alang_tls_wants's bits (only this one is read here). */
enum { TLS_WANTS_HANDSHAKE = 4 };
/* The most ciphertext one recv takes (the largest TLS record body, 16384 + 2048), and the most
 * plaintext one tls-read returns, whatever its n (the interpreter's SCRATCH: they must agree). */
#define TLS_RECORD 18432
#define TLS_SCRATCH 16384

#if defined(ALANG_TSAN) || defined(ALANG_ASAN)
/* Sanitized builds check that a connection's handle is reached only under its socket's lock
 * (held, at least: the spinlock records no owner), which is what lets TSan see every hand-off
 * (plan A10; scripts/tsan.supp). tls_pump's unlocked feed takes the handle before unlocking. */
static AlangTls *tls_locked(SockO *s) {
    if (!atomic_load_explicit(&s->lock.v, memory_order_relaxed))
        INTERNAL(-1, "a TLS handle was used without its socket's lock");
    return (AlangTls *)s->tls;
}
#define TLS(s) tls_locked(s)
#else
#define TLS(s) ((AlangTls *)(s)->tls)
#endif

/* Sends what alang-tls has for the wire. 0: all sent; EAGAIN: the socket is full; or an errno. */
static int tls_flush(SockO *s) {
    for (;;) {
        const uint8_t *p;
        size_t n = alang_tls_take(TLS(s), &p);
        if (!n) return 0;
        ssize_t r = send(s->fd, p, n, SEND_FLAGS);
        if (r > 0) {
            alang_tls_sent(TLS(s), (size_t)r);
            continue;
        }
        int e = r == 0 ? EAGAIN : errno;
        if (e == EINTR) continue;
        return e == EWOULDBLOCK ? EAGAIN : e;
    }
}
/* One recv into alang-tls (`*eof` says it was the transport's EOF). 0: fed; EAGAIN or another
 * errno; or -k when the feed reports alang-tls's error kind k. Under s->lock; with `unlocked`,
 * the feed runs with the lock released (tls-connect's: the feed may run the certificate
 * verifier, plan A18), and the lock is held again on return. */
static int tls_pump(SockO *s, unsigned char *buf, size_t cap, int *eof, int unlocked) {
    for (;;) {
        ssize_t r = recv(s->fd, buf, cap, 0);
        if (r >= 0) {
            *eof = r == 0;
            AlangTls *h = TLS(s);
            if (unlocked) unlock(&s->lock);
            int k = alang_tls_feed(h, buf, (size_t)r);
            if (unlocked) lock(&s->lock);
            return k ? -k : 0;
        }
        int e = errno;
        if (e == EINTR) continue;
        return e == EWOULDBLOCK ? EAGAIN : e;
    }
}
/* The handshake completed at some point, even if the connection failed afterwards (the
 * interpreter's Client::handshook): error kind 6, or no error and no handshake in progress. */
static int tls_handshook(SockO *s) {
    int k = alang_tls_error(TLS(s), NULL, NULL);
    return k ? k == TLS_AFTER_HANDSHAKE : !(alang_tls_wants(TLS(s)) & TLS_WANTS_HANDSHAKE);
}
/* Plan A7, for sock_close_locked: queue close_notify and make one non-blocking attempt to send
 * it, only once the handshake has finished on a connection that hasn't failed. */
static void tls_shut(SockO *s) {
    if (alang_tls_error(TLS(s), NULL, NULL) || (alang_tls_wants(TLS(s)) & TLS_WANTS_HANDSHAKE)) return;
    alang_tls_close(TLS(s));
    (void)tls_flush(s);
}
/* sock_destroy's: frees the AlangTls, after sock_close_locked's close_notify attempt. */
static void tls_release(SockO *s) {
    if (s->tls) alang_tls_free(TLS(s));
    s->tls = NULL;
}
/* A failure's kind and text, copied out of the handle under the lock (the handle lends the text
 * only until its next call), so that the value is built after unlocking: building a value can
 * fault (eval.out_of_memory unwinds), and nothing that faults runs under a socket's lock. The
 * copy is malloc'd (a failed malloc ends the run with die, which is safe under the lock); free it
 * with free_tls_err, a cleanup. */
typedef struct { int kind; char *msg; size_t len; } TlsErr;
static void free_tls_err(TlsErr *e) { free(e->msg); }
static TlsErr tls_err_of(int32_t fid, AlangTls *h) {
    const uint8_t *m = NULL;
    size_t ml = 0;
    TlsErr e = { alang_tls_error(h, &m, &ml), NULL, 0 };
    e.msg = malloc(ml + 1);
    if (!e.msg) OOM(fid);
    if (ml) memcpy(e.msg, m, ml);
    e.len = ml;
    return e;
}
/* (Err tls-error) for a failure during the handshake (plan A3, A5). */
static W tls_fail(int32_t fid, const TlsErr *e) {
    W v;
    switch (e->kind) {
    case TLS_BAD_CERT: v = mk_ctor1(fid, P_BAD_CERT, mk_str(fid, e->msg, (int64_t)e->len)); break;
    case TLS_NAME_MISMATCH: v = mk_ctor1(fid, P_NAME_MISMATCH, mk_str(fid, e->msg, (int64_t)e->len)); break;
    case TLS_EXPIRED: v = mk_ctor0(P_EXPIRED); break;
    case TLS_UNTRUSTED_ROOT: v = mk_ctor0(P_UNTRUSTED_ROOT); break;
    default: v = mk_ctor1(fid, P_HANDSHAKE, mk_str(fid, e->msg, (int64_t)e->len));
    }
    return mk_ctor1(fid, P_ERR, v);
}
/* (Err (TlsNet e)) for an errno. */
static W tls_net(int32_t fid, int e) { return mk_ctor1(fid, P_ERR, mk_ctor1(fid, P_TLS_NET, net_error(fid, e))); }
static W tls_errc(int32_t fid, int p) { return mk_ctor1(fid, P_ERR, mk_ctor1(fid, P_TLS_NET, mk_ctor0(p))); }
/* A failure after the handshake (plan A6): (Err (NetOther "tls: TEXT")), every time. */
static W tls_late(int32_t fid, const TlsErr *e) {
    static const char fallback[] = "the connection failed";
    const char *m = e->len ? e->msg : fallback;
    size_t ml = e->len ? e->len : sizeof fallback - 1;
    char *t = malloc(ml + 5);
    if (!t) OOM(fid);
    memcpy(t, "tls: ", 5);
    memcpy(t + 5, m, ml);
    W str = mk_str(fid, t, (int64_t)ml + 5);
    free(t);
    return mk_ctor1(fid, P_ERR, mk_ctor1(fid, P_NET_OTHER, str));
}
static void free_tls(AlangTls **h) { if (*h) alang_tls_free(*h); } /* a cleanup */

/* Plan A4: takes the Conn's descriptor into a new TlsConn, unless the Conn is closed or busy
 * (then it is left as it was). From the move on, every failure closes the socket: the half-made
 * TlsConn `o` is a cleanup, so a failure, or a cancellation's unwind in sock_wait, drops it,
 * and sock_destroy closes the descriptor and frees the AlangTls. A failure in the same read that
 * completes the handshake gives (Ok t); its first use reports it (A6), as in the interpreter. */
W rt_p_tls_connect(int32_t fid, W n, W ca, W c) {
    yield_point(fid);
    Str *name = want_str(fid, n);
    Byt *pem = NULL;
    if (IS_PTR(ca)) {
        if (HDR(ca)->tag >= T_STR || HDR(ca)->arity != 1) INTERNAL(fid, "expected an Option");
        pem = want_bytes(fid, AS(Ctor, ca)->f[0]);
    }
    SockO *old = want_sock(fid, c, T_CONN);
    pthread_once(&ponce, poller_start);
    lock(&old->lock);
    int busy = old->rwait || old->wwait || old->writer, closed = old->closed;
    unlock(&old->lock);
    if (closed) return tls_errc(fid, P_CLOSED);
    if (busy) return tls_errc(fid, P_BUSY);
    /* Outside every lock: it may read the system trust store. */
    AlangTls *h __attribute__((cleanup(free_tls))) =
        alang_tls_new((const uint8_t *)name->b, (size_t)name->len, pem ? pem->b : NULL,
                      pem ? (size_t)pem->len : 0, pem != NULL, NULL, 0);
    if (alang_tls_error(h, NULL, NULL)) {
        TlsErr e __attribute__((cleanup(free_tls_err))) = tls_err_of(fid, h);
        sock_close(old); /* plan A5: a setup failure closes the Conn too */
        return tls_fail(fid, &e);
    }
    /* Its slot first, as sock_obj: sock_destroy releases `slot`, and new_shared zeroed it. */
    W o __attribute__((cleanup(drop_word))) = new_shared(fid, T_TLS, sizeof(SockO));
    SockO *s = AS(SockO, o);
    lock(&plock);
    pslot_take(s);
    unlock(&plock);
    s->fd = -1;
    s->closed = 1; /* until the descriptor moves in */
    s->tls = h;
    h = NULL;
    s->sni = malloc((size_t)name->len + 1);
    if (!s->sni) OOM(fid);
    memcpy(s->sni, name->b, (size_t)name->len + 1); /* with the NUL every Str ends in */
    /* The move (plan A11), checking the Conn again: it may have changed since. The descriptor
     * keeps its registration, so epoll re-arms it with MOD (kqueue's EV_ADD replaces the udata);
     * the old slot's stale events find a closed Conn with no waiter. socks_open is unchanged. */
    lock(&old->lock);
    if (old->closed || old->rwait || old->wwait || old->writer) {
        int p = old->closed ? P_CLOSED : P_BUSY;
        unlock(&old->lock);
        return tls_errc(fid, p);
    }
    s->fd = old->fd;
    s->registered = old->registered;
    s->local = old->local;
    s->peer = old->peer;
    s->closed = 0;
    old->fd = -1;
    old->closed = 1;
    unlock(&old->lock);
    /* The ciphertext buffer is freed before a park, as tls-read's, so a parked handshake holds
     * none. Only this frame holds `o` until it returns, so the lock is uncontended but for the
     * poller, which never touches `tls`: the feed, which may run the certificate verifier for a
     * while (plan A18), runs with the lock released (tls_pump's `unlocked`). */
    unsigned char *buf __attribute__((cleanup(free_buf))) = NULL;
    lock(&s->lock);
    for (;;) {
        if (!buf && !(buf = malloc(TLS_RECORD))) OOM(fid);
        int e = tls_flush(s);
        if (e == EAGAIN) {
            free(buf);
            buf = NULL;
            sock_wait(s, 1, "tls-connect", fid);
            continue;
        }
        if (e) {
            unlock(&s->lock);
            return tls_net(fid, e);
        }
        if (tls_handshook(s)) break;
        int eof = 0;
        e = tls_pump(s, buf, TLS_RECORD, &eof, 1);
        if (e == EAGAIN) {
            free(buf);
            buf = NULL;
            sock_wait(s, 0, "tls-connect", fid);
            continue;
        }
        if (e > 0) {
            unlock(&s->lock);
            return tls_net(fid, e);
        }
        if (e < 0) {
            (void)tls_flush(s); /* the alert, if the socket takes it now */
            if (tls_handshook(s)) break;
            TlsErr f __attribute__((cleanup(free_tls_err))) = tls_err_of(fid, TLS(s));
            unlock(&s->lock);
            return tls_fail(fid, &f);
        }
        /* A guard against spinning on EOF: should a feed ever accept one mid-handshake, every
         * later recv would be empty too. */
        if (eof && !tls_handshook(s)) {
            unlock(&s->lock);
            static const char m[] = "connection closed during the handshake";
            return mk_ctor1(fid, P_ERR, mk_ctor1(fid, P_HANDSHAKE, mk_str(fid, m, sizeof m - 1)));
        }
    }
    unlock(&s->lock);
    W r = o;
    o = 0;
    return net_ok(fid, r);
}
/* At most n bytes, and at most TLS_SCRATCH (as the interpreter); #x"" at close_notify, (Reset)
 * at an EOF without it (plan A6). Ciphertext alang-tls wants to send goes out as far as the
 * socket takes it, never parking (A21). The buffers are freed before a park, as tcp-read's. */
W rt_p_tls_read(int32_t fid, W n, W t) {
    yield_point(fid);
    int64_t k = want_size(fid, n);
    SockO *s = want_sock(fid, t, T_TLS);
    pthread_once(&ponce, poller_start);
    size_t cap = k < TLS_SCRATCH ? (size_t)k : TLS_SCRATCH;
    unsigned char *buf __attribute__((cleanup(free_buf))) = NULL;
    for (;;) {
        if (!buf && !(buf = malloc(cap + TLS_RECORD))) OOM(fid);
        lock(&s->lock);
        if (s->closed) { unlock(&s->lock); return net_errc(fid, P_CLOSED); }
        if (s->rwait) { unlock(&s->lock); return net_errc(fid, P_BUSY); }
        int eof = 0; /* the transport's EOF was fed in this attempt */
        for (;;) {
            int64_t r = alang_tls_read(TLS(s), buf, cap);
            if (r > 0) {
                (void)tls_flush(s);
                unlock(&s->lock);
                return net_ok(fid, mk_bytes(fid, buf, r));
            }
            if (r == TLS_CLOSE_NOTIFY) { unlock(&s->lock); return net_ok(fid, mk_bytes(fid, buf, 0)); }
            if (r == TLS_TRUNCATED) { unlock(&s->lock); return net_errc(fid, P_RESET); }
            if (r != TLS_AGAIN) {
                (void)tls_flush(s); /* the alert, if the socket takes it now */
                TlsErr f __attribute__((cleanup(free_tls_err))) = tls_err_of(fid, TLS(s));
                unlock(&s->lock);
                return tls_late(fid, &f);
            }
            /* A guard against spinning: after the EOF alang-tls must have an answer. */
            if (eof) { unlock(&s->lock); return net_errc(fid, P_RESET); }
            (void)tls_flush(s);
            int e = tls_pump(s, buf + cap, TLS_RECORD, &eof, 0);
            if (e == EAGAIN) break;
            if (e > 0) {
                unlock(&s->lock);
                return net_err(fid, e);
            }
            /* Fed: a failure shows on the next read. */
        }
        free(buf);
        buf = NULL;
        sock_wait(s, 0, "tls-read", fid);
        unlock(&s->lock);
    }
}
/* Hands all of `b` to alang-tls and sends its ciphertext, parking while the socket is full. The
 * progress is this frame's `off`: plaintext a cancelled write already handed over is still sent
 * (plan A22). It holds the write slot from here until it returns, as tcp-write. */
W rt_p_tls_write(int32_t fid, W b, W t) {
    yield_point(fid);
    SockO *s = want_sock(fid, t, T_TLS);
    Byt *x = want_bytes(fid, b);
    pthread_once(&ponce, poller_start);
    int64_t off = 0;
    WriterGuard wg __attribute__((cleanup(writer_release))) = { s, NULL };
    lock(&s->lock);
    if (s->closed) { unlock(&s->lock); return net_errc(fid, P_CLOSED); }
    if (s->writer) { unlock(&s->lock); return net_errc(fid, P_BUSY); }
    s->writer = wg.me = cur_task();
    for (;;) {
        if (s->closed) { unlock(&s->lock); return net_errc(fid, P_CLOSED); }
        if (off < x->len) {
            size_t w = alang_tls_write(TLS(s), x->b + off, (size_t)(x->len - off));
            if (!w) {
                const uint8_t *p;
                if (alang_tls_error(TLS(s), NULL, NULL)) {
                    TlsErr f __attribute__((cleanup(free_tls_err))) = tls_err_of(fid, TLS(s));
                    unlock(&s->lock);
                    return tls_late(fid, &f);
                }
                /* Defensive: nothing pending and nothing taken is a write after close, which
                 * tls-close's `closed` already reports. */
                if (!alang_tls_take(TLS(s), &p)) { unlock(&s->lock); return net_errc(fid, P_CLOSED); }
            }
            off += (int64_t)w;
        }
        int e = tls_flush(s);
        if (e == EAGAIN) {
            sock_wait(s, 1, "tls-write", fid);
            continue;
        }
        if (e) {
            unlock(&s->lock);
            return net_err(fid, e);
        }
        if (off >= x->len) { unlock(&s->lock); return net_ok(fid, UNIT); }
    }
}
/* Plan A21: takes no slot; a parked read or write wakes and finds it closed. */
W rt_p_tls_close(int32_t fid, W t) {
    sock_close(want_sock(fid, t, T_TLS));
    return UNIT;
}
/* (Pair VERSION ALPN), cached at the handshake's end, so also after a close (plan A20). */
W rt_p_tls_info(int32_t fid, W t) {
    SockO *s = want_sock(fid, t, T_TLS);
    const uint8_t *v = NULL, *a = NULL;
    size_t vl = 0, al = 0;
    /* Copied under the lock (the handle lends them), built after it: a version is a few bytes
     * and an ALPN protocol name at most 255, so the clamps below are defensive. */
    char vb[32], ab[256];
    lock(&s->lock);
    alang_tls_info(TLS(s), &v, &vl, &a, &al);
    if (vl > sizeof vb) vl = sizeof vb;
    if (al > sizeof ab) al = sizeof ab;
    if (vl) memcpy(vb, v, vl);
    if (al) memcpy(ab, a, al);
    unlock(&s->lock);
    W vs = mk_str(fid, vb, (int64_t)vl), as = mk_str(fid, ab, (int64_t)al);
    W p = rt_alloc_ctor(fid, alang_prelude_ctors[P_PAIR], 2);
    rt_init_field(p, 0, vs);
    rt_init_field(p, 1, as);
    return p;
}
#undef TLS
#endif /* ALANG_TLS */
W rt_p_args(int32_t fid, W u) {
    yield_point(fid);
    (void)u;
    int64_t n = g_argc > 1 ? g_argc - 1 : 0;
    W a = mk_array(fid, n);
    for (int64_t i = 0; i < n; i++) arr_words(a)[i] = mk_str(fid, g_argv[i + 1], (int64_t)strlen(g_argv[i + 1]));
    return a;
}
/* The message is written by length: an embedded NUL must not cut it short. */
W rt_p_panic(int32_t fid, W s) {
    Str *m = want_str(fid, s);
    raise_owned(fault_new("eval.panic", fid, task_site(), m->b, (size_t)m->len));
}

/* ---- timeout and race (C4 plan, B8, B9) ------------------------------------------------- */
/* Runs a timeout or race group of `n` tasks, one per thunk, and waits for it (interpreter:
 * start_group, group_wait, close_group). Every thunk is checked sendable before any task starts.
 * The wait is cancellable, and ready once a fault fails the group, or (timeout) its task has
 * ended or the deadline has passed, or (race) a first task has ended. The remaining tasks are then
 * cancelled and waited for. Then a fault (the first, counting the others) is raised, or a
 * cancelled owner unwinds; otherwise a timeout gives `(Some v)` if its task completed, even after
 * the deadline (R16), and `None` if not, and a race gives the first finisher's value as `Left` or
 * `Right`. The deadline is a timer on the owner, disarmed before it leaves the wait (plan B6). */
static W group_run(int32_t fid, int kind, int64_t deadline, const W *thunks, int n, const char *what) {
    for (int i = 0; i < n; i++) not_sendable(fid, thunks[i], what); /* before anything starts */
    W gw = group_new(fid, kind);
    ScopeO *g = AS(ScopeO, gw);
    for (int i = 0; i < n; i++) {
        lock(&g->lock);
        g->handles[i] = spawn_into(fid, gw, thunks[i], i); /* the group owns the handle */
    }
    Task *me = cur_task();
    if (kind == G_TIMEOUT) {
        pthread_once(&tonce, timer_start);
        lock(&tlock);
        arm_locked(me, deadline);
        unlock(&tlock);
    }
    lock(&g->lock);
    while (!g->fault && !interrupt_pending(me)
           && (kind == G_TIMEOUT ? g->pending > 0 && mono_ms() < deadline : g->first < 0)) {
        scope_park(g, "the tasks it started", fid);
        me = cur_task();
    }
    if (kind == G_TIMEOUT) {
        /* g->lock is dropped so as not to add a g->lock -> tlock order; a completion in this gap
         * wins (plan B9). */
        unlock(&g->lock);
        lock(&tlock);
        disarm_locked(me); /* a no-op if it fired; the timer thread is done with `me` either way */
        unlock(&tlock);
        lock(&g->lock);
    }
    group_drain_locked(g, "the tasks it started", fid);
    Fault *f = group_fault_locked(g); /* every task has ended: this is final */
    int first = g->first;
    unlock(&g->lock);
    me = cur_task(); /* the drain may have parked */
    if (f || interrupt_pending(me)) {
        rt_dec(gw); /* and the handles */
        if (f) raise_fault(me, f);
        raise_interrupt(me);
    }
    int i = kind == G_TIMEOUT ? 0 : first;
    if (i < 0) die(fid, "internal", "a race ended with no winner");
    /* The task has ended and published its outcome before leaving the group (task_finish). */
    TaskO *o = AS(TaskO, g->handles[i]);
    W r;
    if (o->state == TS_VALUE) {
        W v = o->result;
        rt_inc(v);
        r = mk_ctor1(fid, kind == G_TIMEOUT ? P_SOME : i == 0 ? P_LEFT : P_RIGHT, v);
    } else if (kind == G_TIMEOUT) {
        r = mk_ctor0(P_NONE);
    } else {
        die(fid, "internal", "a race's winner has no value");
    }
    rt_dec(gw);
    return r;
}
/* ---- catch points (N7a; interpreter: unwind.rs) ------------------------------------------- */
/* `(catch-fault f)` and `(within ms f)` run their thunk on the current task, on the body fiber of a
 * record attached like a handler's (EFF_CATCH, EFF_WITHIN), so a captured continuation carries it
 * and user effects pass through it. An unwind of the thunk stops at the fiber's catch point
 * (body_unwound) and comes back here once the fiber's frames are released. The record catches what
 * is its own and frees itself; anything else goes on unwinding from here (rt_unwound): a
 * cancellation, a faulted scope's unwind, another within's expiry, a drop. */

/* `(catch-fault f)`: `(Ok v)`, or `(Err (Pair code message))` for a task-local fault of the thunk.
 * Not a yield point, but a drop point (the thunk may be a continuation). Faults that end the run
 * never unwind (rt_fault), and none is caught while the task is cancelled: a cancellation stays
 * atomic, and a fault met while it unwinds (a scope's or a drop's) ends the task faulted. A stack
 * overflow is never caught: a native one ends the run (on_overflow), and canonical calls nested
 * too deep (call_canon), which unwind, pass too, as in the interpreter (Fault::catchable). */
W rt_p_catch_fault(int32_t fid, W f) {
    Task *t = cur_task();
    if (run_drops(t)) raise_unwind(cur_task());
    t = cur_task();
    rt_inc(f);
    Handler *h = body_new(t, fid, EFF_CATCH, f);
    body_enter(t, h);
    t = cur_task(); /* the body may have parked and moved (A14) */
    if (h->status == H_RETURN) return mk_ctor1(fid, P_OK, rt_take_return(h));
    /* run_ending is defensive: rt_fault ends the run at once for those codes, never unwinding. */
    if (h->status == H_UNWOUND && t->unw == UNW_FAULT && !atomic_load(&t->cancel)
        && !run_ending(t->fault->code) && strcmp(t->fault->code, "eval.stack_overflow")) {
        Fault *e = t->fault;
        t->fault = NULL;
        t->unw = UNW_NONE;
        handler_free(h);
        W p = rt_alloc_ctor(fid, alang_prelude_ctors[P_PAIR], 2);
        rt_init_field(p, 0, mk_str(fid, e->code, (int64_t)strlen(e->code)));
        rt_init_field(p, 1, mk_str(fid, e->msg, (int64_t)e->len));
        fault_free(e);
        return mk_ctor1(fid, P_ERR, p);
    }
    rt_unwound(h);
}
/* `(within ms f)`: `(Some v)`, or `(None)` once its deadline has passed and the thunk has reached a
 * yield point. The deadline is a timer (arm_within_locked); with ms <= 0 the within has expired at
 * once, so its thunk unwinds at its first yield point and gives `(Some v)` only if it reaches none.
 * A yield point unwinds to the outermost attached within that has expired (raise_interrupt). Among
 * withins due at the same instant the outermost wins: nested withins with equal deadlines give
 * (None), since both have expired by then (the outer one's timer fires first), as in the
 * interpreter, whose late timers expire every within due at one instant together. */
W rt_p_within(int32_t fid, W ms, W f) {
    yield_point(fid);
    int64_t n = want_int(fid, ms);
    Task *t = cur_task();
    rt_inc(f);
    Handler *h = body_new(t, fid, EFF_WITHIN, f);
    h->wtask = t;
    if (n <= 0) {
        atomic_store(&h->expired, 1);
        atomic_fetch_add(&t->interrupts, 1);
    } else {
        pthread_once(&tonce, timer_start);
        lock(&tlock);
        arm_within_locked(h, deadline_after(n));
        unlock(&tlock);
    }
    body_enter(t, h);
    t = cur_task();
    if (h->status == H_RETURN) return mk_ctor1(fid, P_SOME, rt_take_return(h));
    if (h->status == H_UNWOUND && t->unw == UNW_EXPIRE && h->wtarget) {
        t->unw = UNW_NONE;
        handler_free(h);
        return mk_ctor0(P_NONE);
    }
    rt_unwound(h);
}
/* `(timeout ms f)`. */
W rt_p_timeout(int32_t fid, W ms, W f) {
    yield_point(fid);
    int64_t n = want_int(fid, ms);
    W t[1] = { f };
    return group_run(fid, G_TIMEOUT, deadline_after(n > 0 ? n : 0), t, 1, "`timeout`'s thunk");
}
/* `(race f g)`. */
W rt_p_race(int32_t fid, W f, W g) {
    yield_point(fid);
    W t[2] = { f, g };
    return group_run(fid, G_RACE, 0, t, 2, "`race`'s thunk");
}

/* ---- structural walks (mirror alang-interp/src/structural.rs) ------------------------- */
static void cpush(Thr *t, int32_t fid, CItem it) {
    if (t->csp == t->ccap) { t->ccap = t->ccap ? t->ccap * 2 : 1024; t->cst = realloc(t->cst, t->ccap * sizeof(CItem)); if (!t->cst) OOM(fid); }
    t->cst[t->csp++] = it;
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
/* A float as eq, compare and hash see it (A23): every NaN, whatever its sign or payload, is
 * Rust's f64::NAN (positive, so it orders after inf); every other float keeps its bits. */
static uint64_t canon_bits(double x) {
    uint64_t i;
    if (isnan(x)) return 0x7FF8000000000000ULL;
    memcpy(&i, &x, sizeof i);
    return i;
}
static int64_t total_key(double x) {
    int64_t i = (int64_t)canon_bits(x);
    return i ^ (int64_t)(((uint64_t)(i >> 63)) >> 1);
}
#define SIGN(x, y) ((x) < (y) ? -1 : (x) > (y) ? 1 : 0)

/* ---- canonical-via (L1 A6): the walks see a canonical type's values through its function -- */
/* w's canonical function, when w is a constructor of a canonical type (its tag in *tag). */
static CanonFn canon_of(W w, uint32_t *tag) {
    if (IS_PTR(w)) {
        if (HDR(w)->tag >= T_STR) return NULL;
        *tag = HDR(w)->tag;
    } else if (!IS_INT(w) && imm_kind(w) == K_CTOR) *tag = (uint32_t)imm_payload(w);
    else return NULL;
    return alang_ctor_canon[*tag];
}
#define MAX_CANON_DEPTH 64
typedef struct { Task *t; } DepthGuard;
static void depth_unwind(DepthGuard *g) { g->t->canon_depth--; }
/* f's value (owned) on a borrowed w, run on the current task's fiber. A fault inside unwinds
 * through here (and the walk that called it), which restores the depth. More than
 * MAX_CANON_DEPTH calls inside one another is the interpreter's stack overflow. f is pure, so it
 * never yields; one that resumed on another thread did, which is internal, as in the
 * interpreter. The check catches only that: a yield that resumed on the same thread passes. The
 * caller re-fetches thr() afterwards: alang code ran in between (A14). */
static W call_canon(int32_t fid, CanonFn f, W w) {
    Task *me = cur_task();
    if (!me) INTERNAL(fid, "a canonical function ran outside a task");
    if (me->canon_depth >= MAX_CANON_DEPTH)
        rt_fault(fid, "eval.stack_overflow", "canonical functions run more than %d deep, one inside another",
                 MAX_CANON_DEPTH);
    me->canon_depth++;
    DepthGuard g __attribute__((cleanup(depth_unwind))) = { me };
    rt_inc(w);
    Thr *before = thr();
    W r = f(w);
    if (thr() != before) INTERNAL(fid, "a canonical function yielded");
    return r;
}
/* The canonical values a walk holds: a stack, since each is released once its subtree has been
 * walked (a marker below it on the walk's stack), and whatever is left when the walk ends, by
 * return or by unwinding. */
typedef struct { W *v; size_t n, cap; } Held;
static void held_push(int32_t fid, Held *h, W w) {
    if (h->n == h->cap) {
        h->cap = h->cap ? h->cap * 2 : 16;
        h->v = realloc(h->v, h->cap * sizeof(W));
        if (!h->v) OOM(fid);
    }
    h->v[h->n++] = w;
}
static void held_pop(Held *h, size_t k) {
    if (k > h->n) INTERNAL(-1, "held stack underflow");
    for (; k; k--) rt_dec(h->v[--h->n]);
}
static void held_release(Held *h) {
    for (size_t i = 0; i < h->n; i++) rt_dec(h->v[i]);
    free(h->v);
}

/* The Ref and Array objects a walk is inside, innermost last (A1 §2.5, H-3): entered on the way
 * down and left once their contents are done, so meeting one again is a cycle, while the same
 * object twice side by side is not. Only Ref/Array values touch it, and a walk leaves them in
 * the order it entered them, so leaving pops. The stack's first PATH_SCAN entries live in `in`,
 * inside the walk's guard on the C stack, the rest in `v`. While no entry has gone past `in`,
 * membership is an inline scan of it (A1-B); from then on it is a lookup in `set` (open
 * addressing, linear probing, 0 for empty: a Ref or Array is never the null pointer), so a long
 * chain of Refs costs O(1) per entry. */
#define PATH_SCAN 16
typedef struct { W in[PATH_SCAN]; size_t n; W *v; size_t cap; W *set; size_t mask; } OnPath;
static size_t path_hash(W w) {
    uint64_t h = (uint64_t)w * 0x9E3779B97F4A7C15ULL;
    return (size_t)(h ^ (h >> 29));
}
static void set_put(W *set, size_t mask, W w) {
    size_t i = path_hash(w) & mask;
    while (set[i]) i = (i + 1) & mask;
    set[i] = w;
}
/* Removes w, the entry inserted last (a walk leaves in reverse order of entering, and a rehash
 * inserts in stack order): no probe has passed its slot since, so emptying it breaks no chain. */
static void set_del(W *set, size_t mask, W w) {
    size_t i = path_hash(w) & mask;
    while (set[i] != w) i = (i + 1) & mask;
    set[i] = 0;
}
/* The path's i-th entry from the bottom. */
static W path_at(const OnPath *p, size_t i) { return i < PATH_SCAN ? p->in[i] : p->v[i - PATH_SCAN]; }
/* Makes `set` hold the stack, with `size` (a power of two) slots. */
static void path_rehash(int32_t fid, OnPath *p, size_t size) {
    free(p->set);
    p->set = calloc(size, sizeof(W));
    if (!p->set) OOM(fid);
    p->mask = size - 1;
    for (size_t i = 0; i < p->n; i++) set_put(p->set, p->mask, path_at(p, i));
}
/* path_enter once `in` is full or the set exists. Out of line: it would crowd the walks' loops,
 * which every value goes through (A1 perf check). Once the set exists it stays for the rest of
 * the walk, and every later enter and leave goes through the deep path: freeing it would need a
 * rehash on regrowth. */
__attribute__((noinline)) static int path_enter_deep(int32_t fid, OnPath *p, W w) {
    if (p->set) {
        for (size_t i = path_hash(w) & p->mask; p->set[i]; i = (i + 1) & p->mask)
            if (p->set[i] == w) return 0;
    } else {
        for (size_t i = 0; i < PATH_SCAN; i++) /* `in` is full */
            if (p->in[i] == w) return 0;
    }
    if (p->n < PATH_SCAN) p->in[p->n] = w;
    else {
        size_t k = p->n - PATH_SCAN;
        if (k == p->cap) {
            p->cap = p->cap ? p->cap * 2 : PATH_SCAN;
            p->v = realloc(p->v, p->cap * sizeof(W));
            if (!p->v) OOM(fid);
        }
        p->v[k] = w;
    }
    p->n++;
    if (p->set) {
        if (p->n * 2 > p->mask + 1) path_rehash(fid, p, (p->mask + 1) * 2); /* at most half full */
        else set_put(p->set, p->mask, w);
    } else path_rehash(fid, p, 4 * PATH_SCAN); /* the first entry past `in` */
    return 1;
}
/* Enters w; 0 when it is already on the path (a cycle). */
static inline int path_enter(int32_t fid, OnPath *p, W w) {
    if (__builtin_expect(p->n < PATH_SCAN && !p->set, 1)) {
        for (size_t i = 0; i < p->n; i++)
            if (p->in[i] == w) return 0;
        p->in[p->n++] = w;
        return 1;
    }
    return path_enter_deep(fid, p, w);
}
/* path_leave once the set exists, and the underflow check. */
__attribute__((noinline)) static void path_leave_deep(OnPath *p) {
    if (!p->n) INTERNAL(-1, "path stack underflow");
    p->n--;
    set_del(p->set, p->mask, path_at(p, p->n));
}
static inline void path_leave(OnPath *p) {
    if (__builtin_expect(p->n && !p->set, 1)) p->n--;
    else path_leave_deep(p);
}
/* An empty path; `in` is left unset, since only its first n entries are read, and `mask` is read
 * only when `set` is non-NULL. */
static inline void path_init(OnPath *p) {
    p->n = 0;
    p->v = NULL;
    p->cap = 0;
    p->set = NULL;
}
static void path_free(OnPath *p) {
    free(p->v);
    free(p->set);
}

/* `op` met a Ref or Array inside itself. */
__attribute__((noreturn)) static void cyclic(int32_t fid, const char *op) {
    rt_fault(fid, "eval.cyclic_value", "`%s` reached a cyclic value: a Ref or Array that contains itself", op);
    __builtin_unreachable();
}

/* compare_words' state for its cleanup: the stack's base is restored however it ends. Once it
 * has called alang code, the thread is fetched again (A14). */
typedef struct { Thr *t; size_t base; int called; Held held; OnPath l, r; } CmpGuard;
static void cmp_unwind(CmpGuard *g) {
    (g->called ? thr() : g->t)->csp = g->base;
    held_release(&g->held);
    path_free(&g->l);
    path_free(&g->r);
}
/* `op` (eq or compare) names the builtin in a cycle's fault. */
static int compare_words(int32_t fid, W a0, W b0, const char *op) {
    Thr *t = thr();
    /* Field by field: an initializer would zero the paths' `in` on every call. */
    CmpGuard g __attribute__((cleanup(cmp_unwind)));
    g.t = t;
    g.base = t->csp;
    g.called = 0;
    g.held = (Held){0};
    path_init(&g.l);
    path_init(&g.r);
    size_t base = g.base;
    int canon = alang_canon_count != 0;
    cpush(t, fid, (CItem){a0, b0, 0, 0, CMP_PAIR});
    while (t->csp > base) {
        CItem it = t->cst[--t->csp];
        int o;
        if (it.len != CMP_PAIR) { /* a pair costs one test */
            if (it.len == CMP_LENGTHS) { o = SIGN(it.la, it.lb); if (o) { t->csp = base; return o; } continue; }
            if (it.len == CMP_RELEASE) held_pop(&g.held, 2);
            else { path_leave(&g.l); path_leave(&g.r); } /* CMP_LEAVE */
            continue;
        }
        W a = it.a, b = it.b;
        if (a == b) continue;
        uint32_t ta, tb; W *fa, *fb; int64_t na, nb;
        CanonFn cf;
        if (canon && (cf = canon_of(a, &ta))) {
            /* The left side first, as in the interpreter; the pair is then compared in place. */
            if (canon_of(b, &tb) != cf) INTERNAL(fid, "compare met a canonical value and one of another type");
            g.called = 1;
            W ca = call_canon(fid, cf, a);
            held_push(fid, &g.held, ca);
            W cb = call_canon(fid, cf, b);
            held_push(fid, &g.held, cb);
            t = thr();
            g.t = t;
            cpush(t, fid, (CItem){0, 0, 0, 0, CMP_RELEASE}); /* once (ca, cb) is compared */
            cpush(t, fid, (CItem){ca, cb, 0, 0, CMP_PAIR});
            continue;
        }
        if (IS_INT(a) && IS_INT(b)) o = SIGN(int_of(a), int_of(b));
        else if (ctor_parts(a, &ta, &fa, &na) && ctor_parts(b, &tb, &fb, &nb)) {
            if (ta != tb) o = SIGN(ta, tb);
            else { for (int64_t i = na - 1; i >= 0; i--) cpush(t, fid, (CItem){fa[i], fb[i], 0, 0, CMP_PAIR}); o = 0; }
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
            case T_BYTES: {
                Byt *x = AS(Byt, a), *y = AS(Byt, b);
                int64_t m = x->len < y->len ? x->len : y->len;
                int r = memcmp(x->b, y->b, (size_t)m);
                o = r ? SIGN(r, 0) : SIGN(x->len, y->len);
                break;
            }
            case T_FLOAT: o = SIGN(total_key(AS(Flt, a)->x), total_key(AS(Flt, b)->x)); break;
            case T_ARRAY: {
                Arr *x = AS(Arr, a), *y = AS(Arr, b);
                if (!path_enter(fid, &g.l, a) || !path_enter(fid, &g.r, b)) cyclic(fid, op);
                cpush(t, fid, (CItem){0, 0, 0, 0, CMP_LEAVE}); /* once the contents are compared */
                cpush(t, fid, (CItem){0, 0, x->len, y->len, CMP_LENGTHS});
                int64_t m = x->len < y->len ? x->len : y->len;
                for (int64_t i = m - 1; i >= 0; i--) cpush(t, fid, (CItem){arr_load(x, i), arr_load(y, i), 0, 0, CMP_PAIR});
                o = 0;
                break;
            }
            case T_REF:
                if (!path_enter(fid, &g.l, a) || !path_enter(fid, &g.r, b)) cyclic(fid, op);
                cpush(t, fid, (CItem){0, 0, 0, 0, CMP_LEAVE});
                cpush(t, fid, (CItem){AS(RefO, a)->v, AS(RefO, b)->v, 0, 0, CMP_PAIR});
                o = 0;
                break;
            default: INTERNAL(fid, "compare reached values it cannot compare");
            }
        } else INTERNAL(fid, "compare reached values it cannot compare");
        if (o) { t->csp = base; return o; }
    }
    return 0;
}
/* P1 F2: two Int, Char, Bool or Unit words are equal exactly when they are the same word (Float
 * is boxed, and at one type a pointer never equals an immediate). A nullary constructor may have
 * a canonical function, so it takes the walk unless the program has none. */
W rt_p_eq(int32_t fid, W a, W b) {
    if (!IS_PTR(a) && !IS_PTR(b) && (IS_INT(a) || imm_kind(a) != K_CTOR || alang_canon_count == 0))
        return mk_bool(a == b);
    return mk_bool(compare_words(fid, a, b, "eq") == 0);
}
W rt_p_compare(int32_t fid, W a, W b) { return mk_int(compare_words(fid, a, b, "compare")); }

static void fnv_bytes(uint64_t *fnv, const void *p, size_t n) {
    const unsigned char *b = p;
    for (size_t i = 0; i < n; i++) { *fnv ^= b[i]; *fnv *= 0x100000001b3ULL; }
}
static void fnv_word(uint64_t *fnv, uint64_t x) {
    unsigned char b[8];
    for (int i = 0; i < 8; i++) b[i] = (unsigned char)(x >> (8 * i));
    fnv_bytes(fnv, b, 8);
}
/* rt_p_hash's stack, held canonical values and path, freed however it ends. */
typedef struct { W *st; Held held; OnPath p; } HashGuard;
static void hash_unwind(HashGuard *g) { free(g->st); held_release(&g->held); path_free(&g->p); }
/* On rt_p_hash's stack: take the innermost Ref or Array off the path. Never a word: its low bits
 * 100 are not an Int's (xx1), a pointer's (000) or an immediate's (x10). 0, also never a word,
 * releases a canonical value. */
#define HASH_LEAVE ((W)4)
W rt_p_hash(int32_t fid, W w0) {
    uint64_t fnv = 0xcbf29ce484222325ULL;
    HashGuard g __attribute__((cleanup(hash_unwind))); /* field by field, as in compare_words */
    g.st = NULL;
    g.held = (Held){0};
    path_init(&g.p);
    size_t sp = 0, cap = 0;
    int canon = alang_canon_count != 0;
#define HPUSH(x) do { if (sp == cap) { cap = cap ? cap * 2 : 256; g.st = realloc(g.st, cap * sizeof(W)); if (!g.st) OOM(fid); } g.st[sp++] = (x); } while (0)
    HPUSH(w0);
    while (sp) {
        W w = g.st[--sp];
        if (!w) { held_pop(&g.held, 1); continue; }
        uint32_t tag;
        CanonFn cf;
        if (canon && (cf = canon_of(w, &tag))) { /* hashed as its canonical value */
            W c = call_canon(fid, cf, w);
            held_push(fid, &g.held, c);
            HPUSH(0); /* never a word: release c once it is hashed */
            HPUSH(c);
            continue;
        }
        if (IS_INT(w)) { fnv_word(&fnv, 1); fnv_word(&fnv, (uint64_t)int_of(w)); continue; }
        if (!IS_PTR(w)) {
            if (w == HASH_LEAVE) { path_leave(&g.p); continue; } /* canon_of passed it: not a K_CTOR */
            switch (imm_kind(w)) {
            case K_CHAR: fnv_word(&fnv, 2); fnv_word(&fnv, imm_payload(w)); break;
            case K_BOOL: fnv_word(&fnv, 3); fnv_word(&fnv, imm_payload(w)); break;
            case K_UNIT: fnv_word(&fnv, 4); break;
            default: fnv_word(&fnv, 5); fnv_word(&fnv, imm_payload(w)); fnv_word(&fnv, 0);
            }
            continue;
        }
        Hdr *h = HDR(w);
        switch (h->tag) {
        case T_STR: fnv_word(&fnv, 6); fnv_word(&fnv, (uint64_t)AS(Str, w)->len); fnv_bytes(&fnv, AS(Str, w)->b, (size_t)AS(Str, w)->len); break;
        case T_BYTES: fnv_word(&fnv, 11); fnv_word(&fnv, (uint64_t)AS(Byt, w)->len); fnv_bytes(&fnv, AS(Byt, w)->b, (size_t)AS(Byt, w)->len); break; /* not String's 6 */
        case T_FLOAT: fnv_word(&fnv, 7); fnv_word(&fnv, canon_bits(AS(Flt, w)->x)); break;
        case T_ARRAY: {
            Arr *a = AS(Arr, w);
            if (!path_enter(fid, &g.p, w)) cyclic(fid, "hash");
            fnv_word(&fnv, 8);
            fnv_word(&fnv, (uint64_t)a->len);
            HPUSH(HASH_LEAVE); /* once the elements are hashed */
            for (int64_t i = a->len - 1; i >= 0; i--) HPUSH(arr_load(a, i));
            break;
        }
        case T_REF:
            if (!path_enter(fid, &g.p, w)) cyclic(fid, "hash");
            fnv_word(&fnv, 9);
            HPUSH(HASH_LEAVE);
            HPUSH(AS(RefO, w)->v);
            break;
        case T_CLOSURE:
        case T_TASK:
        case T_SCOPE:
        case T_CHAN:
        case T_MUTEX:
        case T_CONN:
        case T_LISTENER:
        case T_TLS:
        case T_CONT: INTERNAL(fid, "hash reached a value it cannot hash");
        default: fnv_word(&fnv, 5); fnv_word(&fnv, h->tag); fnv_word(&fnv, h->arity); for (int i = h->arity - 1; i >= 0; i--) HPUSH(AS(Ctor, w)->f[i]);
        }
    }
#undef HPUSH
    return mk_int(((int64_t)(fnv << 1)) >> 1);
}

/* ---- float formatting: a port of Rust's flt2dec ----------------------------------------
 * `format_shortest` below is core::num::flt2dec::strategy::dragon::format_shortest (Steele &
 * White / Dragon4): the shortest digits that read back as x, the closest such digits to the
 * exact value, and round-half-up on an exact tie. Grisu, which Rust tries first, yields the same
 * digits whenever it succeeds, so this matches `{:?}` digit for digit. */
#define BIG_LIMBS 40 /* 1280 bits, as Rust's Big32x40 */
typedef struct { int n; uint32_t d[BIG_LIMBS]; } Big; /* little-endian limbs, d[n..] are 0 */

static void big_from_u64(Big *x, uint64_t v) {
    memset(x, 0, sizeof *x);
    x->d[0] = (uint32_t)v;
    x->d[1] = (uint32_t)(v >> 32);
    x->n = x->d[1] ? 2 : x->d[0] ? 1 : 0;
}
static void big_mul_small(Big *x, uint32_t m) {
    uint64_t carry = 0;
    for (int i = 0; i < x->n; i++) {
        uint64_t v = (uint64_t)x->d[i] * m + carry;
        x->d[i] = (uint32_t)v;
        carry = v >> 32;
    }
    if (carry) x->d[x->n++] = (uint32_t)carry;
}
static void big_mul_pow2(Big *x, int bits) {
    int limbs = bits / 32, b = bits % 32;
    if (x->n == 0) return;
    for (int i = x->n - 1; i >= 0; i--) x->d[i + limbs] = x->d[i];
    for (int i = 0; i < limbs; i++) x->d[i] = 0;
    x->n += limbs;
    if (b) {
        uint32_t over = x->d[x->n - 1] >> (32 - b);
        for (int i = x->n - 1; i > limbs; i--) x->d[i] = (x->d[i] << b) | (x->d[i - 1] >> (32 - b));
        x->d[limbs] <<= b;
        if (over) x->d[x->n++] = over;
    }
}
static void big_mul_pow10(Big *x, int k) {
    for (; k >= 9; k -= 9) big_mul_small(x, 1000000000u);
    static const uint32_t p10[9] = {1, 10, 100, 1000, 10000, 100000, 1000000, 10000000, 100000000};
    if (k) big_mul_small(x, p10[k]);
}
static void big_add(Big *x, const Big *y) {
    int n = x->n > y->n ? x->n : y->n;
    uint64_t carry = 0;
    for (int i = 0; i < n; i++) {
        uint64_t v = (uint64_t)x->d[i] + y->d[i] + carry;
        x->d[i] = (uint32_t)v;
        carry = v >> 32;
    }
    x->n = n;
    if (carry) x->d[x->n++] = 1;
}
static void big_sub(Big *x, const Big *y) { /* requires x >= y */
    int64_t borrow = 0;
    for (int i = 0; i < x->n; i++) {
        int64_t v = (int64_t)x->d[i] - (i < y->n ? y->d[i] : 0) - borrow;
        borrow = v < 0;
        x->d[i] = (uint32_t)(v + (borrow << 32));
    }
    while (x->n > 0 && x->d[x->n - 1] == 0) x->n--;
}
static int big_cmp(const Big *x, const Big *y) {
    if (x->n != y->n) return x->n < y->n ? -1 : 1;
    for (int i = x->n - 1; i >= 0; i--)
        if (x->d[i] != y->d[i]) return x->d[i] < y->d[i] ? -1 : 1;
    return 0;
}
/* `a.cmp(b) < rounding` in Rust: a <= b when the interval is inclusive, else a < b. */
static int big_below(const Big *a, const Big *b, int inclusive) {
    int c = big_cmp(a, b);
    return inclusive ? c <= 0 : c < 0;
}

/* The digits (written to buf, returned count) and the exponent k with x = 0.d1d2... * 10^k for a
 * finite x != 0, as Rust's decoder + dragon::format_shortest compute them. */
static int format_shortest(double x, char *buf, int *k_out) {
    uint64_t bits;
    memcpy(&bits, &x, sizeof bits);
    int be = (int)((bits >> 52) & 0x7FF);
    uint64_t frac = bits & ((1ULL << 52) - 1);
    /* flt2dec::decoder::decode: v = mant * 2^exp; low = (mant - minus) * 2^exp; high = (mant + plus) * 2^exp. */
    uint64_t mant, minus = 1, plus = 1;
    int exp, inclusive;
    if (be == 0) { mant = frac << 1; exp = -1075; inclusive = (mant & 1) == 0; } /* f64::integer_decode of a subnormal */
    else {
        uint64_t m = frac | (1ULL << 52);
        exp = be - 1075;
        inclusive = (m & 1) == 0;
        if (frac == 0) { mant = m << 2; plus = 2; exp -= 2; } /* the gap below a power of two is half */
        else { mant = m << 1; exp -= 1; }
    }
    /* estimate_scaling_factor: 10^(k-1) < high <= 10^(k+1). */
    int nbits = 64 - __builtin_clzll(mant + plus - 1);
    int k = (int)(((int64_t)(nbits + exp) * 1292913986LL) >> 32);
    Big bm, bminus, bplus, scale, t;
    big_from_u64(&bm, mant);
    big_from_u64(&bminus, minus);
    big_from_u64(&bplus, plus);
    big_from_u64(&scale, 1);
    if (exp < 0) big_mul_pow2(&scale, -exp);
    else { big_mul_pow2(&bm, exp); big_mul_pow2(&bminus, exp); big_mul_pow2(&bplus, exp); }
    if (k >= 0) big_mul_pow10(&scale, k);
    else { big_mul_pow10(&bm, -k); big_mul_pow10(&bminus, -k); big_mul_pow10(&bplus, -k); }
    t = bm;
    big_add(&t, &bplus);
    if (big_below(&scale, &t, inclusive)) k++;
    else { big_mul_small(&bm, 10); big_mul_small(&bminus, 10); big_mul_small(&bplus, 10); }
    Big s2 = scale, s4 = scale, s8 = scale;
    big_mul_pow2(&s2, 1);
    big_mul_pow2(&s4, 2);
    big_mul_pow2(&s8, 3);
    int i = 0, down, up;
    for (;;) {
        int d = 0;
        if (big_cmp(&bm, &s8) >= 0) { big_sub(&bm, &s8); d += 8; }
        if (big_cmp(&bm, &s4) >= 0) { big_sub(&bm, &s4); d += 4; }
        if (big_cmp(&bm, &s2) >= 0) { big_sub(&bm, &s2); d += 2; }
        if (big_cmp(&bm, &scale) >= 0) { big_sub(&bm, &scale); d += 1; }
        buf[i++] = (char)('0' + d);
        down = big_below(&bm, &bminus, inclusive);
        t = bm;
        big_add(&t, &bplus);
        up = big_below(&scale, &t, inclusive);
        if (down || up) break;
        big_mul_small(&bm, 10);
        big_mul_small(&bminus, 10);
        big_mul_small(&bplus, 10);
    }
    /* Round up when only `up` holds, or both hold and the rest is at least half (2*mant >= scale). */
    t = bm;
    big_mul_pow2(&t, 1);
    if (up && (!down || big_cmp(&t, &scale) >= 0)) {
        int j = i - 1;
        while (j >= 0 && buf[j] == '9') j--;
        if (j >= 0) {
            buf[j]++;
            for (int m = j + 1; m < i; m++) buf[m] = '0';
        } else { /* 99..9 becomes 100..0 with one more digit and a larger exponent */
            buf[0] = '1';
            for (int m = 1; m < i; m++) buf[m] = '0';
            buf[i++] = '0';
            k++;
        }
    }
    *k_out = k;
    return i;
}

/* Rust's `{:?}` for f64 (decimal when 1e-4 <= |x| < 1e16, otherwise exponent form), plus alang's
 * rule that a float always contains a '.'. `out` needs 32 bytes. */
static void fmt_float(double x, char *out) {
    if (isnan(x)) { strcpy(out, "#nan"); return; }
    if (isinf(x)) { strcpy(out, x > 0 ? "#inf" : "#-inf"); return; }
    if (x == 0) { strcpy(out, signbit(x) ? "-0.0" : "0.0"); return; }
    char dig[32];
    int k, nd = format_shortest(x, dig, &k);
    char *o = out;
    if (signbit(x)) *o++ = '-';
    double ax = fabs(x);
    if (ax >= 1e-4 && ax < 1e16) { /* flt2dec::digits_to_dec_str with frac_digits = 1 */
        if (k <= 0) {
            *o++ = '0'; *o++ = '.';
            for (int i = 0; i < -k; i++) *o++ = '0';
            for (int i = 0; i < nd; i++) *o++ = dig[i];
        } else if (k < nd) {
            for (int i = 0; i < nd; i++) { if (i == k) *o++ = '.'; *o++ = dig[i]; }
        } else {
            for (int i = 0; i < k; i++) *o++ = i < nd ? dig[i] : '0';
            *o++ = '.'; *o++ = '0';
        }
        *o = 0;
    } else { /* flt2dec::digits_to_exp_str, then the '.' */
        *o++ = dig[0];
        *o++ = '.';
        if (nd > 1) for (int i = 1; i < nd; i++) *o++ = dig[i];
        else *o++ = '0';
        snprintf(o, 8, "e%d", k - 1);
    }
}

typedef struct { char *b; size_t n, cap; int32_t fid; } Buf;
static void put(Buf *b, const char *s, size_t n) {
    if (b->n + n + 1 > b->cap) { b->cap = (b->n + n + 1) * 2; b->b = realloc(b->b, b->cap); if (!b->b) OOM(b->fid); }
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
/* rt_p_show's stack, output, held canonical values and path, freed however it ends. */
typedef struct { SItem *st; Buf *out; Held held; OnPath p; } ShowGuard;
/* A marker is an SItem whose text is empty (no text printed is); its w says which: SHOW_RELEASE
 * releases the canonical value on top of the held stack, SHOW_LEAVE takes the innermost Ref or
 * Array off the path. */
enum { SHOW_RELEASE, SHOW_LEAVE };
static void show_unwind(ShowGuard *g) { free(g->st); free(g->out->b); held_release(&g->held); path_free(&g->p); }
W rt_p_show(int32_t fid, W w0) {
    Buf out = {.fid = fid};
    ShowGuard g __attribute__((cleanup(show_unwind))); /* field by field, as in compare_words */
    g.st = NULL;
    g.out = &out;
    g.held = (Held){0};
    path_init(&g.p);
    size_t sp = 0, cap = 0;
    int canon = alang_canon_count != 0;
#define SPUSH(x, t) do { if (sp == cap) { cap = cap ? cap * 2 : 256; g.st = realloc(g.st, cap * sizeof(SItem)); if (!g.st) OOM(fid); } g.st[sp++] = (SItem){(x), (t)}; } while (0)
    SPUSH(w0, NULL);
    while (sp) {
        SItem it = g.st[--sp];
        if (it.text) {
            if (*it.text) puts_(&out, it.text);
            else if (it.w == SHOW_RELEASE) held_pop(&g.held, 1);
            else path_leave(&g.p); /* SHOW_LEAVE */
            continue;
        }
        W w = it.w;
        uint32_t tag;
        CanonFn cf;
        if (canon && (cf = canon_of(w, &tag))) { /* `(f c)`, or `c` without generate-via (A7) */
            W c = call_canon(fid, cf, w);
            held_push(fid, &g.held, c);
            const char *via = alang_ctor_via[tag];
            if (via) {
                puts_(&out, "(");
                puts_(&out, via);
                puts_(&out, " ");
                SPUSH(0, ")");
            }
            SPUSH(SHOW_RELEASE, ""); /* once c is shown */
            SPUSH(c, NULL);
            continue;
        }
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
        Arr *arr = NULL; /* an array's elements, read through arr_load (P2) */
        int64_t n = 0;
        switch (h->tag) {
        case T_STR: show_str(&out, AS(Str, w)); continue;
        case T_FLOAT: fmt_float(AS(Flt, w)->x, tmp); puts_(&out, tmp); continue;
        case T_BYTES: {
            static const char hexd[] = "0123456789abcdef";
            Byt *x = AS(Byt, w);
            puts_(&out, "#x\"");
            for (int64_t i = 0; i < x->len; i++) {
                char p[2] = {hexd[x->b[i] >> 4], hexd[x->b[i] & 15]};
                put(&out, p, 2);
            }
            puts_(&out, "\"");
            continue;
        }
        case T_CLOSURE: puts_(&out, "<function>"); continue;
        case T_TASK: puts_(&out, "<task>"); continue;
        case T_SCOPE: puts_(&out, "<scope>"); continue;
        case T_CHAN: puts_(&out, "<chan>"); continue;
        case T_MUTEX: puts_(&out, "<mutex>"); continue;
        case T_CONN:
        case T_LISTENER: { /* plan A2: only reached internally, since `show` refuses sockets statically */
            SockO *s = AS(SockO, w);
            char a[64];
            puts_(&out, h->tag == T_CONN ? "<conn " : "<listener ");
            puts_(&out, addr_text(&s->local, a));
            if (h->tag == T_CONN) {
                puts_(&out, " -> ");
                puts_(&out, addr_text(&s->peer, a));
            }
            puts_(&out, ">");
            continue;
        }
        case T_TLS: { /* likewise; the interpreter's `<tls L -> P (SNI)>` */
            SockO *s = AS(SockO, w);
            char a[64];
            puts_(&out, "<tls ");
            puts_(&out, addr_text(&s->local, a));
            puts_(&out, " -> ");
            puts_(&out, addr_text(&s->peer, a));
            puts_(&out, " (");
            puts_(&out, s->sni ? s->sni : "");
            puts_(&out, ")>");
            continue;
        }
        case T_CONT: puts_(&out, "<function>"); continue;
        case T_ARRAY:
        case T_REF:
            if (!path_enter(fid, &g.p, w)) { puts_(&out, "<cycle>"); continue; }
            SPUSH(SHOW_LEAVE, ""); /* below the `)`: once the contents are shown */
            if (h->tag == T_ARRAY) { puts_(&out, "(array"); arr = AS(Arr, w); n = arr->len; }
            else { puts_(&out, "(ref"); items = &AS(RefO, w)->v; n = 1; }
            break;
        default: puts_(&out, "("); puts_(&out, alang_ctor_names[h->tag]); items = AS(Ctor, w)->f; n = h->arity;
        }
        SPUSH(0, ")");
        for (int64_t i = n - 1; i >= 0; i--) { SPUSH(arr ? arr_load(arr, i) : items[i], NULL); SPUSH(0, " "); }
    }
#undef SPUSH
    return mk_str(fid, out.b ? out.b : "", (int64_t)out.n);
}
