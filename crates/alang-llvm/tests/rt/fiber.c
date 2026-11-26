#define ALANG_OWN_FIBER_MAIN
#include "runtime.c"

static void *main_sp;
static Stack *st[2];
static void *fsp[2];
static long counter;

static long deep(long n) { return n == 0 ? 0 : 1 + deep(n - 1) + (counter & 0); }

/* The stack pointer inside a non-inlined call, mod 16. The ABI fixes it for every call (the same
 * call site on the main stack gives the reference), so a fiber started misaligned shows here. */
static __attribute__((noinline)) unsigned sp_mod16(void) {
    uintptr_t r;
#if defined(__x86_64__)
    __asm__ volatile("movq %%rsp, %0" : "=r"(r));
#else
    __asm__ volatile("mov %0, sp" : "=r"(r));
#endif
    return (unsigned)(r % 16);
}
static unsigned sp_ref;

void fiber_main(void *arg) {
    long me = (long)arg;
    if (sp_mod16() != sp_ref) { fprintf(stderr, "misaligned fiber stack\n"); abort(); }
    double d = 1.0 + me;
    for (long i = 0; i < 500000; i++) {
        counter++;
        d *= 1.0000001;
        ctx_switch(&fsp[me], main_sp);
    }
    if (deep(100000) != 100000 || d < 1.0) abort();
    ctx_switch(&fsp[me], main_sp);
    abort();
}

int main(void) {
    sp_ref = sp_mod16();
    thr_register();
    for (long i = 0; i < 2; i++) {
        st[i] = stack_get(TASK_STACK);
        fsp[i] = fiber_init(st[i], (void *)i, fiber_start);
    }
    double keep = 2.5;
    long k = 7;
    for (long i = 0; i < 1000002; i++) {
        ctx_switch(&main_sp, fsp[i & 1]);
        k += 1;
    }
    if (counter != 1000000 || keep != 2.5 || k != 1000009) { fprintf(stderr, "%ld\n", counter); return 1; }
    stack_put(st[0]);
    Stack *again = stack_get(TASK_STACK);
    if (again != st[0]) { fprintf(stderr, "the pool did not reuse a stack\n"); return 1; }
    printf("ok\n");
    return 0;
}
