/* A raise on a fiber passes through two C frames with cleanup attributes. One cleanup switches back
 * to main, a second OS thread resumes the fiber, and unwinding continues there to the catch point:
 * task_body's frame pointer, caught at fiber_main or task_body (C4 plan, B1). fiber_start's
 * stack-terminating CFI only matters for the end-of-stack fallback, which this test asserts is
 * not taken; it does not test the CFI itself. */
#define ALANG_OWN_FIBER_MAIN
#include "runtime.c"

static void *main_sp;
static Stack *st;
static Task ft;
static int cleaned, caught, caught_at_end;
static uintptr_t caught_in;

static void cleanup_count(int *p) { cleaned += *p; }
static void cleanup_migrate(int *p) {
    cleaned += *p;
    ctx_switch(&ft.sp, main_sp); /* resumed by another thread */
}
static __attribute__((noinline)) void inner(void) {
    int a __attribute__((cleanup(cleanup_count))) = 1;
    raise_unwind(&ft);
}
static __attribute__((noinline)) void middle(void) {
    int b __attribute__((cleanup(cleanup_migrate))) = 10;
    inner();
}
/* The stop function's catch, overridden here: record, and return to main for good. */
static void test_caught(Fiber *f, _Unwind_Action actions, struct _Unwind_Context *ctx) {
    if (f != &ft.main) abort();
    caught = 1;
    caught_at_end = (actions & _UA_END_OF_STACK) != 0;
    caught_in = (uintptr_t)_Unwind_GetRegionStart(ctx);
    ctx_switch(&ft.sp, main_sp);
    abort();
}
/* As in the runtime's fiber_main: the catch point is the frame of a callee of fiber_main. */
static __attribute__((noinline)) void task_body(Task *t) {
    t->main.catch_fp = (uintptr_t)__builtin_frame_address(0);
    middle();
}
void fiber_main(void *arg) {
    task_body(arg);
    abort(); /* never returns normally */
}
static void *resume_it(void *x) {
    (void)x;
    thr_register();
    ctx_switch(&main_sp, ft.sp);
    return NULL;
}
int main(void) {
    thr_register();
    on_caught = test_caught;
    st = stack_get(TASK_STACK);
    ft.fib = &ft.main; /* raise_unwind unwinds the task's running fiber, its own here */
    ft.sp = fiber_init(st, &ft, fiber_start);
    ctx_switch(&main_sp, ft.sp); /* runs until cleanup_migrate switches out */
    if (cleaned != 1 + 10 || caught) { fprintf(stderr, "first leg: %d %d\n", cleaned, caught); return 1; }
    pthread_t th;
    pthread_create(&th, NULL, resume_it, NULL);
    pthread_join(th, NULL);
    if (!caught) { fprintf(stderr, "not caught\n"); return 1; }
    /* Caught at a real frame with unwind info (fiber_main, or task_body where _Unwind_GetCFA is the
     * true CFA), before the unwinder reached fiber_start, the end of the stack. */
    if (caught_at_end) { fprintf(stderr, "caught only at the end of the stack\n"); return 1; }
    if (caught_in != (uintptr_t)fiber_main && caught_in != (uintptr_t)task_body) {
        fprintf(stderr, "caught in the frame at %#lx, not fiber_main or task_body\n", (unsigned long)caught_in);
        return 1;
    }
    printf("ok\n");
    return 0;
}
