/* A raise on a fiber passes through two C frames with cleanup attributes. One cleanup switches back
 * to main, a second OS thread resumes the fiber, and unwinding continues there to fiber_main's
 * catch point (C4 plan, B1). */
#define ALANG_OWN_FIBER_MAIN
#include "runtime.c"

static void *main_sp;
static Stack *st;
static Task ft;
static int cleaned, caught;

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
static void test_caught(Task *t) {
    (void)t;
    caught = 1;
    ctx_switch(&ft.sp, main_sp);
    abort();
}
void fiber_main(void *arg) {
    Task *t = arg;
    t->catch_fp = (uintptr_t)__builtin_frame_address(0);
    middle();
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
    ft.sp = fiber_init(st, &ft);
    ctx_switch(&main_sp, ft.sp); /* runs until cleanup_migrate switches out */
    if (cleaned != 1 + 10 || caught) { fprintf(stderr, "first leg: %d %d\n", cleaned, caught); return 1; }
    pthread_t th;
    pthread_create(&th, NULL, resume_it, NULL);
    pthread_join(th, NULL);
    if (!caught) { fprintf(stderr, "not caught\n"); return 1; }
    printf("ok\n");
    return 0;
}
