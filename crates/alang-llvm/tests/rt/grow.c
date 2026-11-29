/* R14: when growing an array in `array-push` fails, the fault leaves the array whole (its old
 * buffer, length and capacity), so a later decrement walks a valid buffer. `realloc` is made to
 * fail on demand, and `_exit` (where a run-ending fault ends) returns here instead. */
#include <setjmp.h>
#include <stdlib.h>
#include <unistd.h>

static int fail_realloc;
static void *test_realloc(void *p, size_t n) { return fail_realloc ? NULL : realloc(p, n); }
static jmp_buf ended;
static int exit_code;
__attribute__((noreturn)) static void test_exit(int code) {
    exit_code = code;
    longjmp(ended, 1);
}
#define realloc test_realloc
#define _exit test_exit
#include "runtime.c"
#undef _exit
#undef realloc

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #c); return 1; } } while (0)

int main(void) {
    thr_register();
    W r = rt_p_ref_new(0, mk_int(7));
    W a = rt_p_array_new(0, mk_int(4), r);
    Arr *x = AS(Arr, a);
    W *buf = x->buf;
    CHECK(x->len == 4 && x->cap == 4);
    fail_realloc = 1;
    if (!setjmp(ended)) {
        rt_p_array_push(0, mk_int(1), a);
        CHECK(!"array-push grew a full array without realloc");
    }
    fail_realloc = 0;
    CHECK(exit_code == 101);
    CHECK(x->buf == buf && x->len == 4 && x->cap == 4);
    /* the decrement walks the old buffer, dropping the array's four references to the Ref */
    rt_dec(a);
    CHECK(HDR(r)->rc == 1);
    rt_dec(r);
    CHECK(live_total() == 0);
    printf("ok\n");
    return 0;
}
