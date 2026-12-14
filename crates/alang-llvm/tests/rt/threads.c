#include "runtime.c"

static void *work(void *arg) {
    (void)arg;
    thr_register();
    for (int i = 0; i < 200000; i++) {
        W o = rt_alloc_ctor(0, 1, 2);
        rt_init_field(o, 0, mk_int(i));
        rt_init_field(o, 1, mk_str(0, "abc", 3));
        W o2 = rt_alloc_ctor(0, 1, 2);
        rt_init_field(o2, 0, mk_int(i));
        rt_init_field(o2, 1, mk_str(0, "abc", 3));
        if (compare_words(0, o, o2, "compare") != 0) abort();
        if (rt_p_hash(0, o) != rt_p_hash(0, o2)) abort();
        rt_dec(o);
        rt_dec(o2);
    }
    return NULL;
}

int main(void) {
    thr_register();
    pthread_t t[4];
    for (int i = 0; i < 4; i++) pthread_create(&t[i], NULL, work, NULL);
    for (int i = 0; i < 4; i++) pthread_join(t[i], NULL);
    if (live_total() != 0) { fprintf(stderr, "live %lld\n", (long long)live_total()); return 1; }
    printf("ok\n");
    return 0;
}
