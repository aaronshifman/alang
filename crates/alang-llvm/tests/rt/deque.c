#include "runtime.c"

/* Items are never NULL or DQ_ABORT (1), so the values pushed are 2..=N+1. */
#define N 2000000
static Deque q;
static _Atomic int64_t sum, count;
static _Atomic int done;

static void *thief(void *arg) {
    (void)arg;
    for (;;) {
        void *x = dq_steal(&q);
        if (x == DQ_ABORT) continue;
        if (x) { atomic_fetch_add(&sum, (int64_t)(intptr_t)x); atomic_fetch_add(&count, 1); continue; }
        if (atomic_load(&done)) return NULL;
    }
}

int main(void) {
    dq_init(&q, 16);
    pthread_t t[3];
    for (int i = 0; i < 3; i++) pthread_create(&t[i], NULL, thief, NULL);
    for (int64_t i = 1; i <= N; i++) {
        dq_push(&q, (void *)(intptr_t)(i + 1));
        if (i % 3 == 0) {
            void *x = dq_take(&q);
            if (x) { atomic_fetch_add(&sum, (int64_t)(intptr_t)x); atomic_fetch_add(&count, 1); }
        }
    }
    for (void *x; (x = dq_take(&q));) { atomic_fetch_add(&sum, (int64_t)(intptr_t)x); atomic_fetch_add(&count, 1); }
    atomic_store(&done, 1);
    for (int i = 0; i < 3; i++) pthread_join(t[i], NULL);
    if (count != N || sum != (int64_t)N * (N + 1) / 2 + N) { fprintf(stderr, "%lld %lld\n", (long long)count, (long long)sum); return 1; }
    if (!dq_empty(&q)) return 1;
    /* FIFO from the owner's side, as ALANG_THREADS=1 uses it */
    for (intptr_t i = 2; i <= 4; i++) dq_push(&q, (void *)i);
    if (dq_empty(&q)) return 1;
    if (dq_steal(&q) != (void *)2 || dq_steal(&q) != (void *)3 || dq_take(&q) != (void *)4) return 1;
    if (!dq_empty(&q)) return 1;
    printf("ok\n");
    return 0;
}
