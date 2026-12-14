#include "runtime.c"

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #c); return 1; } } while (0)

/* A1: a walk's path (OnPath) against a plain model, through random enters and leaves deep enough
 * to use its hash set, with scattered words so its probe chains collide. */
int main(void) {
    enum { WORDS = 300, STEPS = 200000 };
    uint64_t seed = 0x243F6A8885A308D3ULL;
    /* Pointer-shaped (16-byte aligned, never 0) and scattered, so they collide in the set. */
    W words[WORDS];
    for (int i = 0; i < WORDS; i++) {
        seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
        words[i] = (W)(((seed >> 24) | 1) << 4);
    }
    int on[WORDS] = {0};
    int stack[WORDS];
    int n = 0;
    OnPath p = {0};
    for (int s = 0; s < STEPS; s++) {
        seed = seed * 6364136223846793005ULL + 1442695040888963407ULL;
        int i = (int)((seed >> 33) % WORDS);
        /* Mostly enter, so the path grows past PATH_SCAN; leave more once it is deep. */
        if (n > 0 && (seed >> 20) % 100 < (unsigned)(n > 200 ? 70 : 45)) {
            path_leave(&p);
            on[stack[--n]] = 0;
        } else {
            int entered = path_enter(0, &p, words[i]);
            CHECK(entered == !on[i]);
            if (entered) { on[i] = 1; stack[n++] = i; }
        }
        CHECK(p.n == (size_t)n);
    }
    while (n) { path_leave(&p); on[stack[--n]] = 0; }
    for (int i = 0; i < WORDS; i++) CHECK(path_enter(0, &p, words[i]));
    path_free(&p);
    printf("ok\n");
    return 0;
}
