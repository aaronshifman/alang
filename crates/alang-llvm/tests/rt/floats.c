#include "runtime.c"

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #c); return 1; } } while (0)

static W bits_float(uint64_t b) { double x; memcpy(&x, &b, 8); return mk_float(0, x); }

/* A23: NaNs of every sign and payload are one value to eq, compare and hash, ordered after inf;
 * -0.0 and 0.0 stay distinct; show prints each as #nan. */
int main(void) {
    thr_register();
    W nan = bits_float(0x7FF8000000000000ULL);
    W inf = mk_float(0, INFINITY);
    W z = mk_float(0, 0.0), nz = mk_float(0, -0.0);
    uint64_t others[] = {0xFFF8000000000000ULL, 0x7FF0000000000001ULL, 0xFFF800000000BEEFULL, 0x7FFFFFFFFFFFFFFFULL};
    for (size_t i = 0; i < sizeof others / sizeof *others; i++) {
        W o = bits_float(others[i]);
        CHECK(compare_words(0, o, nan, "compare") == 0);
        CHECK(compare_words(0, inf, o, "compare") == -1);
        CHECK(compare_words(0, o, inf, "compare") == 1);
        CHECK(rt_p_hash(0, o) == rt_p_hash(0, nan));
        W s = rt_p_show(0, o);
        CHECK(AS(Str, s)->len == 4 && !memcmp(AS(Str, s)->b, "#nan", 4));
        rt_dec(s);
        rt_dec(o);
    }
    CHECK(compare_words(0, nz, z, "compare") == -1);
    CHECK(rt_p_hash(0, nz) != rt_p_hash(0, z));
    rt_dec(nan); rt_dec(inf); rt_dec(z); rt_dec(nz);
    if (live_total() != 0) { fprintf(stderr, "live %lld\n", (long long)live_total()); return 1; }
    printf("ok\n");
    return 0;
}
