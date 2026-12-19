/* P2: the array layout. The field offsets and the layout flag are fixed (emit.rs hard-codes them
 * for inline array-get/array-set!); an (Array Bool) made by array-new is bit-packed, LSB first,
 * and reads, writes, grows, frees, shows, hashes and compares exactly as a word array of the same
 * Bools does. P4: likewise an (Array Char) made by array-new, packed as 32-bit code points. `_exit` (where a run-ending fault ends) returns here, as in grow.c. */
#include <setjmp.h>
#include <stddef.h>
#include <stdlib.h>
#include <unistd.h>

static jmp_buf ended;
static int exit_code;
__attribute__((noreturn)) static void test_exit(int code) {
    exit_code = code;
    longjmp(ended, 1);
}
#define _exit test_exit
#include "runtime.c"
#undef _exit

/* A fault ends by `_exit` with the output locks held: release them to fault again. */
static void after_fault(void) {
    pthread_mutex_unlock(&out_mx);
    pthread_mutex_unlock(&end_mx);
}
#define CHECK(c) do { if (!(c)) { fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #c); return 1; } } while (0)

static int same_str(W s, const char *want) {
    int ok = AS(Str, s)->len == (int64_t)strlen(want) && !memcmp(AS(Str, s)->b, want, strlen(want));
    if (!ok) fprintf(stderr, "got %.*s, want %s\n", (int)AS(Str, s)->len, AS(Str, s)->b, want);
    rt_dec(s);
    return ok;
}

/* A word array holding the same Bools as `p`, built without the packed paths. */
static W words_like(W p) {
    Arr *x = AS(Arr, p);
    W a = mk_array(0, x->len);
    for (int64_t i = 0; i < x->len; i++) ((W *)AS(Arr, a)->buf)[i] = arr_load(x, i);
    return a;
}

int main(void) {
    thr_register();
    /* the offsets and the flag that emit.rs hard-codes */
    CHECK(offsetof(Hdr, arity) == 6 && sizeof(((Hdr *)0)->arity) == 2);
    CHECK(offsetof(Arr, len) == 8 && offsetof(Arr, cap) == 16 && offsetof(Arr, buf) == 24);
    CHECK(ARR_WORDS == 0 && ARR_BITS == 1 && ARR_U32 == 2);
    CHECK(mk_bool(0) == 6 && mk_bool(1) == 38);

    /* array-new picks the layout from its element */
    W ints = rt_p_array_new(0, mk_int(3), mk_int(5));
    CHECK(HDR(ints)->arity == ARR_WORDS);
    W str = mk_str(0, "s", 1);
    W strs = rt_p_array_new(0, mk_int(2), str);
    CHECK(HDR(strs)->arity == ARR_WORDS);
    W b = rt_p_array_new(0, mk_int(19), mk_bool(1));
    Arr *x = AS(Arr, b);
    CHECK(HDR(b)->arity == ARR_BITS && x->len == 19 && x->cap == 19);
    unsigned char *bits = x->buf;
    CHECK(bits[0] == 0xFF && bits[1] == 0xFF && (bits[2] & 7) == 7);
    CHECK(rt_p_array_get(0, mk_int(18), b) == mk_bool(1));

    /* element i is bit i & 7 of byte i >> 3; set writes the bit */
    rt_p_array_set(0, mk_int(0), mk_bool(0), b);
    rt_p_array_set(0, mk_int(9), mk_bool(0), b);
    rt_p_array_set(0, mk_int(17), mk_bool(0), b);
    CHECK(bits[0] == 0xFE && bits[1] == 0xFD && (bits[2] & 7) == 5);
    CHECK(rt_p_array_get(0, mk_int(0), b) == mk_bool(0) && rt_p_array_get(0, mk_int(1), b) == mk_bool(1));
    CHECK(rt_p_array_get(0, mk_int(9), b) == mk_bool(0) && rt_p_array_get(0, mk_int(17), b) == mk_bool(0));
    rt_p_array_set(0, mk_int(9), mk_bool(1), b);
    CHECK(bits[1] == 0xFF && rt_p_array_length(0, b) == mk_int(19));

    /* push grows a packed array across the initial capacity and byte boundaries */
    W e = rt_p_array_new(0, mk_int(0), mk_bool(0));
    CHECK(HDR(e)->arity == ARR_BITS && AS(Arr, e)->len == 0 && AS(Arr, e)->cap == 4);
    for (int i = 0; i < 130; i++) {
        rt_p_array_push(0, mk_bool(i % 3 == 0), e);
        CHECK(AS(Arr, e)->len == i + 1 && AS(Arr, e)->cap >= i + 1);
        for (int j = 0; j <= i; j++) CHECK(rt_p_array_get(0, mk_int(j), e) == mk_bool(j % 3 == 0));
    }
    CHECK(AS(Arr, e)->cap == 256);

    /* show, eq, compare and hash read the Bools back: a packed array is indistinguishable from a
     * word array of the same Bools */
    W s = rt_p_array_new(0, mk_int(3), mk_bool(0));
    rt_p_array_set(0, mk_int(1), mk_bool(1), s);
    CHECK(same_str(rt_p_show(0, s), "(array false true false)"));
    W ws = words_like(s);
    CHECK(rt_p_eq(0, s, ws) == mk_bool(1) && rt_p_compare(0, s, ws) == mk_int(0));
    CHECK(rt_p_hash(0, s) == rt_p_hash(0, ws));
    W we = words_like(e);
    CHECK(rt_p_eq(0, e, we) == mk_bool(1) && rt_p_hash(0, e) == rt_p_hash(0, we));
    W t = rt_p_array_new(0, mk_int(3), mk_bool(0));
    CHECK(rt_p_compare(0, t, s) == mk_int(-1) && rt_p_compare(0, s, t) == mk_int(1));
    CHECK(rt_p_eq(0, t, s) == mk_bool(0) && rt_p_hash(0, t) != rt_p_hash(0, s));
    rt_p_array_push(0, mk_bool(0), t);
    CHECK(rt_p_compare(0, t, ws) == mk_int(-1));
    /* nested: an array of packed arrays */
    W nest = rt_p_array_new(0, mk_int(2), s);
    W nestw = rt_p_array_new(0, mk_int(2), ws);
    CHECK(same_str(rt_p_show(0, nest), "(array (array false true false) (array false true false))"));
    CHECK(rt_p_eq(0, nest, nestw) == mk_bool(1) && rt_p_hash(0, nest) == rt_p_hash(0, nestw));

    /* marking a packed array shared walks no elements; freeing it frees its bytes */
    mark_shared(nest);
    CHECK(HDR(nest)->shared && HDR(s)->shared);
    rt_dec(nest);
    rt_dec(nestw);
    rt_dec(s);
    rt_dec(ws);
    rt_dec(t);
    rt_dec(e);
    rt_dec(we);
    rt_dec(b);
    rt_dec(ints);
    rt_dec(strs);
    rt_dec(str);
    CHECK(live_total() == 0);

    /* P4: an (Array Char) made by array-new holds 32-bit code points */
    W c = rt_p_array_new(0, mk_int(5), mk_char('a'));
    Arr *cx = AS(Arr, c);
    CHECK(HDR(c)->arity == ARR_U32 && cx->len == 5 && cx->cap == 5);
    for (int i = 0; i < 5; i++) CHECK(((uint32_t *)cx->buf)[i] == 'a');
    CHECK(rt_p_array_get(0, mk_int(4), c) == mk_char('a'));
    rt_p_array_set(0, mk_int(2), mk_char(0x10FFFF), c);
    CHECK(((uint32_t *)cx->buf)[2] == 0x10FFFF && ((uint32_t *)cx->buf)[1] == 'a');
    CHECK(rt_p_array_get(0, mk_int(2), c) == mk_char(0x10FFFF));
    rt_p_array_set(0, mk_int(0), mk_char(233), c);
    CHECK(rt_p_array_get(0, mk_int(0), c) == mk_char(233));
    /* push grows a packed Char array across 4, 8 and 64 elements, keeping every value */
    W ce = rt_p_array_new(0, mk_int(0), mk_char('x'));
    CHECK(HDR(ce)->arity == ARR_U32 && AS(Arr, ce)->len == 0 && AS(Arr, ce)->cap == 4);
    for (int i = 0; i < 65; i++) {
        uint32_t cp = i % 2 ? 0x10FFFF - (uint32_t)i : 'a' + (uint32_t)i;
        rt_p_array_push(0, mk_char(cp), ce);
        CHECK(AS(Arr, ce)->len == i + 1 && AS(Arr, ce)->cap >= i + 1);
        for (int j = 0; j <= i; j++)
            CHECK(rt_p_array_get(0, mk_int(j), ce) == mk_char(j % 2 ? 0x10FFFF - (uint32_t)j : 'a' + (uint32_t)j));
    }
    CHECK(AS(Arr, ce)->cap == 128);
    /* show, eq, compare and hash: indistinguishable from a word array of the same Chars */
    W wc = words_like(c);
    CHECK(HDR(wc)->arity == ARR_WORDS);
    CHECK(rt_p_eq(0, c, wc) == mk_bool(1) && rt_p_compare(0, c, wc) == mk_int(0) && rt_p_hash(0, c) == rt_p_hash(0, wc));
    W wsc = rt_p_show(0, wc);
    W sc = rt_p_show(0, c);
    CHECK(rt_p_eq(0, sc, wsc) == mk_bool(1));
    rt_dec(sc);
    rt_dec(wsc);
    W wce = words_like(ce);
    CHECK(rt_p_eq(0, ce, wce) == mk_bool(1) && rt_p_hash(0, ce) == rt_p_hash(0, wce));
    W nc = rt_p_array_new(0, mk_int(2), c);
    CHECK(HDR(nc)->arity == ARR_WORDS);
    mark_shared(nc);
    CHECK(HDR(nc)->shared && HDR(c)->shared);
    rt_dec(nc);
    rt_dec(c);
    rt_dec(wc);
    rt_dec(ce);
    rt_dec(wce);
    CHECK(live_total() == 0);

    /* out of bounds on a packed array faults as on a word array; rt_array_oob raises it */
    W o = rt_p_array_new(0, mk_int(8), mk_bool(1));
    if (!setjmp(ended)) { rt_p_array_get(0, mk_int(8), o); CHECK(!"get past the end"); }
    after_fault();
    CHECK(exit_code == 101);
    exit_code = 0;
    if (!setjmp(ended)) { rt_p_array_set(0, mk_int(-1), mk_bool(0), o); CHECK(!"set before the start"); }
    after_fault();
    CHECK(exit_code == 101 && AS(Arr, o)->buf && ((unsigned char *)AS(Arr, o)->buf)[0] == 0xFF);
    exit_code = 0;
    W oc = rt_p_array_new(0, mk_int(3), mk_char('q'));
    if (!setjmp(ended)) { rt_p_array_set(0, mk_int(3), mk_char('z'), oc); CHECK(!"set past the end of a Char array"); }
    after_fault();
    CHECK(exit_code == 101 && ((uint32_t *)AS(Arr, oc)->buf)[2] == 'q');
    exit_code = 0;
    rt_dec(oc);
    if (!setjmp(ended)) { rt_array_oob(0, 8, 8); CHECK(!"rt_array_oob returned"); }
    after_fault();
    CHECK(exit_code == 101);
    rt_dec(o);
    CHECK(live_total() == 0);
    printf("ok\n");
    return 0;
}
