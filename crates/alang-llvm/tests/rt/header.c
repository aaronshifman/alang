#include "runtime.c"

#define CHECK(c) do { if (!(c)) { fprintf(stderr, "%s:%d: %s\n", __FILE__, __LINE__, #c); return 1; } } while (0)

static W ctor2(W a, W b) { W o = rt_alloc_ctor(0, 1, 2); rt_init_field(o, 0, a); rt_init_field(o, 1, b); return o; }

int main(void) {
    thr_register();
    CHECK(sizeof(Hdr) == 8);
    CHECK(T_MUTEX < 0x4000);
    /* the mutable bit is fixed at allocation, from the children */
    W s = mk_str(0, "x", 1);
    W r = rt_p_ref_new(0, mk_int(1));
    W pure = ctor2(s, mk_int(2));
    W deep = ctor2(pure, r);
    CHECK(!HDR(s)->mut && HDR(r)->mut && !HDR(pure)->mut && HDR(deep)->mut);
    W clo = rt_alloc_closure(0, NULL, 1);
    rt_init_capture(clo, 0, deep);
    CHECK(HDR(clo)->mut);
    /* marking is transitive and stops at shared objects */
    rt_inc(pure);
    W outer = ctor2(pure, mk_int(3));
    mark_shared(outer);
    CHECK(HDR(outer)->shared && HDR(pure)->shared && HDR(s)->shared);
    CHECK(!HDR(r)->shared);
    /* shared counts go up and down atomically, saturation still makes objects immortal */
    rt_inc(outer);
    CHECK(HDR(outer)->rc == 2);
    rt_dec(outer);
    CHECK(HDR(outer)->rc == 1);
    HDR(s)->rc = UINT32_MAX;
    rt_dec(s);
    CHECK(HDR(s)->rc == UINT32_MAX);
    HDR(s)->rc = 2;
    rt_dec(outer);
    rt_dec(clo);
    rt_dec(s);
    CHECK(live_total() == 0);
    /* concurrency objects show as the interpreter shows them; hashing one is internal */
    const char *names[] = {"<task>", "<scope>", "<chan>", "<mutex>"};
    uint16_t tags[] = {T_TASK, T_SCOPE, T_CHAN, T_MUTEX};
    for (int i = 0; i < 4; i++) {
        W o = new_shared(0, tags[i], tags[i] == T_CHAN ? sizeof(ChanO) : tags[i] == T_MUTEX ? sizeof(MutexO) : tags[i] == T_SCOPE ? sizeof(ScopeO) : sizeof(TaskO));
        if (tags[i] == T_MUTEX) AS(MutexO, o)->v = UNIT; /* a mutex always holds a value */
        W shown = rt_p_show(0, o);
        CHECK(AS(Str, shown)->len == (int64_t)strlen(names[i]) && !memcmp(AS(Str, shown)->b, names[i], strlen(names[i])));
        rt_dec(shown);
        rt_dec(o);
    }
    /* a channel frees the values left in its ring, which has wrapped around and grown */
    W c = new_shared(0, T_CHAN, sizeof(ChanO));
    ChanO *ch = AS(ChanO, c);
    for (int i = 0; i < 4; i++) {
        if (ch->len == ch->bcap) chan_grow(0, ch);
        ch->buf[(ch->head + ch->len++) % ch->bcap] = mk_str(0, "v", 1);
    }
    rt_dec(ch->buf[ch->head]);
    ch->head = 1;
    ch->len--;
    for (int i = 0; i < 2; i++) { /* the first wraps to slot 0, the second grows and unrolls */
        if (ch->len == ch->bcap) chan_grow(0, ch);
        ch->buf[(ch->head + ch->len++) % ch->bcap] = mk_str(0, "w", 1);
    }
    CHECK(ch->len == 5 && ch->bcap == 8 && ch->head == 0);
    rt_dec(c);
    CHECK(live_total() == 0);
    printf("ok\n");
    return 0;
}
