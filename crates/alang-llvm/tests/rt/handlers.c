/* Handlers' C side (V7, H34), driven by hand rather than through the emitted dispatch: the OS
 * main thread stands for a task's own fiber, under a worker made up for it, and closures are C
 * functions (alang_apply below). Checks that a body fiber returns to the handler's side; that a
 * perform switches back with its message and a resume switches in again; that a forced unwind of
 * a body fiber stops at its own catch, not the task's; that a drop of a two-handler chain unwinds
 * both body fibers, innermost first; and that body stacks are reused from the worker's cache. */
#define ALANG_OWN_FIBER_MAIN
#define ALANG_OWN_APPLY
#include "runtime.c"

void fiber_main(void *arg) { (void)arg; abort(); } /* no task fiber is started here */

/* A closure's function is a C function of the closure and its argument, consuming both. */
typedef W (*CFn)(W clo, W arg);
W alang_apply(W c, W a) { return ((CFn)AS(Clo, c)->fn)(c, a); }
W alang_apply_at(int32_t fid, W c, W a) {
    (void)fid;
    return alang_apply(c, a);
}
static W mk_fn(CFn f) { return rt_alloc_closure(-1, (void *)f, 0); }

#define CHECK(c)                                                         \
    do {                                                                 \
        if (!(c)) {                                                      \
            fprintf(stderr, "%s:%d: check failed: %s\n", __FILE__, __LINE__, #c); \
            exit(1);                                                     \
        }                                                                \
    } while (0)

static Worker wk;
static Task tk;
static Fiber *caught[4];
static int ncaught;
static void test_caught(Fiber *f, _Unwind_Action actions, struct _Unwind_Context *ctx) {
    (void)actions;
    (void)ctx;
    CHECK(f != &tk.main); /* only body fibers unwind here */
    caught[ncaught++] = f;
}

static W unused(W clo, W a) {
    (void)clo;
    (void)a;
    abort();
}
static W one_clause[1];
static W *clauses1(void) {
    one_clause[0] = mk_fn(unused);
    return one_clause;
}

/* 1: the body's value goes to the side. */
static W body_ret(W clo, W a) {
    rt_dec(clo);
    CHECK(a == UNIT);
    CHECK(tk.fib != &tk.main && tk.handlers && tk.fib == &tk.handlers->body);
    return mk_int(7);
}

/* 2: a perform with one argument; the resumption's value comes back. */
static W body_perf(W clo, W a) {
    rt_dec(clo);
    (void)a;
    W args[1] = { mk_int(5) };
    W r = rt_perform(1, 0, 0, 1, args);
    CHECK(tk.fib == &tk.handlers->body); /* attached again */
    return mk_int(int_of(r) + 1);
}
static W clause_arg(W clo, W a) {
    rt_dec(clo);
    CHECK(a == mk_int(5));
    return mk_fn(unused); /* the clause's last lambda, waiting for the resumption */
}

/* 3: a fault in a body. */
static int cleaned;
static void count_cleanup(int *p) { cleaned += *p; }
static W body_fault(W clo, W a) {
    rt_dec(clo);
    (void)a;
    int g __attribute__((cleanup(count_cleanup))) = 1;
    rt_fault(2, "eval.panic", "in a body");
}

/* 4: an outer body (effect 0) runs an inner handle (effect 1) whose body performs effect 0. */
static int order[2], norder;
static void mark(int *p) { order[norder++] = *p; }
static Handler *inner_h;
static W body_inner(W clo, W a) {
    rt_dec(clo);
    (void)a;
    int g __attribute__((cleanup(mark))) = 1;
    inner_h = tk.handlers; /* its own handler: rt_handle_enter returns only at the drop */
    W v = rt_perform(3, 0, 0, 0, NULL); /* past the inner handler, to the outer */
    (void)v;
    abort(); /* dropped, never resumed */
}
static W body_outer(W clo, W a) {
    rt_dec(clo);
    (void)a;
    int g __attribute__((cleanup(mark))) = 2;
    Handler *h = rt_handle_enter(4, 1, mk_fn(body_inner), clauses1(), 1, 0);
    CHECK(h == inner_h);
    /* What the emitted dispatch does: only the drop switches back here. */
    CHECK(rt_status(h) == H_DROPPED);
    rt_unwound(h); /* frees it, and goes on dropping this fiber */
}

int main(void) {
    thr_register();
    thr()->worker = &wk;
    wk.cur = &tk;
    tk.fib = &tk.main;
    atomic_init(&tk.refs, 1);
    on_caught = test_caught;

    /* 1 */
    Handler *h = rt_handle_enter(0, 0, mk_fn(body_ret), clauses1(), 1, 0);
    CHECK(rt_status(h) == H_RETURN);
    CHECK(tk.handlers == NULL && tk.fib == &tk.main);
    Stack *s1 = h->body.stack;
    CHECK(rt_take_ret(h) == 0);
    CHECK(rt_take_return(h) == mk_int(7));
    CHECK(wk.nbody == 1 && wk.body_stacks == s1);

    /* 2, and 5: the cached stack is reused */
    W cl[1] = { mk_fn(clause_arg) };
    h = rt_handle_enter(0, 0, mk_fn(body_perf), cl, 1, 0);
    CHECK(h->body.stack == s1 && wk.nbody == 0);
    CHECK(rt_status(h) == H_PERFORM && h->index == 0 && h->nargs == 1 && h->args[0] == mk_int(5));
    CHECK(tk.handlers == NULL && tk.fib == &tk.main); /* detached */
    W k = rt_take_k(h);
    CHECK(IS_PTR(k) && HDR(k)->tag == T_CONT && HDR(k)->mut);
    CHECK(AS(ContO, k)->outer == h && AS(ContO, k)->inner == h && AS(ContO, k)->owner == &tk);
    W c = rt_take_clause(h);
    CHECK(IS_PTR(c) && AS(Clo, c)->fn == (void *)unused);
    rt_dec(c);
    Handler *h2 = rt_resume_enter(k, mk_int(10));
    CHECK(h2 == h && rt_status(h) == H_RETURN);
    CHECK(rt_take_ret(h) == 0 && rt_take_return(h) == mk_int(11));
    CHECK(tk.handlers == NULL && tk.fib == &tk.main);

    /* 3 */
    h = rt_handle_enter(0, 0, mk_fn(body_fault), clauses1(), 1, 0);
    CHECK(rt_status(h) == H_UNWOUND);
    CHECK(ncaught == 1 && caught[0] == &h->body && cleaned == 1);
    CHECK(tk.unw == UNW_FAULT && !strcmp(tk.fault->code, "eval.panic"));
    CHECK(tk.handlers == NULL && tk.fib == &tk.main);
    handler_free(h); /* rt_unwound would go on unwinding the task's fiber */
    fault_free(tk.fault);
    tk.fault = NULL;
    tk.unw = UNW_NONE;

    /* 4 */
    ncaught = 0;
    Handler *ho = rt_handle_enter(0, 0, mk_fn(body_outer), clauses1(), 1, 0);
    CHECK(rt_status(ho) == H_PERFORM);
    k = rt_take_k(ho);
    CHECK(AS(ContO, k)->outer == ho && AS(ContO, k)->inner == inner_h && inner_h->parent == ho);
    Fiber *fi = &inner_h->body, *fo = &ho->body;
    rt_dec(rt_take_clause(ho));
    rt_dec(k); /* queued, not run */
    CHECK(norder == 0 && tk.drops != NULL);
    CHECK(run_drops(&tk) == 0);
    CHECK(norder == 2 && order[0] == 1 && order[1] == 2); /* the inner body first */
    CHECK(ncaught == 2 && caught[0] == fi && caught[1] == fo);
    CHECK(tk.drops == NULL && tk.handlers == NULL && tk.fib == &tk.main && tk.unw == UNW_NONE);

    CHECK(live_total() == 0);
    printf("ok\n");
    return 0;
}
