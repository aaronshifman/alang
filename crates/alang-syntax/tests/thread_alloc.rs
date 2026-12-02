// A `->>`'s input is converted in place, not copied: nesting `->>`s around a large value must
// not copy it once per level. This binary holds one test, so the counting allocator below sees
// only its own allocations.

use std::alloc::{GlobalAlloc, Layout, System};
use std::sync::atomic::{AtomicUsize, Ordering};

use alang_syntax::*;

struct Counting;

static ALLOCATED: AtomicUsize = AtomicUsize::new(0);

// SAFETY: defers to `System`, only counting the bytes it is asked for.
unsafe impl GlobalAlloc for Counting {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        ALLOCATED.fetch_add(layout.size(), Ordering::Relaxed);
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        unsafe { System.dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        ALLOCATED.fetch_add(new_size, Ordering::Relaxed);
        unsafe { System.realloc(ptr, layout, new_size) }
    }
}

#[global_allocator]
static GLOBAL: Counting = Counting;

/// `(->> (->> … (->> s f) … f) f)`, `levels` deep.
fn nest(s: &str, levels: usize) -> Sexpr {
    let sym = |n: &str| Sexpr::Symbol(n.into());
    let mut e = Sexpr::Str(s.to_string());
    for _ in 0..levels {
        e = Sexpr::List(vec![sym("->>"), e, sym("f")]);
    }
    e
}

/// Bytes allocated while converting `e`.
fn conversion_cost(e: &Sexpr) -> usize {
    let before = ALLOCATED.load(Ordering::Relaxed);
    let out = expr_from(e, &AstPath::root("e"));
    let after = ALLOCATED.load(Ordering::Relaxed);
    assert!(out.is_ok(), "{:?}", out.err());
    after - before
}

#[test]
fn nested_thread_last_does_not_copy_its_input_per_level() {
    // Debug-build converter frames are large; 900 levels needs more than the default stack.
    std::thread::Builder::new()
        .stack_size(32 << 20)
        .spawn(|| {
            const BIG: usize = 256 << 10;
            const LEVELS: usize = 900;
            let small = conversion_cost(&nest("", LEVELS));
            let large = conversion_cost(&nest(&"a".repeat(BIG), LEVELS));
            // The literal is copied once, into the `Expr`. A copy per level would be
            // LEVELS * BIG, about 230 MB.
            let extra = large.saturating_sub(small);
            assert!(
                extra < 4 * BIG,
                "converting the large literal allocated {extra} bytes more than the empty one"
            );
        })
        .unwrap()
        .join()
        .unwrap();
}
