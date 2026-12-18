(namespace heap.internal)
(spec same-order : (forall (a) (-> (HeapOrder a) (HeapOrder a) (! [] Bool)))
  (prop examples
    (fn ()
      (let ((c (the (HeapOrder Int) (ByCompare)))
            (f (the (HeapOrder Int) (ByFn by-compare))))
        (if (same-order c c)
          (if (same-order c f)
            false
            (if (same-order f c) false (not (same-order f f))))
          false)))))
