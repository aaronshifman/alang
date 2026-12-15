In namespace `stats`, `(stats.report xs)` describes a list of numbers, e.g. `(stats.report (Cons 3 (Cons -5 (Cons 5 (Nil)))))` is `"2 positive, mean 4"` (the mean is of the positive numbers, rounded toward zero).

But `(stats.report (Cons -1 (Cons -2 (Nil))))` crashes. Find out why (the debugger can help) and fix it: when there are no positive numbers, `stats.mean-of-positives : (-> (List Int) Int)` must return 0, so that report gives `"0 positive, mean 0"`. Keep every name and type, and keep the behaviour for lists that do have positive numbers.

The fixed behaviour is what is judged.
