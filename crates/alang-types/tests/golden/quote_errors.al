; Stage errors.
(def two (quote 2))
;!! type.stage_mismatch bad1/body/fn-body/quoted
(def bad1 (fn (x) (quote x)))
;!! type.splice_outside_quote bad2/body/arg[1]
(def bad2 (+ 1 (splice two)))
;!! type.mismatch bad3/body/spliced
(def bad3 (splice 1))
