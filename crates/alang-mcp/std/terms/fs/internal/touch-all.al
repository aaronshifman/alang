(namespace fs.internal)
(def touch-all (fn (ps) (fold (fn (_ p) (fs-write "" p)) (Ok unit) ps)))
