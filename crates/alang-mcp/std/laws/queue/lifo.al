(namespace queue)
(law lifo
  (fn (xs) (eq (drain-back (fold pushed-back queue-empty xs)) (reverse xs))))
