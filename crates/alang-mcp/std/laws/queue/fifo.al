(namespace queue)
(law fifo (fn (xs) (eq (drain-front (fold pushed-back queue-empty xs)) xs)))
