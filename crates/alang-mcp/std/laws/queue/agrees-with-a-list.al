(namespace queue)
(law agrees-with-a-list (fn (xs ops) (run-ops ops (queue-from-list xs) xs)))
