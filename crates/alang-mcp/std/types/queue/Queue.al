(namespace queue)
(data (Queue a) (opaque) (generate-via queue-from-list) (canonical-via queue-to-list)
  (QueueOf Int (List a) Int (List a)))
