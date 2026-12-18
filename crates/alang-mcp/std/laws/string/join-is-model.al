(namespace string)
(law join-is-model
  (fn (sep parts) (eq (join sep parts) (join-model sep parts))))
