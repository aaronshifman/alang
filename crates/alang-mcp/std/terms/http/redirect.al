(namespace http)
(def redirect : (forall (e) (-> Int String (! [exn] (ServerResponse e))))
  (fn (code location)
    (if (any (fn (x) (eq x code)) redirects)
      (if (clean-value? location)
        (SrvResponse code
          (Cons (Pair "Location" location) (Nil))
          (BodyFull #x""))
        (panic "redirect: the location holds a control byte"))
      (panic
        (string-append "redirect: not a redirect status: " (from-int code))))))
