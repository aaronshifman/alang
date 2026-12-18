(namespace http.internal)
(def text-type
  (fn (t)
    (Cons (Pair "Content-Type" (string-append t "; charset=utf-8")) (Nil))))
