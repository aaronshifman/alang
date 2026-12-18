(namespace json.internal)
(spec key-seg : (-> String (! [exn] String))
  (prop examples
    (fn ()
      (eq
        (map key-seg
          (Cons "a"
            (Cons "_x$1"
              (Cons "a.b" (Cons "" (Cons "q\"\n" (Cons "1" (Nil))))))))
        (Cons ".a"
          (Cons "._x$1"
            (Cons "[\"a.b\"]"
              (Cons "[\"\"]"
                (Cons "[\"q\\\"\\n\"]" (Cons "[\"1\"]" (Nil))))))))))
  (prop shape
    (fn (k)
      (eq (key-seg k)
        (if (ident? k)
          (string-append "." k)
          (string-append "[" (string-append (quote-model k) "]")))))))
