(namespace regex.internal)
(def class-char : (-> Int (! [exn] String)) (fn (c) (if (if (punct? c) true (< c 32)) (string-append "\\x{" (string-append (hex c) "}")) (text-of c))))
