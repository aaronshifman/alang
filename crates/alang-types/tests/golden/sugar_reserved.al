; Y1's words are keywords; a definition named by one is reported at its form index.
;!! parse.reserved_word form[0]
(def do 1)
;!! parse.reserved_word f/body/param[0]
(def f (fn (cond) 1))
;!! parse.reserved_word g/body/bind[0]
(def g (let ((else 1)) 2))
