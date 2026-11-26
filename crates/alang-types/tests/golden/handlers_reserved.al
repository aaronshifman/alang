; `effect` and `handle` are keywords (V7). A definition named by a keyword has no
; name to report, so its path is the form index. Migrating an image that uses them as
; names fails with parse.reserved_word.
;!! parse.reserved_word form[0]
(def handle 1)
;!! parse.reserved_word f/body/param[0]
(def f (fn (effect) effect))
