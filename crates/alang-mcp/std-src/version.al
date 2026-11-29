; The std library's version; equals `version` in std/lib.toml (the gate checks).
(namespace std)
(spec version : String
  (prop is-the-manifest-version (fn () (eq version "0.4.0"))))
(def version "0.4.0")
