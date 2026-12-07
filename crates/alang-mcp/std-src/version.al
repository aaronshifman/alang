; The std library's version; equals `version` in std/lib.toml (the gate checks).
(namespace std)
(spec version : String
  (prop is-the-manifest-version (fn () (eq version "0.11.0"))))
(def version : String "0.11.0")
