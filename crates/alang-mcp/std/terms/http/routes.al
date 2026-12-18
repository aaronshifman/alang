(namespace http)
(def routes : (forall (e) (-> (List (Route e)) (! [] (Router e))))
  (fn (rs) (HttpRouter rs)))
