(namespace http)
(def router-wrap : (forall (e)
                     (->
                       (->
                         (-> ServerRequest (! [div exn | e] (ServerResponse e)))
                         (! []
                           (-> ServerRequest
                             (! [div exn | e] (ServerResponse e)))))
                       (Router e)
                       (! [] (Router e))))
  (fn (mw r)
    (match r
      ((HttpRouter rs)
        (HttpRouter
          (map
            (fn (rt)
              (match rt ((HttpRoute m segs h) (HttpRoute m segs (mw h)))))
            rs))))))
