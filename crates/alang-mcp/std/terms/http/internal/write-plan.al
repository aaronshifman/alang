(namespace http.internal)
(def write-plan : (forall (e)
                    (-> (Io e) ServerRequest (Plan e) (! [div exn | e] Bool)))
  (fn (io req p)
    (match io
      ((Io _ write _ _ _)
        (match p
          ((Plan head send keep)
            (if (write head)
              (if (send-body io req send) keep false)
              false)))))))
