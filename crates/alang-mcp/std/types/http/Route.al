(namespace http)
(data (Route e)
  (HttpRoute String
    (List Seg)
    (-> ServerRequest (! [div exn | e] (ServerResponse e)))))
