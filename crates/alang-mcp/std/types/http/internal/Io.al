(namespace http.internal)
(data (Io e) (Io (-> Bool (! [div exn | e] Read)) (-> Bytes (! [div exn | e] Bool)) (-> Bool (! [div exn | e] Bool)) (-> String (! [div exn | e] Unit)) (-> Unit (! [div exn | e] Unit))))
