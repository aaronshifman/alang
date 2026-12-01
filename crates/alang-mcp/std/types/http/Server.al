(namespace http)
(data (Server e) (HttpServer ServerOpts (-> ServerRequest (! [div exn | e] (ServerResponse e))) Listener (Mutex ConnState) (Chan Unit) (Chan Unit)))
