(namespace http.internal)
(def send-body : (forall (e)
                   (-> (Io e) ServerRequest (Send e) (! [div exn | e] Bool)))
  (fn (io req send)
    (match io
      ((Io _ write _ _ _)
        (match send
          ((SendNone) true)
          ((SendBytes b) (write b))
          ((SendChunked f) (send-pieces io req true f))
          ((SendRaw f) (let ((u (send-pieces io req false f))) false)))))))
