(namespace http.internal)
(def head-done? : (-> ReqParser (! [] Bool))
  (fn (p) (match p ((ReqParser _ _ _ (ReqBody _ _ _ _)) true) (_ false))))
