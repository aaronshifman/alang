(namespace http.internal)
(def feed-until
  (fn (pr chunks p)
    (fold (fn (s c) (match s ((ReqNeedMore q) (pr c q)) (_ s)))
      (ReqNeedMore p)
      chunks)))
