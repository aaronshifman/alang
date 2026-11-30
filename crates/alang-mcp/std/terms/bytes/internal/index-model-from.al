(namespace bytes.internal)
(def index-model-from : (-> Bytes Bytes Int (! [exn] (Option Int))) (fn (n h i) (if (< (bytes-length h) i) (None) (match (index-model n (bytes-slice i (bytes-length h) h)) ((Some j) (Some (+ i j))) ((None) (None))))))
