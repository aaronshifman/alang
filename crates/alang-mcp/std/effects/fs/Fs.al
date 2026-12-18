(namespace fs)
(effect Fs
  (fs-read : (-> String (Result String IoError)))
  (fs-read-bytes : (-> String (Result Bytes IoError)))
  (fs-write : (-> String String (Result Unit IoError)))
  (fs-write-bytes : (-> Bytes String (Result Unit IoError)))
  (fs-append : (-> String String (Result Unit IoError)))
  (fs-list : (-> String (Result (List String) IoError)))
  (fs-info : (-> String (Result FileInfo IoError))))
