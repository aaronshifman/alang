(namespace app)
(use std.list)
(def total-label : (-> (List Int) String)
  (fn (amounts) (lib.money.format (lib.money.Cents (fold + 0 amounts)))))
