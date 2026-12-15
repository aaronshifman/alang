(eq (shop.total (Nil)) 0)
(eq (shop.total (Cons (Pair "apple" 2) (Cons (Pair "bread" 1) (Nil)))) 11)
(eq (shop.total (Cons (Pair "milk" 3) (Cons (Pair "apple" 0) (Cons (Pair "milk" 1) (Nil))))) 16)
(eq (shop.total (Cons (Pair "caviar" 9) (Cons (Pair "bread" 2) (Nil)))) 10)
; price is unchanged
(eq (shop.price "milk" 3) 12)
