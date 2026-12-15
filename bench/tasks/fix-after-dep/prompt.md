The `shop` namespace has `shop.price`, which gives an item's price, and `shop.total`, which adds up the prices of a shopping list.

We just changed `shop.price` so it also takes a quantity: `(shop.price item qty)` is the price of `qty` of `item`. Now `shop.total` is broken.

Make `shop.total` work again with type `(-> (List (Pair String Int)) Int)`: `(shop.total items)` takes a list of `(Pair name qty)` items and returns the sum of their prices. Leave `shop.price` as it is.
