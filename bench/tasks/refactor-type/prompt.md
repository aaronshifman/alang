In namespace `pt`, `pt.Point` is a 2-D point with `Int` coordinates, built as `(pt.Point x y)`. Three definitions use it:

- `pt.dist2 : (-> pt.Point pt.Point Int)`: the squared distance between two points,
- `pt.translate : (-> pt.Point pt.Point pt.Point)`: `(pt.translate d p)` moves `p` by the offset `d`,
- `pt.origin : pt.Point`: the origin.

Make points 3-D: add a third `Int` coordinate `z`, so a point is `(pt.Point x y z)`. Keep the three definitions' names, types and meaning, now in 3-D.
