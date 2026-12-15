In namespace `geo`, define a data type `geo.Shape` with three constructors, all with `Int` fields:

- `geo.Circle` with a radius,
- `geo.Rect` with a width and a height (in that order),
- `geo.Square` with a side length.

Then define `geo.area : (-> geo.Shape Int)` and `geo.perimeter : (-> geo.Shape Int)`. Use 3 for pi, so a circle of radius r has area 3·r·r and perimeter 2·3·r.
