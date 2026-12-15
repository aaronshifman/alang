In namespace `gen`, build generators with an effect handler:

- an effect `gen.Gen` with one type parameter and one operation `gen.emit : (-> a Unit)`, which hands a value to whoever runs the generator (a generator is a zero-argument function that calls `gen.emit`);
- `gen.take-gen`: `(gen.take-gen n g)` runs the generator `g` under a handler and returns a `List` of the first `n` values it emits, in order (fewer if `g` returns first; the empty list when `n` is 0 or less). It must stop `g` after `n` values, since generators may run forever;
- `gen.nats`: a generator that emits 0, 1, 2, 3, … forever;
- `gen.first-n-squares : (-> Int (List Int))`: the squares of the first `n` natural numbers, 0 first, using `gen.take-gen` and `gen.nats`.
