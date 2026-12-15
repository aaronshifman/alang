The `calc` namespace is an unfinished calculator: `calc.apply-op` and `calc.run` still have holes. Finish the holes in `calc` (keep every name and type):

- `(calc.apply-op op a b)` is `(Some r)` where `r` is `a + b`, `a - b`, `a * b` or `a / b` (integer division, rounded toward zero) for `(calc.Add)`, `(calc.Sub)`, `(calc.Mul)` and `(calc.Div)`; dividing by zero gives `(None)`.
- `(calc.run start steps)` starts from `start` and applies each `(Pair op x)` step in order, the running value being the left operand: `(calc.apply-op op acc x)`. It is `(None)` as soon as a step gives `(None)`, otherwise `(Some result)`.
