The directory `./mylib` holds an alang library bundle, a small money library. Install it into the codebase under its default mount, so its names live under `lib.money` (it has `lib.money.Cents`, money as a whole number of cents, and `lib.money.format`).

Then define `app.total-label : (-> (List Int) String)`: `(app.total-label amounts)` adds up a list of amounts in cents and returns the total formatted by the library's `lib.money.format`.
