In namespace `io`, define three file helpers. Paths are relative to the working directory, and every helper returns the `Result` of the file operations (an `IoError` from reading or writing is passed through as `(Err e)`).

- `io.save-lines : (-> (List String) String (Result Unit IoError))`: `(io.save-lines lines path)` writes the strings to the file at `path`, each followed by a newline (`"\n"`); no lines gives an empty file.
- `io.load-lines : (-> String (Result (List String) IoError))`: reads the file back as its list of lines, so loading what `io.save-lines` wrote gives the same list (empty strings included). A last line without a final newline still counts; an empty file is the empty list.
- `io.number-lines : (-> String String (Result Unit IoError))`: `(io.number-lines from to)` reads the lines of `from` and writes them to `to` (in the `io.save-lines` format), each prefixed by its 1-based line number, a colon and a space: `"1: first"`, `"2: second"`, ….
