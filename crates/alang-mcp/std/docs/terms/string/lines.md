## #1 2026-11-25T00:00:00Z @8408a8a6f6b0cae8f206bb76d6ab3a1b648353e77035008fa3db5276e7620f6f.0
Splits on \n and drops one trailing \r from each line (so \r\n files work). A final \n adds no empty line: (lines "a\n") is ("a"), (lines "") is Nil, (lines "\n") is (""). (lines (unlines xs)) is xs when no element contains \n or ends with \r.
