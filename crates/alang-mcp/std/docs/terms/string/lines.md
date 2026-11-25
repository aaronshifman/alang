## #1 2026-11-25T00:00:00Z @6c2ec1664563c07fd6bee65a8ca879bb02defde9867617508b0a1d4ef91213c9.0
Splits on \n and drops one trailing \r from each line (so \r\n files work). A final \n adds no empty line: (lines "a\n") is ("a"), (lines "") is Nil, (lines "\n") is (""). (lines (unlines xs)) is xs when no element contains \n or ends with \r.
