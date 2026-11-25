## #1 2026-11-25T00:00:00Z @94173566334ef7e8975e64c16beb039e349c30c246896aff373c9a458d51d9bf.0
Splits on \n and drops one trailing \r from each line (so \r\n files work). A final \n adds no empty line: (lines "a\n") is ("a"), (lines "") is Nil, (lines "\n") is (""). (lines (unlines xs)) is xs when no element contains \n or ends with \r.
