## #1 2026-11-25T00:00:00Z @490b108316a8f5d5fc3f989cf349168e7df6b14b3c1967675ccc89b648901641.0
Splits on \n and drops one trailing \r from each line (so \r\n files work). A final \n adds no empty line: (lines "a\n") is ("a"), (lines "") is Nil, (lines "\n") is (""). (lines (unlines xs)) is xs when no element contains \n or ends with \r.
