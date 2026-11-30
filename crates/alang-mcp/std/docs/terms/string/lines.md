## #1 2026-11-25T00:00:00Z @7109fcd10dd357dda32727a088a57b03d1ad2c59281aa26821abfe961bc13e8b.0
Splits on \n and drops one trailing \r from each line (so \r\n files work). A final \n adds no empty line: (lines "a\n") is ("a"), (lines "") is Nil, (lines "\n") is (""). (lines (unlines xs)) is xs when no element contains \n or ends with \r.
