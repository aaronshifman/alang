## #1 2026-11-25T00:00:00Z @6688a5374dffa485ba11a55624ab9684d604711167ae0908a3ebd26d226b8352.0
`(fmt-pad-right width s)`: s left-aligned, padded with spaces on the right to width. Width counts Unicode scalar values, not bytes and not display columns: (fmt-pad-right 3 "é") is "é  ". A string already at least width long is returned unchanged. std.string's pad-right pads with any char.
