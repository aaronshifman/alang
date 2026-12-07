## #1 2026-11-25T00:00:00Z @ebaab891bf6545cd931882cec01f4009c7f764315f98263d6b9b9cafd2112d51.0
`(fmt-pad-left width s)`: s right-aligned, padded with spaces on the left to width. Width counts Unicode scalar values, not bytes and not display columns: (fmt-pad-left 3 "é") is "  é". A string already at least width long is returned unchanged. std.string's pad-left pads with any char.
