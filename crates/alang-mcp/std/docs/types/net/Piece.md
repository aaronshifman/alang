## #1 2026-11-25T00:00:00Z @301226f9ee59fdd742e7595fcc6ba85e8c52c32243ea829a06540997dddd1860.0
What reader-line-max and reader-until-max give: (NetGot b), the piece; (NetEof), EOF came before the piece was complete (the bytes stay buffered: reader-rest takes them); (NetTooLong), the piece is longer than the limit.
