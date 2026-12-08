## #1 2026-11-25T00:00:00Z @bdd214fd63f50e1e6ca21f2348059615be9444821c6da5f206d93a808916afe4.0
total: every call that recurses moves start forward: to the end of a match that ends past start, or one scalar past start after an empty match there; and the scan stops once no match is left, which is so once start passes the end of the finite string (find-at finds nothing there).
