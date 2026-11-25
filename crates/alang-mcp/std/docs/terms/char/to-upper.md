## #1 2026-11-25T00:00:00Z @f34ae8b1003d775ba81b01c13a1fde53f4bd88b7d71ecbcddb70b40a4d5a2954.0
ASCII only: a-z become A-Z; every other character, including non-ASCII letters like é, is returned unchanged. Its row has exn only because it uses int->char; it never fails.
