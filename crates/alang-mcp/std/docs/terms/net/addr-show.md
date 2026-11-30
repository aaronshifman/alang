## #1 2026-11-25T00:00:00Z @5322e3327c038d4e5dc09f373b3274e5a21e529c38a419d6df8331875301cb4c.0
(addr-show (NetAddr h p)) is "h:p", or "[h]:p" when h contains ':' (an IPv6 literal): (addr-show (NetAddr "::1" 80)) is "[::1]:80". It is the text the eval printer shows inside <conn …> and <listener …>.
