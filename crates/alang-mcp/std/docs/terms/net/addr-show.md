## #1 2026-11-25T00:00:00Z @7c1cc1e8fb5a7a6805285eab91bca04ee52afa4d18eea81581fc275d0bf197fa.0
(addr-show (NetAddr h p)) is "h:p", or "[h]:p" when h contains ':' (an IPv6 literal): (addr-show (NetAddr "::1" 80)) is "[::1]:80". It is the text the eval printer shows inside <conn …> and <listener …>.
