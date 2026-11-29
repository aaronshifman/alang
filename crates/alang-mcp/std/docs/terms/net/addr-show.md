## #1 2026-11-25T00:00:00Z @0010a6fe2fb5ca4791ca5b22ba1b6e022682d25437a4bfd55c946453b8b27ede.0
(addr-show (NetAddr h p)) is "h:p", or "[h]:p" when h contains ':' (an IPv6 literal): (addr-show (NetAddr "::1" 80)) is "[::1]:80". It is the text the eval printer shows inside <conn …> and <listener …>.
