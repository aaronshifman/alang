## #1 2026-11-25T00:00:00Z @1e06e676b388d9668282e9597a0fdf08b8e94be9cb1e9d3038e550c07c24e0e5.0
(addr-show (NetAddr h p)) is "h:p", or "[h]:p" when h contains ':' (an IPv6 literal): (addr-show (NetAddr "::1" 80)) is "[::1]:80". It is the text the eval printer shows inside <conn …> and <listener …>.
