## #1 2026-11-25T00:00:00Z @9c01ecbf9ea9fdfb4f60ca3e712b68008efc2cff643cfa7ec1005761399dac7a.0
(addr-show (NetAddr h p)) is "h:p", or "[h]:p" when h contains ':' (an IPv6 literal): (addr-show (NetAddr "::1" 80)) is "[::1]:80". It is the text the eval printer shows inside <conn …> and <listener …>.
