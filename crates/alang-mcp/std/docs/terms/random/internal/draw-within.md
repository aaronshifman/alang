## #1 2026-11-25T00:00:00Z @1b3632ce81fe355190cb7b15dbd8a05e4628ef8620b37a0b884156080fc66946.0
total: the stream's states are s + k*gamma for k < 2^63, all distinct (gamma is odd), and mix is a bijection, so within 2^63 draws every 63-bit value is drawn once; random-int calls it only with lo <= hi, so some draw is accepted.
