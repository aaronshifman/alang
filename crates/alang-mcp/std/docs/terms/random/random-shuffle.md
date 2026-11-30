## #1 2026-11-25T00:00:00Z @f03cb63b2dfa2aba7b79ce56e72f7e044d5f1813ba174401ebf7bf07fad756f3.0
(random-shuffle xs g): a uniformly random permutation of xs and the next Gen. Each element gets a raw draw as its key and xs is stably sorted by key; a stream's draws never repeat within 2^63, so the keys are distinct and every order is equally likely. O(n log n), one draw per element.
