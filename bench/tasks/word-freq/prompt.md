Define `wf.counts : (-> String (Map String Int))` (the `Map` from the standard library's map module) that counts how often each word occurs in a text.

- Words are separated by one or more spaces; there are no empty words.
- Counting ignores case: "The" and "the" are the same word, and the map's keys are lowercase.
- A word that does not occur has no key, so the empty text gives an empty map.

For example, `(wf.counts "The cat saw the  dog")` maps "the" to 2 and "cat", "saw" and "dog" to 1.
