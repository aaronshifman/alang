In namespace `st`, define three string helpers:

- `st.capitalize-words : (-> String String)`: upper-cases the first character of every word, where words are separated by spaces; everything else, spacing included, stays as it is. `(st.capitalize-words "hello  big world")` is `"Hello  Big World"`.
- `st.palindrome? : (-> String Bool)`: whether the text reads the same backwards, ignoring upper/lower case and spaces. `(st.palindrome? "Never odd or even")` is `true`.
- `st.rle : (-> String String)`: run-length encoding. Each run of the same character becomes the character followed by the run's length in decimal: `(st.rle "aaab")` is `"a3b1"`. Case matters ("a" and "A" are different characters), spaces are characters like any other, and the empty string encodes to `""`.
