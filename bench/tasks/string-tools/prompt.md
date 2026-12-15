In namespace `st`, define three string helpers:

- `st.capitalize-words : (-> String String)`: upper-cases the first character of every word, where words are separated by spaces; everything else, spacing included, stays as it is. `(st.capitalize-words "hello  big world")` is `"Hello  Big World"`.
- `st.palindrome? : (-> String Bool)`: whether the text reads the same backwards, ignoring upper/lower case and spaces. `(st.palindrome? "Never odd or even")` is `true`.
- `st.join-with : (-> String (List String) String)`: `(st.join-with sep parts)` joins the parts with `sep` between neighbours. `(st.join-with ", " parts)` for the parts "a", "b", "c" is `"a, b, c"`.
