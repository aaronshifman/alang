Namespace `srt` has an insertion sort: `srt.insert : (-> Int (List Int) (List Int))` puts a number into an already sorted list, and `srt.isort : (-> (List Int) (List Int))` sorts a list with it. Someone reported it gives wrong answers on some inputs.

Write a spec for `srt.isort` saying its output is in ascending order and has exactly the same elements as its input (same counts too). Use checking to find the bug, then fix it. Keep both names and types.
