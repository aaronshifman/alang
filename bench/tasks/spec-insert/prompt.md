Namespace `srt` has an insertion sort: `srt.insert : (-> Int (List Int) (List Int))` puts a number into an already sorted list, and `srt.isort : (-> (List Int) (List Int))` sorts a list with it. Someone reported it gives wrong answers on some inputs.

Write a spec for `srt.isort` saying its output is in ascending order and has exactly the same elements as its input (same counts too), and check it to find the bug. Then fix the bug, keeping both names and types. The fix is what gets judged: `srt.isort` and `srt.insert` must sort correctly.
