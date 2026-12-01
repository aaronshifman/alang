## #1 2026-11-25T00:00:00Z @a9e6a916718ae1e0b828aa4631a2ca2142ff5773a493132f933ed901817b1aeb.0
(internal.plan stopping req resp) is how the server writes resp to req (plan A12): its head, its body (internal.Send) and whether the connection stays open (internal.keep?). Chunks bodies (SendChunked, SendRaw) are decided here; they are not sent yet (the connection closes after their head).
