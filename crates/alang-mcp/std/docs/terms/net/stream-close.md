## #1 2026-11-25T00:00:00Z @6ce8f8437127a97c998d4db435baf1b8e7c3630737556ad6392bfb268305c7db.0
io-shell: tcp-close or tls-close. Closes s at once; later reads and writes on it are (Err (Closed)). On TLS it first queues close_notify and makes one attempt to send it without waiting. Closing twice does nothing. Closing is optional: a Stream closes when its last reference is dropped, the same way.
