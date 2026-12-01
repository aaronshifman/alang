## #1 2026-11-25T00:00:00Z @99d55922afb8b26c18c787c2a0e24d282f750198651b7b13be2dda5760b80bbf.0
(server-run srv) serves srv until its listener is closed: it accepts connections (waiting while max-connections are open) and serves each on a task of its own (see http-serve). It gives (Ok unit) once the listener is closed and every connection has ended, or (Err e) for another accept error. It runs until then, so run it in a task of its own (spawn) to do anything else meanwhile.

## #2 2026-11-25T00:00:00Z @99d55922afb8b26c18c787c2a0e24d282f750198651b7b13be2dda5760b80bbf.0
io-shell: tcp-accept, conn-addrs and the connection tasks' stream-read (under timeout), stream-write and stream-close (internal.sock-io); the rest is internal.serve-conn, which the laws cover. Tested over loopback sockets (tests/std_http_server.rs).
