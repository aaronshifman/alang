#!/bin/sh
# A fake z3 that never answers a `check-sat`: see `alang_smt::test_slow_solver`.
if [ "$1" = "--version" ]; then echo "Z3 version 9.9.9 - fake"; exit 0; fi
# `exec`, so that killing the solver kills the sleep and closes its pipes at once.
while IFS= read -r line; do
  case "$line" in
    *'(get-info :name)'*) echo '(:name "Z3")';;
    *'(get-info :version)'*) echo '(:version "9.9.9")';;
    *'(check-sat)'*) exec sleep 600;;
    *'(echo "@sync")'*) echo '@sync';;
  esac
done
