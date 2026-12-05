#!/bin/bash
# Regression test: killing the extraction PROCESS GROUP stops every stage of the pipeline (cat | zstd | tar stand-ins).
set -u; PGF=$(mktemp)
setsid bash -c 'sleep 300 | sleep 300 | sleep 300' & P=$!
sleep 1; PG=$(ps -o pgid= -p $P | tr -d ' '); echo "pid $P pgid $PG"
[ "$(pgrep -g "$PG" -x sleep | wc -l)" -ge 3 ] || { echo "FAIL: pipeline did not start as one group"; exit 1; }
kill -TERM -- -"$PG"; sleep 1; kill -KILL -- -"$PG" 2>/dev/null || true; wait $P 2>/dev/null; RC=$?
if ps -o stat= -g "$PG" 2>/dev/null | grep -qv Z; then echo "FAIL: processes survive"; exit 1; fi
echo "PASS: whole group terminated (wait rc $RC)"
