#!/bin/bash
# Regression test: `timeout` puts its command in a NEW process group, so killing only the setsid leader's process group would miss it.
# The watchdog therefore kills by SESSION (pkill -s) as well. This test fails if a timeout-created group survives that kill.
set -u
setsid bash -c 'timeout -k 5 300 sleep 301 | cat' & P=$!
sleep 1; SID=$(ps -o sid= -p $P | tr -d ' ')
[ "$(pgrep -s "$SID" -x sleep | wc -l)" -ge 1 ] || { echo "FAIL: build stand-in did not start in the session"; exit 1; }
SLEEPPG=$(ps -o pgid= -p "$(pgrep -s "$SID" -x sleep | head -1)" | tr -d ' ')
echo "session $SID; leader pgid $P; sleep pgid $SLEEPPG"
kill -TERM -- -"$P" 2>/dev/null; sleep 1
if [ "$SLEEPPG" != "$P" ] && pgrep -s "$SID" -x sleep >/dev/null; then echo "NOTE: group kill alone missed the timeout-created group (this is the reason for the session kill)"; fi
pkill -TERM -s "$SID" 2>/dev/null; sleep 1; pkill -KILL -s "$SID" 2>/dev/null; wait $P 2>/dev/null
if pgrep -s "$SID" >/dev/null 2>&1 && ps -o stat= -s "$SID" 2>/dev/null | grep -qv Z; then echo "FAIL: processes survive the session kill"; exit 1; fi
echo "PASS: session kill terminated everything"
