#!/bin/bash
# Panic safety net: SIGSTOP numerics (wallenum) when free memory is low, SIGCONT when it recovers.
# Never kills anything. Usage: bash scripts/pause_guard.sh   (LOW/HIGH are kern.memorystatus_level %)
LOW=${LOW:-15}; HIGH=${HIGH:-30}; paused=0
while true; do
  lvl=$(sysctl -n kern.memorystatus_level)
  if [ "$paused" = 0 ] && [ "$lvl" -lt "$LOW" ]; then
    pkill -STOP -x wallenum; paused=1; echo "$(date +%T) PAUSED lvl=$lvl"
  elif [ "$paused" = 1 ] && [ "$lvl" -gt "$HIGH" ]; then
    pkill -CONT -x wallenum; paused=0; echo "$(date +%T) RESUMED lvl=$lvl"
  elif [ "$paused" = 1 ]; then pkill -STOP -x wallenum; fi
  sleep 2
done
