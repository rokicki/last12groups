#!/bin/bash
# The relative paths assume a copy of the input scripts in the current directory.
set -eu
name=$1
if test "$#" = 1; then
    test ! -e "$name"
    mkdir "$name"
    ulimit -c 0
    ulimit -v 201326592
    exec systemd-run --user --scope --quiet -p MemoryHigh=95G -p MemoryMax=110G -p MemorySwapMax=0 bash "$0" "$name" inner
fi
cg=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
echo "$cg" > "$name/cgroup"
test "$(cat "$cg/memory.max")" = 118111600640
test "$(cat "$cg/memory.swap.max")" = 0
test "$(ulimit -v)" -le 201326592
test "$(awk '/MemAvailable:/{print $2}' /proc/meminfo)" -gt 419430400
kb="$HOME/lastgroup/kbx/kbx18"
for k in 2 3 4; do
    p="$name/$k"
    if test "$k" != 4; then
        python3 -B triangle_kb.py "$k" pq > "$p.rel"
        "$kb" -threads 40 -batch 128 -maxgb 5 -maxrules 4000000 -short 12 $(cat "$p.rel") > "$p.log" 2>&1
        grep 'confluent:' "$p.log"
    else
        python3 -B triangle_kb.py 4 pq "$p.goals" > "$p.rel"
        "$kb" -threads 40 -batch 128 -maxgb 68 -maxrules 320000000 -short 18 -goals "$p.goals" $(cat "$p.rel") > "$p.log" 2>&1
        tail -5 "$p.log"
    fi
done
cat "$cg/memory.events"
