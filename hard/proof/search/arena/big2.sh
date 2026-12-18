#!/bin/bash
# Run this from a dedicated arena directory containing cosets2.py and acebig2.py.
set -eu
name=$1
shift
test ! -e "$name"
test ! -e "$name.log"
ulimit -c 0
ulimit -v 31457280
exec systemd-run --user --scope --quiet -p MemoryHigh=870G -p MemoryMax=920G -p MemorySwapMax=0 \
  bash -ec 'cg=$(cut -d: -f3 /proc/self/cgroup)
    path=/sys/fs/cgroup$cg
    echo "$path" >"$1.cgroup"
    test "$(cat "$path/memory.max")" = 987842478080
    test "$(cat "$path/memory.swap.max")" = 0
    test "$(ulimit -v)" -le 31457280
    exec python3 -B -u acebig2.py "$@"' run "$name" "$@" > "$name.log" 2>&1
