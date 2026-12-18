#!/bin/bash
# Independent single-threaded searches, 24 total. Use the residual slots after
# at least 24 ACE searches have terminated. Each shard reads identical files.
set -eu
if test "$#" = 0; then
  test ! -e simple2
  mkdir simple2
  ulimit -c 0
  ulimit -v 12582912
  exec systemd-run --user --scope --quiet -p MemoryHigh=165G -p MemoryMax=185G -p MemorySwapMax=0 bash "$0" inner
fi
path=/sys/fs/cgroup$(cut -d: -f3 /proc/self/cgroup)
echo "$path" >simple2/cgroup
test "$(cat "$path/memory.max")" = 198642237440
test "$(cat "$path/memory.swap.max")" = 0
test "$(ulimit -v)" -le 12582912
test "$(awk '/MemAvailable:/{print $2}' /proc/meminfo)" -gt 471859200
pids=()
launch() {
 local g=$1 parts=$2 i
 test -s "$g.grp"
 for ((i=0;i<parts;i++)); do
   DPARTS=$parts DPART=$i ./dfast 4 1 "$g" >"simple2/$g.$i.log" 2>&1 &
   pids+=($!)
 done
}
launch l32 6
launch s58800 3
launch l47 3
launch l43 2
launch l41 2
for name in l37 l29 l31 a8 p4 s25920 s29120 s62400; do launch "$name" 1; done
test "${#pids[@]}" = 24
errors=0
for p in "${pids[@]}"; do wait "$p" || errors=1; done
grep -h 'visited' simple2/*.log | wc -l
cat "$path"/memory.events
exit "$errors"
