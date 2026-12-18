#!/bin/sh
# Run in a fresh temporary tree. Preserve the tree for inspection when requested.
set -eu
cd "$(dirname "$0")"
GAP=${GAP:-gap}
PYTHON=${PYTHON:-python3}
CXX=${CXX:-c++}
PREFIX=${PREFIX:-/opt/homebrew}
KEEP=${KEEP:-0}
CROSS=${CROSS:-0}
SMALL=${SMALL:-1}
tmp=$(mktemp -d)
if [ "$KEEP" = 1 ]; then
  printf 'Temporary root %s\n' "$tmp"
else
  trap 'rm -rf "$tmp"' EXIT
fi
mkdir -p "$tmp/hard/proof/search/tensor1" "$tmp/hard/class1_quotient"
cp ../../../class1_quotient/Q.g "$tmp/hard/class1_quotient/"
cp ./*.g ./*.py det1.cpp "$tmp/hard/proof/search/tensor1/"
cd "$tmp/hard/proof/search/tensor1"
checkgap() {
    "$GAP" -q -T -r -b -A "$1.g" > "$1.out" 2>&1
    cat "$1.out"
    grep -q '^PASS' "$1.out"
}
for job in q1 J1 a1 fourier1 reduced1; do checkgap "$job"; done
"$CXX" -std=c++17 -O3 -fPIC -shared -I"$PREFIX/include" -L"$PREFIX/lib" det1.cpp -lflint -lgmp -o det1.so
"$PYTHON" -Bu prep1.py 33
"$PYTHON" -Bu moduli1.py
"$PYTHON" -Bu residual1.py
if [ "$CROSS" = 1 ]; then "$PYTHON" -Bu cross1.py 140449 1; fi
if [ "$SMALL" = 1 ]; then
    checkgap getmid1
    "$PYTHON" -Bu smallab1.py
fi
