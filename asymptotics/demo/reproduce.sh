#!/bin/sh
# Run from this directory. The output stays in a disposable directory.
set -eu
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
for prog in scaled digits; do
    "${CXX:-c++}" -O3 -std=c++17 -Wall -Wextra "$prog.cpp" -o "$work/$prog" ${MPFR_LIB:--lmpfr} -lgmpxx -lgmp
done
( cd "$work"; ./scaled; ./digits )
cmp "$work/F-over-Z.hex" F-over-Z.hex
cmp "$work/digit-count.txt" digit-count.txt
python3 check.py "$work/F-over-Z.hex"
sha256sum -c F-over-Z.sha256
sha256sum -c digit-count.sha256
