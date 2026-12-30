#!/bin/sh
# Runs all tests and compares the result with output.txt.
cd "$(dirname "$0")" || exit 1
T=$(mktemp) || exit 1
trap 'rm -f "$T"' EXIT
for f in stress counts cells positivity; do python3 -B $f.py || exit 1; done > "$T"
if cmp -s "$T" output.txt; then echo "all tests passed, output as recorded"; else echo "output differs from output.txt"; diff "$T" output.txt; exit 1; fi
