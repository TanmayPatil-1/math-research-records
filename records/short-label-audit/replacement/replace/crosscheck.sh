#!/bin/sh
# Native independent enumeration, separate from the two timed replays.
set -eu
cd "$(dirname "$0")/.."
mkdir -p replace/build
for program in expand expand7; do
    g++ -std=c++20 -Wall -Wextra -pedantic -O3 -march=native "replace/$program.cpp" -o "replace/build/$program"
done
replace/build/expand 8 20 2 0 <audit/controls.txt >replace/build/all.txt 2>&1
cmp replace/build/all.txt logs/expand-all.txt
replace/build/expand7 2 0 <audit/controls.txt >replace/build/seven.txt 2>&1
cmp replace/build/seven.txt logs/expand7-all.txt
echo "PASS all extension cross-checks"
