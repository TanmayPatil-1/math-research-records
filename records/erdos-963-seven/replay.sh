#!/bin/sh
set -eu
cd "$(dirname "$0")"
# After 'lake update' and 'lake exe cache get', run 'lake env sh replay.sh'.
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
export LEAN_NUM_THREADS=1
lean --version
for mod in SevenKernel Seven Sharp47 Symmetric; do
    printf 'Checking %s\n' "$mod"
    lean -j1 -M1900 -DautoImplicit=false -DrelaxedAutoImplicit=false \
        -DwarningAsError=true -o "$mod.olean" "$mod.lean"
done
leanchecker --verbose SevenKernel Seven Sharp47 Symmetric
