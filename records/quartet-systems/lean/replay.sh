#!/bin/sh
set -eu
cd "$(dirname "$0")"
build=$(mktemp -d)
trap 'rm -rf "$build"' EXIT
cp ./*.lean lean-toolchain "$build/"
cd "$build"
export LEAN_PATH=.
lean --version
for module in BinaryCoordinates SupProduct SupBranches SupCross
do
    lean -DwarningAsError=true -o "$module.olean" "$module.lean"
    leanchecker --verbose "$module"
done
