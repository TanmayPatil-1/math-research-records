#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
sha256sum --quiet -c SHA256SUMS

replay() {
    local expected=$1
    shift
    "$@" | diff -u "$expected" -
    printf 'PASS %s\n' "$expected"
}

replay forced-collisions.txt node forced-collisions.cjs
replay b3-b4/audit_exact.txt python3 -I b3-b4/audit_exact.py
replay b5/replay.txt python3 -I b5/check.py
replay b5/adversarial.txt node b5/adversarial.cjs
replay b6/replay.txt python3 -I b6/check.py
replay b6/independent.txt node b6/independent.cjs
replay b7/replay.txt node b7/check.cjs
replay b7/independent.txt node b7/independent.cjs
replay b11-b13-b23/replay.txt python3 -I b11-b13-b23/check.py
replay b13-independent/replay.txt node b13-independent/check.cjs
