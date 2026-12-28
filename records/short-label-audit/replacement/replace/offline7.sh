#!/bin/sh
set -eu
cd "$(dirname "$0")"
image=sha256:4f0772b85aab8f3efea6a209f4aea6e1240a1676079dd946745cdba4dd39b9d5
echo "image $image"
echo 'No network, one CPU, 2 GiB, read-only mounts, timeout 600 seconds'
exec docker run --rm --pull never --network none --cpus 1 \
  --memory 2g --memory-swap 2g --pids-limit 128 --read-only \
  --cap-drop ALL --security-opt no-new-privileges \
  -v "$PWD:/source/replace:ro" -v "$PWD/../audit/controls.txt:/source/controls.txt:ro" \
  -w /source/replace "$image" timeout -k 5 600 sh -ec 'build/fast 7 20 2 21 0 1048576 3 1 </source/controls.txt'
