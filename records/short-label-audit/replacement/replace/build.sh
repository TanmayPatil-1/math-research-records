#!/bin/sh
set -eu
cd "$(dirname "$0")"
mkdir -p build
g++ -std=c++20 -O3 -march=native -Wall -Wextra -pedantic -static choose.cpp -o build/choose
