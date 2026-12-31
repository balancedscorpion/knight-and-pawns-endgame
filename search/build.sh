#!/bin/sh
# Builds the search programs into search/bin. They need clang and C++20.
cd "$(dirname "$0")" && mkdir -p bin && for p in general shorten place; do clang++ -O3 -mcpu=native -std=c++20 -o bin/$p $p.cpp & done; wait
