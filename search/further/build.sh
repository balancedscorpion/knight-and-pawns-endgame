#!/bin/sh
# Builds these programs into search/bin. They need a Mac with an Apple chip, clang, C++20 and zstd (brew install zstd).
cd "$(dirname "$0")" && mkdir -p ../bin && B=../bin
F="-O3 -mcpu=native -std=c++20 -include array -I/opt/homebrew/include -L/opt/homebrew/lib"
clang++ -O3 -std=c++20 -fobjc-arc -c -o $B/gpu.o gpu.mm || exit 1
clang++ $F -o $B/draws draws.cpp $B/gpu.o -lzstd -framework Metal -framework Foundation &
for p in pick wins-list; do clang++ $F -dynamiclib -undefined dynamic_lookup -o $B/$p.dylib $p.cpp -lzstd & done
for p in order white wins; do clang++ $F -o $B/$p $p.cpp -lzstd & done
wait; rm $B/gpu.o
