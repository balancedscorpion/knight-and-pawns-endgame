#!/bin/sh
# Looks for a proof that neither side wins, and writes the two lists for Lean into search/work. For the last one of the draws:
#
#   ./draw.sh ce adh 0110
#
# White's files, Black's files, and which starts have to be draws, one digit each (1: this one): the knight on g1, the knight on b1,
# the mirror image with the knight on g1, the mirror image with the knight on b1.
#
# The small ones take a minute (try: ./draw.sh a ah 1111). The big ones take hours, up to 75 GB of memory and 10 GB on disk. Build the programs first (build.sh).
# The last line for each list says how much memory Lean needs for it.
cd "$(dirname "$0")/../bin" || exit 1
work=../work; name=$1-$2; mkdir -p $work/sets
export SETS=$work/sets TWOQ=1 GPU=1 PASS=1 STALE4=1 DELAY=8 SAY=1 CACHE=250 ACACHE=8000 ECACHE=500 EC=500 PCACHE=30 WORKERS=5 AUDITS=2
printf 'exact 4 00 01 10 02 11\nrun\nlib ./pick.dylib %s %s/%s\nq\n' "$3" $work "$name" | ./draws ${THREADS:-8} "$1" "$2" | grep -E "^Black holds|pawns: .* odd|^[0-9]+ tables"
./order "$work/$name.raw" "$work/$name-black.txt" "$1" "$2" && ./white "$1" "$2" "$work/$name-white.txt" | tail -1
