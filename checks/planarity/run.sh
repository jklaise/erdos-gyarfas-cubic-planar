#!/bin/bash
# Compare the definition of planarity in Erdos64/Planar/Defs.lean (decided literally by rotplanar.c,
# which tries every rotation system) with the planarity test planarg of nauty, on all graphs of the
# sets below. Needs a C compiler, Python 3 and nauty (geng, planarg) on the PATH.
set -e
cd "$(dirname "$0")"
cc -O2 -o rotplanar rotplanar.c
mkdir -p data
one() {  # name, geng arguments...
  local name=$1; shift
  geng -q "$@" > data/$name.g6
  ./rotplanar 2e7 < data/$name.g6 > data/$name.rot
  planarg -q data/$name.g6 data/$name.planar
  python3 -B compare.py $name data/$name.g6 data/$name.rot data/$name.planar
}
for k in 1 2 3 4 5 6 7 8; do one all_n$k $k; done
for k in 2 3 4 5 6 7 8 9 10 11; do one subcubic_conn_n$k -c -D3 $k; done
for k in 4 6 8 10 12 14 16 18; do one cubic_conn_n$k -c -d3 -D3 $k; done
