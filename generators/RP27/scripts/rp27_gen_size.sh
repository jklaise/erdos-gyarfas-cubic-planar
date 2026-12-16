#!/bin/bash
# RP27 production generation for one size N.
# Phase A: class runs and route patterns of the four survivor pairs (wd/cls/crun_*, wd/cls/routes_*).
# Phase B: Lean modules (NEW files only: HK/S4/P27C/P27C_*_n<N>*, Top/P27R/P27R_n<N>.lean), part size PSIZE.
# Usage: rp27_gen_size.sh N A|B [PSIZE]   (all Python under taskpolicy -c utility)
N=$1
PH=$2
PS=${3:-1200}
R=/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27
L=/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar
cd $R
for p in "2 5" "2 8" "5 5" "28 30"; do
  set -- $p
  if [ "$PH" = "A" ]; then
    if [ ! -f wd/cls/crun_$1_$2_n$N.pkl ]; then
      /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B scripts/rp27_cgen.py wd/cls $N $1 $2 || exit 11
    fi
    if [ ! -f wd/cls/routes_$1_$2_n$N.json ]; then
      /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B scripts/rp27_routes.py wd/cls/crun_$1_$2_n$N.pkl $1 $2 $N wd/cls/routes_$1_$2_n$N.json | cut -c1-200 || exit 12
    fi
  else
    if [ -e $L/HK/S4/P27C/P27C_$1_$2_n$N.lean ]; then echo "exists P27C_$1_$2_n$N"; exit 13; fi
    /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B scripts/rp27_cwrite.py wd/cls/crun_$1_$2_n$N.pkl $1 $2 $N $L/HK/S4/P27C 100 $PS | tail -1 || exit 14
  fi
done
if [ "$PH" = "B" ]; then
  if [ -e $L/Top/P27R/P27R_n$N.lean ]; then echo "exists P27R_n$N"; exit 15; fi
  /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B scripts/rp27_rwrite.py $N wd/cls $L/Top/P27R || exit 16
fi
echo "size $N phase $PH done"
