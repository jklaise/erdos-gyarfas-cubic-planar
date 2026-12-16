#!/bin/bash
# N2S sizing: class runs (rp27_cgen.py, R3P's run_r3 read only) and the six check for all ordered pairs (six k1,
# partner k2) at n = 18. Partners: keyFN = 1 or keySix = 1 (T54M18IP.lean).
cd /Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27
for k1 in 22 23 36; do
  for k2 in 1 2 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 24 27 28 29 30 31 32 33 34 35 22 23 36; do
    /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B scripts/rp27_cgen.py N2S/wd 18 $k1 $k2 > /dev/null 2>N2S/wd/err_${k1}_${k2}.txt || echo "GENFAIL $k1 $k2"
    echo "$k1 $k2 $(/usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B N2S/scripts/n2s_check.py N2S/wd/crun_${k1}_${k2}_n18.pkl $k1 18 | cut -c1-300)"
  done
done
echo done
