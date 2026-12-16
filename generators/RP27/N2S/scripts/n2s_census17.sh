#!/bin/bash
# N2S sizing: class runs (rp27_cgen.py, R3P's run_r3 read only) and the six check for all ordered pairs (six k1,
# partner k2) at n = 18. Partners: keyFN = 1 or keySix = 1 (T54M18IP.lean).
cd /Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27
for k1 in 22 23 36; do
  for k2 in $(seq 1 36); do
    /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B scripts/rp27_cgen.py N2S/wd17 17 $k1 $k2 > /dev/null 2>N2S/wd17/err_${k1}_${k2}.txt || echo "GENFAIL $k1 $k2"
    echo "$k1 $k2 $(/usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B N2S/scripts/n2s_check.py N2S/wd17/crun_${k1}_${k2}_n17.pkl $k1 17 | cut -c1-300)"
  done
done
echo done
