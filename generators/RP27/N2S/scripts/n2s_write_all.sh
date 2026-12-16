#!/bin/bash
# Write the Lean modules of the N2S pairs at 18 (all 108 ordered pairs except the compiled pilot pairs).
cd /Users/janis.klaise/git/collatz/erdos64/fullproof/lean/RP27
L=/Users/janis.klaise/git/collatz/erdos64/lean/Erdos64/Planar/HK/S4/N2S
for k1 in 22 23 36; do
  for k2 in $(seq 1 36); do
    if [ "$k1 $k2" = "22 2" ] || [ "$k1 $k2" = "23 30" ]; then continue; fi
    if [ -e $L/N2SC_${k1}_${k2}_n18.lean ]; then echo "EXISTS $k1 $k2"; continue; fi
    RP27_PREFIX=N2SC RP27_SUBDIR=N2S RP27_PRIVTOP=1 /usr/sbin/taskpolicy -c utility /usr/bin/python3 -I -B scripts/rp27_cwrite.py N2S/wd/crun_${k1}_${k2}_n18.pkl $k1 $k2 18 $L 60 1500 > /dev/null || echo "FAIL $k1 $k2"
  done
done
echo done
