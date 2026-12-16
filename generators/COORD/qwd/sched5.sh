#!/bin/bash
# sched5 (coordinator, 2026-12-10): parallel Lean queue with per-agent serial lanes (user OK 2026-12-10: up to 4
# Lean processes at the same time).
# - The group of a manifest is the first token after "q_0000_" with more than one character
#   (q_0000_b_t54m_cc -> t54m, q_0000_r3p_t18_01 -> r3p, q_0000_a_coord_top1 -> coord).
# - The manifests of one group run one at a time, in name order (as with sched4).
# - Up to MAXLANES groups run at the same time. Lowest names start first.
# - A done manifest becomes <name>.json.done. Exit after 8 hours with no pending and no running manifest.
WD=/Users/janis.klaise/git/collatz/erdos64/fullproof/lean/COORD/qwd
Q=$WD/queue
LANES=$WD/lanes
MAXLANES=${MAXLANES:-4}
mkdir -p "$LANES"
idle=0
group_of() {
  local b t
  b=$(basename "$1" .json); b=${b#q_0000_}
  local IFS=_
  for t in $b; do
    if [ ${#t} -gt 1 ]; then echo "$t"; return; fi
  done
  echo misc
}
echo "sched5 start $(date '+%m-%d %H:%M:%S') MAXLANES=$MAXLANES"
while true; do
  for l in "$LANES"/*.lock; do
    [ -e "$l" ] || continue
    pid=$(cat "$l" 2>/dev/null)
    if [ -z "$pid" ] || ! kill -0 "$pid" 2>/dev/null; then rm -f "$l"; fi
  done
  running=$(ls "$LANES"/*.lock 2>/dev/null | wc -l | tr -d ' ')
  started=0
  if [ "$running" -lt "$MAXLANES" ]; then
    for m in $(ls "$Q"/*.json 2>/dev/null | sort); do
      g=$(group_of "$m")
      [ -e "$LANES/$g.lock" ] && continue
      (
        echo "start $(basename "$m") [$g] $(date '+%H:%M:%S')"
        /usr/bin/python3 -I "$WD/wd_runner.py" "$m" "$WD/combined_results.csv" 4718592 >> "$WD/sched_runner.log" 2>&1
        rc=$?
        echo "end $(basename "$m") [$g] exit $rc $(date '+%H:%M:%S')"
        [ -f "$m" ] && mv "$m" "$m.done"
      ) &
      echo $! > "$LANES/$g.lock"
      started=$((started + 1)); running=$((running + 1))
      [ "$running" -ge "$MAXLANES" ] && break
    done
  fi
  if [ "$running" -eq 0 ] && [ "$started" -eq 0 ]; then
    if [ "$idle" -ge 28800 ]; then echo "queue empty for 8 h, exit $(date '+%H:%M:%S')"; exit 0; fi
    sleep 30; idle=$((idle + 30))
  else
    idle=0; sleep 10
  fi
done
