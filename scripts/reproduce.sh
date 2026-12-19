#!/bin/bash
# Build the whole proof from its sources, then check the build log (see REPRODUCE.md).
#
# Usage, from the root of the repository:   scripts/reproduce.sh [JOBS]
#   JOBS   number of Lean processes at the same time (default: the number of CPU cores).
#          Each process can use up to about 5 GB of memory.
# Environment:
#   DELETE_C_FILES=1   delete the C files of finished modules during the build. This saves about 80 GB of
#                      disk, but a later `lake build` then compiles every module again.
#   SKIP_CACHE=1       do not run `lake exe cache get` (for example when Mathlib is already built).
set -uo pipefail
cd "$(dirname "$0")/.."

JOBS=${1:-$(getconf _NPROCESSORS_ONLN)}
LOG="build_$(date +%Y%m%d_%H%M%S).log"

command -v lake >/dev/null 2>&1 || { echo "lake not found: install elan (https://github.com/leanprover/elan)"; exit 2; }
command -v python3 >/dev/null 2>&1 || { echo "python3 not found"; exit 2; }

need_gb=220
[ "${DELETE_C_FILES:-0}" = 1 ] && need_gb=140
free_gb=$(df -Pk . | awk 'NR==2 {print int($4 / 1048576)}')
echo "toolchain: $(cat lean-toolchain); jobs: $JOBS; free disk: ${free_gb} GB (recommended: ${need_gb} GB)"
[ "$free_gb" -lt "$need_gb" ] && echo "WARNING: less free disk than recommended"

if [ "${SKIP_CACHE:-0}" != 1 ]; then
  echo "== getting Mathlib's prebuilt files (lake exe cache get)"
  lake exe cache get || { echo "lake exe cache get failed"; exit 1; }
fi

cleaner=""
if [ "${DELETE_C_FILES:-0}" = 1 ]; then
  ( while sleep 300; do python3 scripts/delete_c_files.py; done ) &
  cleaner=$!
fi

echo "== building (log: $LOG); our build used about 225 CPU hours"
start=$(date +%s)
LEAN_NUM_THREADS=$JOBS lake build --no-ansi Erdos64:elabArts SolutionPlanar:elabArts ChallengePlanar:elabArts \
  2>&1 | tee "$LOG"
status=${PIPESTATUS[0]}
end=$(date +%s)

if [ -n "$cleaner" ]; then
  kill "$cleaner" 2>/dev/null
  python3 scripts/delete_c_files.py
fi

echo "== lake exit code: $status; wall time: $(( (end - start) / 60 )) minutes"
echo "== checking the build log"
python3 scripts/check_build_log.py "$LOG"
check=$?
[ "$status" -eq 0 ] && [ "$check" -eq 0 ] && echo "REPRODUCTION OK" || echo "REPRODUCTION NOT OK"
[ "$status" -eq 0 ] && [ "$check" -eq 0 ]
