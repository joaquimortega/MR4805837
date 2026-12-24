#!/usr/bin/env bash
# Run the comparator from the root of the paper, with a memory cap, under the lock common to all
# projects of the machine and the build lock of the paper.
#   scripts/run_comparator.sh            all the theorems in one run (log: comparator/last_run.log)
#   scripts/run_comparator.sh PART…      one run for each PART, a list of theorems separated by commas
#                                        (the root namespace can be left out); the logs are joined
#   scripts/run_comparator.sh --split N  the whole list in N parts
# The last line says whether the runs together covered all the theorems. The exported files (about 1 GB) go
# to .lake/comparator-tmp, on disk, because /tmp can be in memory; they are deleted at the end, also when the
# run is killed.
# COMPARATOR_MEM is the memory cap (default 12G), COMPARATOR_FREE the GB that must be available.
# COMPARATOR_LOCK is only for tests that run nothing heavy.
set -uo pipefail
cfg=comparator/config.json; log=comparator/last_run.log
[ -f "$cfg" ] || { echo "no $cfg here: run make_challenge.py first, from the root of the paper"; exit 1; }
PROJECT="${PROJECT:-$(basename "$(git rev-parse --path-format=absolute --git-common-dir | xargs dirname)")}"
dir="$(cd "$(dirname "$0")" && pwd)"
tmp="$PWD/.lake/comparator-tmp/$$"; mkdir -p "$tmp"; trap 'rm -rf "$tmp"' EXIT; trap 'exit 130' INT TERM HUP
run() {  # run CONFIG
  ( exec 8>"${COMPARATOR_LOCK:-/tmp/papers-lean-comparator.lock}" 9>"/tmp/$PROJECT-lean-build.lock"
    while :; do  # the locks are released while there is not enough memory
      flock 8; flock 9
      [ "$(awk '/MemAvailable/{print int($2/1048576)}' /proc/meminfo)" -ge "${COMPARATOR_FREE:-14}" ] && break
      flock -u 9; flock -u 8; sleep 30
    done
    systemd-run --user --scope -q -p MemoryMax="${COMPARATOR_MEM:-12G}" -p MemorySwapMax=0 nice -n 19 \
      env TMPDIR="$tmp" LEAN_NUM_THREADS=2 COMPARATOR_BWRAP="$dir/bwrap-pkgs" lake comparator --config "$1" ) 2>&1
}
if [ $# -eq 0 ]; then run "$cfg" > "$log"; code=$?; tail -4 "$log"; echo "exit $code"; exit $code; fi
python3 - "$cfg" "$tmp" "$@" <<'P' || exit 1
import json, sys
cfg, tmp, args = json.load(open(sys.argv[1])), sys.argv[2], sys.argv[3:]
names = cfg["theorem_names"]
if args[0] == "--split":
    n = min(int(args[1]), len(names))
    parts = [names[len(names) * i // n:len(names) * (i + 1) // n] for i in range(n)]
else:
    def full(t):
        found = [n for n in names if n == t] or [n for n in names if n.partition(".")[2] == t]
        return found[0] if len(found) == 1 else sys.exit(f"{t}: not in the list of theorems of {sys.argv[1]}, or not unique")
    parts = [[full(t) for t in p.split(",")] for p in args]
for i, p in enumerate(parts):
    json.dump({**cfg, "theorem_names": p}, open(f"{tmp}/part{i:03}.json", "w"))
left = [n for n in names if not any(n in p for p in parts)]
open(f"{tmp}/left", "w").write("".join(f"  {n}\n" for n in left))
P
all=0; : > "$log"
for part in "$tmp"/part*.json; do
  echo "=== part: $(python3 -c 'import json,sys; print(*json.load(open(sys.argv[1]))["theorem_names"])' "$part")" >> "$log"
  run "$part" >> "$log"; code=$?; echo "=== exit $code" >> "$log"
  tail -2 "$log" | cut -c1-200; [ $code -eq 0 ] || all=1
done
if [ -s "$tmp/left" ]; then { echo "theorems that are not in these parts:"; cat "$tmp/left"; } | tee -a "$log"
else echo "the parts cover all the theorems" | tee -a "$log"; fi
echo "exit $all"; exit $all
