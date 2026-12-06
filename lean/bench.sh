#!/usr/bin/env bash
# First run: lake build A002956.FastExactCost
# Usage: bash bench.sh [positive modulus ...]     Example: bash bench.sh 16 24 31
# Single-run wall times in ms using Lean's interpreter. Call counts are
# measured separately and are excluded from the two elapsed times.
set -euo pipefail
cd "$(dirname "$0")"
if (( $# == 0 )); then set -- 16 20 24 28 32; fi
for n in "$@"; do
  if [[ ! "$n" =~ ^[1-9][0-9]*$ ]]; then
    printf 'Expected a positive decimal modulus, got %s\n' "$n" >&2
    exit 2
  fi
done
inputs=$(IFS=,; echo "$*")
export LEAN_NUM_THREADS=1
lake env lean -j1 -DElab.async=false --stdin <<EOF
import A002956.FastExactCost
open A002956

def timedCount (f : ℕ → ℕ) (n : ℕ) : IO (ℕ × ℕ) := do
  let t ← IO.monoMsNow
  let w := f n
  let d ← IO.monoMsNow
  return (w,d-t)

def compareCounts (n : ℕ) : IO Unit := do
  let (a,t) ← timedCount DeepExact.compute n
  let (b,u) ← timedCount FastExact.compute n
  let s := FastExact.scanInvocations n
  let f := FastExact.invocations n
  if a != b then throw (IO.userError s!"Count mismatch at modulus {n}")
  if 3*f >= 2*s then throw (IO.userError s!"Invocation bound failed at modulus {n}")
  IO.println s!"{n},{a},{b},{s},{f},{t},{u}"

#eval do
  IO.println "modulus,scan_count,fast_count,scan_calls,fast_calls,scan_ms,fast_ms"
  [$inputs].forM compareCounts
EOF
