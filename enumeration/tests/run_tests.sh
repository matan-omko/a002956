#!/usr/bin/env bash
# Reproduce values.csv on test ranges and compare (tests/compare.py). Usage:
#   tests/run_tests.sh quick                       small ranges of every built program (about a minute)
#   tests/run_tests.sh cpu   [MAXM=60] [SGMAX=100] zsc (ratio, top) to MAXM; dp to min(MAXM,56) (~4 GB; m = 60 needs
#                                                  ~8 GB); bf to min(MAXM,57); sgmemo 4..SGMAX;
#                                                  logblock on the primes 3..min(MAXM,53)
#   tests/run_tests.sh gpu   [ZMAX=60] [SGGMAX=120] [RFGMAX=113]   zsg (ratio, top, DMERGE) 2..ZMAX; sgg 4..SGGMAX;
#                            rfg on the primes 11..RFGMAX. gpu-zsg, gpu-sgg, gpu-rfg run one part (same arguments).
#   tests/run_tests.sh gpu-claim64 [SGGMAX=60]     sgg with the sm<90 slot claim forced (make gpu/bin/sgg_claim64)
#   tests/run_tests.sh driver                      ./a002956 on backends auto and cpu, m = 2..40
# A program that is not built is reported as SKIP; a tier in which nothing ran fails.
# Logs go to tests/logs/<label>.txt; one "compare: ok=.. bad=.." line per program; exit 1 on any mismatch or error.
# THREADS (default 4) caps the CPU threads of the Rust programs.
set -uo pipefail
cd "$(dirname "$0")/.."
mode=${1:-quick}; shift || true
T=${THREADS:-4}; export RAYON_NUM_THREADS=$T
C=cpu/target/release; G=gpu/bin; K=checkers
L=tests/logs; mkdir -p "$L"; CK=$(mktemp -d); trap 'rm -rf "$CK"' EXIT
fail=0; ran=0
run() {  # run LABEL CMD...   (stdout to the log, then compared)
    local label=$1; shift
    if [ ! -x "$1" ]; then echo "SKIP $label: $1 not built"; return; fi
    echo "== $label: $*" >&2
    ran=$((ran + 1))
    "$@" > "$L/$label.txt" 2> "$L/$label.err"; local rc=$?
    [ $rc -ne 0 ] && { echo "  $label: exit $rc (see $L/$label.err)"; fail=1; }
    tests/compare.py --label "$label" "$L/$label.txt" || fail=1
}
min() { [ "$1" -lt "$2" ] && echo "$1" || echo "$2"; }
case $mode in
  cpu)
    MAXM=${1:-60}; SGMAX=${2:-100}
    run zsc_ratio $C/zsc 2 "$MAXM" --ckpt "$CK"
    run zsc_top   $C/zsc 2 "$MAXM" --rule top --ckpt "$CK"
    run dp        $C/dp 2 "$(min "$MAXM" 56)"
    run bf        $C/bf 2 "$(min "$MAXM" 57)"
    run sgmemo    $C/sgmemo 4 "$SGMAX"
    run logblock  $K/logblock 3 "$(min "$MAXM" 53)"
    ;;
  gpu|gpu-zsg|gpu-sgg|gpu-rfg)
    ZMAX=${1:-60}; SGGMAX=${2:-120}; RFGMAX=${3:-113}
    if [ $mode = gpu ] || [ $mode = gpu-zsg ]; then
        run zsg_ratio $G/zsg 2 "$ZMAX"
        run zsg_top   $G/zsg 2 "$ZMAX" --rule top
        run zsg_dm    $G/zsg_dm 2 "$ZMAX"
    fi
    if [ $mode = gpu ] || [ $mode = gpu-sgg ]; then run sgg $G/sgg 4 "$SGGMAX"; fi
    if [ $mode = gpu ] || [ $mode = gpu-rfg ]; then run rfg $G/rfg 11 "$RFGMAX"; fi
    ;;
  gpu-claim64)   # sgg built with -DSGG_CLAIM64: the sm < 90 lock-then-publish slot claim, forced on any GPU
    run sgg_claim64 $G/sgg_claim64 4 "${1:-60}"
    ;;
  driver)        # the ./a002956 driver on both backends, small m
    run driver_auto ./a002956 2 40
    run driver_cpu  ./a002956 --backend cpu --threads "$T" 2 40
    ;;
  quick)
    run q_zsc      $C/zsc 2 30 --ckpt "$CK"
    run q_zsc_top  $C/zsc 2 30 --rule top --ckpt "$CK"
    run q_dp       $C/dp 2 30
    run q_bf       $C/bf 2 30
    run q_sgmemo   $C/sgmemo 4 40
    run q_logblock $K/logblock 3 31
    run q_zsg      $G/zsg 2 30
    run q_zsg_dm   $G/zsg_dm 2 30
    run q_sgg      $G/sgg 4 40
    run q_rfg      $G/rfg 11 31
    ;;
  *) echo "usage: tests/run_tests.sh cpu|gpu|gpu-zsg|gpu-sgg|gpu-rfg|gpu-claim64|driver|quick [args]"; exit 2;;
esac
[ $ran = 0 ] && { echo "nothing ran in tier $mode (build first)"; exit 1; }
[ $fail = 0 ] && echo "ALL OK ($mode, $ran programs)" || echo "FAILURES ($mode)"
exit $fail
