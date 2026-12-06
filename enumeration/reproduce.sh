#!/usr/bin/env bash
# reproduce.sh: rebuild the programs and recompute values.csv.
#
#   ./reproduce.sh small   builds what the machine supports, then checks every program against values.csv on small m:
#                          CPU: zsc (both rules) to 60, dp to 56, bf to 57, sgmemo 4..100, logblock on the primes 3..53;
#                          GPU (if present): zsg 2..60, sgg 4..120, rfg on primes 11..113, the forced sm<90 slot claim.
#                          About 15-25 min on a 4-core CPU slice; the GPU part takes about 4 min.
#   ./reproduce.sh full    recomputes every m = 2..201 with ./a002956 (GPU backend if available) and compares with
#                          values.csv; output in logs/reproduce_full.txt. This is a long run: about 2 days on one
#                          RTX 5070 Ti plus one Jetson AGX Orin class GPU for the primes 191..199 (see README.md).
#                          FROM=M and TO=M restrict the range (default 2..201).
# THREADS (default 4) caps CPU threads; ARCHS is passed to make (e.g. ARCHS=120 for a faster GPU build); NOGPU=1 skips the GPU.
set -uo pipefail
cd "$(dirname "$0")"
mode=${1:-small}
export THREADS=${THREADS:-4} RAYON_NUM_THREADS=${THREADS:-4}
make cpu checkers JOBS="$THREADS" || exit 1
gpu=0
if [ "${NOGPU:-0}" != 1 ] && { command -v nvcc >/dev/null 2>&1 || [ -x /usr/local/cuda/bin/nvcc ]; }; then
    make gpu gpu/bin/sgg_claim64 ${ARCHS:+ARCHS="$ARCHS"} && gpu/bin/devinfo && gpu=1
fi
[ $gpu = 1 ] || echo "no CUDA toolkit or device: GPU programs skipped"
fail=0
case $mode in
  small)
    tests/run_tests.sh cpu 60 100 || fail=1
    if [ $gpu = 1 ]; then
        tests/run_tests.sh gpu 60 120 113 || fail=1
        tests/run_tests.sh gpu-claim64 60 || fail=1
    fi
    if [ $gpu = 1 ]; then tests/run_tests.sh driver || fail=1
    else ./a002956 --backend cpu --threads "$THREADS" 2 40 | tests/compare.py --label driver_cpu || fail=1; fi
    ;;
  full)
    mkdir -p logs
    ./a002956 --threads "$THREADS" "${FROM:-2}" "${TO:-201}" | tee logs/reproduce_full.txt
    tests/compare.py --label full logs/reproduce_full.txt || fail=1
    ;;
  *) echo "usage: ./reproduce.sh small|full"; exit 2;;
esac
[ $fail = 0 ] && echo "REPRODUCE OK ($mode)" || echo "REPRODUCE FAILED ($mode)"
exit $fail
