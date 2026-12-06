# Build:  make              CPU programs and the checker; GPU programs too if nvcc is found
#         make cpu          Rust programs only (no CUDA needed) -> cpu/target/release/{zsc,sgmemo,bf,dp}
#         make gpu          CUDA programs -> gpu/bin/{zsg,zsg_dm,rfg,sgg,devinfo}
#         make checkers     C++ checker -> checkers/logblock
#         make test-quick | test-cpu | test-gpu      (tests/run_tests.sh)
# Variables:
#   NVCC     default: nvcc on PATH, else /usr/local/cuda/bin/nvcc
#   ARCHS    GPU targets (default "75 86 87 120": Turing, Ampere, Jetson AGX Orin, Blackwell) plus PTX for compute_90,
#            which the driver JIT-compiles on newer GPUs. One binary holds both slot-claim paths of sgg: sm < 90 uses the
#            lock-then-publish claim, sm >= 90 the 128-bit CAS. Example: make gpu ARCHS=87 (faster build, one target).
#   JOBS     cargo build jobs (default 4)
NVCC  ?= $(shell command -v nvcc 2>/dev/null || echo /usr/local/cuda/bin/nvcc)
ARCHS ?= 75 86 87 120
JOBS  ?= 4
CXX   ?= g++
GENCODE = $(foreach a,$(ARCHS),-gencode arch=compute_$(a),code=sm_$(a)) -gencode arch=compute_90,code=compute_90
NVFLAGS = -O3 -std=c++17 $(GENCODE)
GPU_BINS = gpu/bin/zsg gpu/bin/zsg_dm gpu/bin/rfg gpu/bin/sgg gpu/bin/devinfo

.PHONY: all cpu gpu checkers test-quick test-cpu test-gpu clean
all: cpu checkers
	@if [ -x "$(NVCC)" ]; then $(MAKE) gpu; else echo "nvcc not found: GPU programs skipped (CPU backend only)"; fi

cpu:
	cd cpu && cargo build --release -j $(JOBS)

gpu: $(GPU_BINS)
gpu/bin/zsg: gpu/zsg.cu
	@mkdir -p gpu/bin
	$(NVCC) $(NVFLAGS) -o $@ $<
gpu/bin/zsg_dm: gpu/zsg.cu
	@mkdir -p gpu/bin
	$(NVCC) $(NVFLAGS) -DDMERGE -o $@ $<
gpu/bin/rfg: gpu/rfg.cu gpu/rfg_host.inc
	@mkdir -p gpu/bin
	$(NVCC) $(NVFLAGS) -DRFG -DMINB=5 -o $@ $<
gpu/bin/sgg: gpu/sgg.cu
	@mkdir -p gpu/bin
	$(NVCC) $(NVFLAGS) -o $@ $<
gpu/bin/sgg_claim64: gpu/sgg.cu
	@mkdir -p gpu/bin
	$(NVCC) $(NVFLAGS) -DSGG_CLAIM64 -o $@ $<
gpu/bin/devinfo: gpu/devinfo.cu
	@mkdir -p gpu/bin
	$(NVCC) -O2 $(GENCODE) -o $@ $<

checkers: checkers/logblock
checkers/logblock: checkers/logblock.cpp
	$(CXX) -O2 -std=c++17 -o $@ $<

test-quick:
	tests/run_tests.sh quick
test-cpu:
	tests/run_tests.sh cpu
test-gpu:
	tests/run_tests.sh gpu

clean:
	rm -rf cpu/target gpu/bin checkers/logblock tests/logs
