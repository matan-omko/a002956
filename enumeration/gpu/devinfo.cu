// devinfo: print the compute capability of CUDA device 0 as "cc=MAJOR.MINOR sms=N name=..." (exit 0),
// or "no CUDA device" (exit 1). Used by the driver script ./a002956 to pick a backend.
#include <cstdio>
#include <cuda_runtime.h>
int main() {
    int n = 0;
    if (cudaGetDeviceCount(&n) != cudaSuccess || n == 0) { printf("no CUDA device\n"); return 1; }
    cudaDeviceProp p;
    if (cudaGetDeviceProperties(&p, 0) != cudaSuccess) { printf("no CUDA device\n"); return 1; }
    printf("cc=%d.%d sms=%d name=%s\n", p.major, p.minor, p.multiProcessorCount, p.name);
    return 0;
}
