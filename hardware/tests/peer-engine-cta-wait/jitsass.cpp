// jitsass PTX OUT.cubin: compiles PTX for device 0 with the driver's JIT (cuLinkCreate / cuLinkAddData / cuLinkComplete,
// the path a launch of compute_103a PTX takes) and writes the cubin, for cuobjdump -sass. Records the driver version.
#include <cuda.h>
#include <cstdio>
#include <cstdlib>
#include <vector>
#define CU(x) do { CUresult r = (x); if (r != CUDA_SUCCESS) { const char* s; cuGetErrorString(r, &s); printf("CU error %s line %d\n", s, __LINE__); return 1; } } while (0)
int main(int argc, char** argv) {
  if (argc < 3) { printf("usage: jitsass PTX OUT.cubin\n"); return 2; }
  FILE* f = fopen(argv[1], "rb"); if (!f) { printf("no %s\n", argv[1]); return 1; }
  std::vector<char> ptx; char b[65536]; size_t n; while ((n = fread(b, 1, sizeof b, f)) > 0) ptx.insert(ptx.end(), b, b + n); fclose(f); ptx.push_back(0);
  CU(cuInit(0)); CUdevice d; CU(cuDeviceGet(&d, 0)); CUcontext c; CU(cuDevicePrimaryCtxRetain(&c, d)); CU(cuCtxSetCurrent(c));
  int v; CU(cuDriverGetVersion(&v)); printf("driver %d\n", v);
  CUlinkState ls; CU(cuLinkCreate(0, nullptr, nullptr, &ls));
  CU(cuLinkAddData(ls, CU_JIT_INPUT_PTX, ptx.data(), ptx.size(), "jit.ptx", 0, nullptr, nullptr));
  void* cubin; size_t sz; CU(cuLinkComplete(ls, &cubin, &sz));
  FILE* o = fopen(argv[2], "wb"); fwrite(cubin, 1, sz, o); fclose(o); printf("cubin %zu bytes\n", sz);
  CU(cuLinkDestroy(ls)); return 0;
}
