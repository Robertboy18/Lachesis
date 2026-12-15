// T1550 host: loads test.ptx's cubin (or the PTX itself, for the driver JIT), runs raw and conv.
// Launch 0 of each module reads g's initializer (9); later launches first write a fresh value to g from the host.
// Every thread's read is compared with the value g holds; out is reset to 0xFFFFFFFF before each launch.
#include <cuda.h>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <vector>
#define CK(x) do { CUresult e_ = (x); if (e_ != CUDA_SUCCESS) { const char *s_; cuGetErrorString(e_, &s_); \
  fprintf(stderr, "%s:%d %s: %s\n", __FILE__, __LINE__, #x, s_); exit(2); } } while (0)

int main(int argc, char **argv) {
  if (argc < 4) { fprintf(stderr, "usage: host <cubin|ptx> <label> <launches>\n"); return 2; }
  const char *path = argv[1], *label = argv[2]; int launches = atoi(argv[3]);
  CK(cuInit(0)); CUdevice dev; CK(cuDeviceGet(&dev, 0));
  char name[256]; CK(cuDeviceGetName(name, sizeof name, dev));
  int drv; CK(cuDriverGetVersion(&drv));
  CUcontext ctx; CK(cuCtxCreate(&ctx, NULL, 0, dev));
  FILE *f = fopen(path, "rb"); if (!f) { perror(path); return 2; }
  std::vector<char> img; { char b[65536]; size_t n; while ((n = fread(b, 1, sizeof b, f)) > 0) img.insert(img.end(), b, b + n); }
  fclose(f); img.push_back(0);
  const int nblk = 1184, nthr = 256, n = nblk * nthr;
  printf("T1550 %s device=%s driver=%d image=%s grid=%dx%d launches=%d\n", label, name, drv, path, nblk, nthr, launches);
  CUdeviceptr out, addr; CK(cuMemAlloc(&out, n * 4)); CK(cuMemAlloc(&addr, 8));
  std::vector<unsigned> h(n);
  const char *kern[2] = {"raw", "conv"};
  for (int k = 0; k < 2; k++) {
    CUmodule mod; CK(cuModuleLoadData(&mod, img.data()));   // a fresh module: g holds its initializer
    CUfunction fn; CK(cuModuleGetFunction(&fn, mod, kern[k]));
    CUdeviceptr gp; size_t gsz; CK(cuModuleGetGlobal(&gp, &gsz, mod, "g"));
    unsigned long long total = 0, match = 0, other = 0, firstbad = 0; int badseen = 0;
    unsigned long long addrseen = 0; int addrok = 1;
    unsigned seed = 0x13550u + k;
    for (int L = 0; L < launches; L++) {
      unsigned v = 9;
      if (L > 0) { seed = seed * 1664525u + 1013904223u; v = seed | 1u; CK(cuMemcpyHtoD(gp, &v, 4)); }
      CK(cuMemsetD32(out, 0xFFFFFFFFu, n)); CK(cuMemsetD32(addr, 0, 2));
      void *args[] = {&out, &addr};
      CK(cuLaunchKernel(fn, nblk, 1, 1, nthr, 1, 1, 0, 0, args, 0));
      CK(cuCtxSynchronize());
      CK(cuMemcpyDtoH(h.data(), out, n * 4));
      unsigned long long a; CK(cuMemcpyDtoH(&a, addr, 8));
      if (L == 0) addrseen = a; else if (a != addrseen) addrok = 0;
      for (int i = 0; i < n; i++) { total++; if (h[i] == v) match++; else { other++; if (!badseen) { badseen = 1; firstbad = h[i]; } } }
      if (L == 0) printf("  %s launch0 (initializer 9): %d threads, %llu read 9\n", kern[k], n, match);
    }
    printf("  %s: g at 0x%llx (cuModuleGetGlobal), thread 0 loaded from 0x%llx (same=%d, stable across launches=%d)\n",
           kern[k], (unsigned long long)gp, addrseen, addrseen == (unsigned long long)gp, addrok);
    printf("  %s: reads=%llu equal_to_g=%llu other=%llu%s\n", kern[k], total, match, other,
           badseen ? " (first other value printed below)" : "");
    if (badseen) printf("  %s: first other value 0x%llx\n", kern[k], firstbad);
    CK(cuModuleUnload(mod));
  }
  return 0;
}
