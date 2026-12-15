// jitdump: link a PTX file for the current device through the driver's JIT (cuLink) and write the cubin,
// so the JIT build's SASS can be read (the run loads the same PTX from test-jit's fatbinary).
#include <cuda.h>
#include <cstdio>
#include <cstdlib>
#include <vector>
#define CU(x) do { CUresult r_ = (x); if (r_ != CUDA_SUCCESS) { const char *s; cuGetErrorString(r_, &s); fprintf(stderr, "%s: %s\n", #x, s); exit(2); } } while (0)
int main(int argc, char **argv) {
  if (argc < 3) { fprintf(stderr, "usage: jitdump <in.ptx> <out.cubin>\n"); return 2; }
  FILE *f = fopen(argv[1], "rb"); if (!f) { perror(argv[1]); return 2; }
  std::vector<char> ptx; char buf[65536]; size_t k;
  while ((k = fread(buf, 1, sizeof buf, f)) > 0) ptx.insert(ptx.end(), buf, buf + k);
  fclose(f); ptx.push_back(0);
  CU(cuInit(0)); CUdevice d; CU(cuDeviceGet(&d, 0)); CUcontext c; CU(cuDevicePrimaryCtxRetain(&c, d)); CU(cuCtxSetCurrent(c));
  CUlinkState ls; CU(cuLinkCreate(0, nullptr, nullptr, &ls));
  CU(cuLinkAddData(ls, CU_JIT_INPUT_PTX, ptx.data(), ptx.size(), "test.ptx", 0, nullptr, nullptr));
  void *cubin; size_t sz; CU(cuLinkComplete(ls, &cubin, &sz));
  FILE *o = fopen(argv[2], "wb"); fwrite(cubin, 1, sz, o); fclose(o);
  int drv; CU(cuDriverGetVersion(&drv)); printf("jitdump: %zu bytes, driver API %d\n", sz, drv);
  CU(cuLinkDestroy(ls)); return 0;
}
