/* jitsass <in.ptx> <out.cubin>: compile a PTX module with the driver's JIT (cuLink*, default options) on visible
   device 0 and write the cubin, whose SASS cuobjdump prints. */
#include <cuda.h>
#include <stdio.h>
#include <stdlib.h>
int main(int argc, char** argv) {
  if (argc != 3) { fprintf(stderr, "usage: jitsass in.ptx out.cubin\n"); return 9; }
  FILE* f = fopen(argv[1], "rb"); if (!f) return 8;
  fseek(f, 0, SEEK_END); long n = ftell(f); rewind(f);
  char* p = malloc(n + 1); if (fread(p, 1, n, f) != (size_t)n) return 7; p[n] = 0; fclose(f);
  CUdevice d; CUcontext c; int drv = 0;
  if (cuInit(0) || cuDeviceGet(&d, 0) || cuDevicePrimaryCtxRetain(&c, d) || cuCtxSetCurrent(c)) return 6;
  cuDriverGetVersion(&drv);
  static char log[1 << 16];
  CUjit_option o[] = {CU_JIT_ERROR_LOG_BUFFER, CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES};
  void* v[] = {log, (void*)(size_t)sizeof log};
  CUlinkState s; void* cub; size_t sz;
  if (cuLinkCreate(2, o, v, &s)) return 5;
  if (cuLinkAddData(s, CU_JIT_INPUT_PTX, p, n + 1, "test.ptx", 0, 0, 0)) { fprintf(stderr, "%s\n", log); return 4; }
  if (cuLinkComplete(s, &cub, &sz)) { fprintf(stderr, "%s\n", log); return 3; }
  FILE* g = fopen(argv[2], "wb"); fwrite(cub, 1, sz, g); fclose(g);
  cuLinkDestroy(s);
  printf("driver %d: JIT cubin %zu bytes\n", drv, sz);
  return 0;
}
