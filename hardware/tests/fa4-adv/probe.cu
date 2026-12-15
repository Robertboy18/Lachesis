// probe: evaluate ex2.approx.ftz.f32, rcp.approx.ftz.f32 and lg2.approx.ftz.f32 on the B300 for listed inputs.
// usage: probe <in.tsv> <out.tsv>   lines "op hexbits" -> "op hexbits hexresult"
#include <cstdio>
#include <cstdint>
#include <vector>
#include <string>
#include <cstring>
__global__ void k(const unsigned* op, const unsigned* x, unsigned* y, int n) {
    int i = blockIdx.x * blockDim.x + threadIdx.x;
    if (i >= n) return;
    float a = __uint_as_float(x[i]), r;
    if (op[i] == 0) asm volatile("ex2.approx.ftz.f32 %0, %1;" : "=f"(r) : "f"(a));
    else if (op[i] == 1) asm volatile("rcp.approx.ftz.f32 %0, %1;" : "=f"(r) : "f"(a));
    else asm volatile("lg2.approx.ftz.f32 %0, %1;" : "=f"(r) : "f"(a));
    y[i] = __float_as_uint(r);
}
int main(int argc, char** argv) {
    FILE* f = fopen(argv[1], "r");
    if (!f) return 1;
    std::vector<unsigned> op, x;
    char s[16]; unsigned v;
    while (fscanf(f, "%15s %x", s, &v) == 2) { op.push_back(!strcmp(s, "ex2") ? 0 : !strcmp(s, "rcp") ? 1 : 2); x.push_back(v); }
    fclose(f);
    int n = op.size();
    unsigned *dop, *dx, *dy;
    cudaMalloc(&dop, n * 4); cudaMalloc(&dx, n * 4); cudaMalloc(&dy, n * 4);
    cudaMemcpy(dop, op.data(), n * 4, cudaMemcpyHostToDevice);
    cudaMemcpy(dx, x.data(), n * 4, cudaMemcpyHostToDevice);
    k<<<(n + 255) / 256, 256>>>(dop, dx, dy, n);
    std::vector<unsigned> y(n);
    if (cudaMemcpy(y.data(), dy, n * 4, cudaMemcpyDeviceToHost) != cudaSuccess) { fprintf(stderr, "cuda error\n"); return 1; }
    FILE* o = fopen(argv[2], "w");
    const char* nm[3] = {"ex2", "rcp", "lg2"};
    for (int i = 0; i < n; ++i) fprintf(o, "%s %08x %08x\n", nm[op[i]], x[i], y[i]);
    fclose(o);
    printf("probed=%d\n", n);
    return 0;
}
