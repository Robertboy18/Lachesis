// Links a PTX file with the device driver's JIT, as the CUDA runtime does for a PTX-only fatbinary, and writes the
// cubin it ran (common/driver.hpp's loadProbe), so the JIT row's SASS can be read: jitdump <file.ptx> <out.cubin>.
#include "driver.hpp"
int main(int argc, char** argv) {
    if (argc != 3) { std::cerr << "usage: jitdump file.ptx out.cubin\n"; return 2; }
    const Device gpu;
    const CUmodule module = loadProbe(argv[1], argv[2]);
    CUDA(cuModuleUnload(module));
    return 0;
}
