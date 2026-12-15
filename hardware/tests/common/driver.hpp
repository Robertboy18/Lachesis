#pragma once

#include <cuda.h>

// The harnesses' synchronous calls must run on the legacy default stream, which orders against `Device::stream`.
#if defined(CUDA_API_PER_THREAD_DEFAULT_STREAM)
#error "driver.hpp needs the legacy default stream: build without CUDA_API_PER_THREAD_DEFAULT_STREAM"
#endif

#include <chrono>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <iterator>
#include <string>
#include <thread>
#include <vector>

inline void check(CUresult rc, const char* call) {
    if (rc == CUDA_SUCCESS) return;
    const char* name = nullptr;
    const char* text = nullptr;
    cuGetErrorName(rc, &name);
    cuGetErrorString(rc, &text);
    std::cerr << call << ": " << (name ? name : "CUDA error") << " (" << rc << "): "
              << (text ? text : "no description") << '\n';
    std::exit(1);
}

#define CUDA(call) check((call), #call)

struct Device {
    CUdevice dev{};
    CUcontext context{};
    CUstream stream{};
    CUevent done{};
    int sms{};

    Device() {
        CUDA(cuInit(0));
        CUDA(cuDeviceGet(&dev, 0));
        CUDA(cuDevicePrimaryCtxRetain(&context, dev));
        CUDA(cuCtxSetCurrent(context));
        // A blocking stream: the legacy default stream, on which the harnesses' synchronous copies and memsets run,
        // and this stream wait for each other, so each such write lands before a later launch (HWADD2: on a
        // non-blocking stream c111's prefill landed after its stores). While this stream is captured into a graph,
        // a legacy-stream call is an error (CUDA_ERROR_STREAM_CAPTURE_IMPLICIT).
        CUDA(cuStreamCreate(&stream, CU_STREAM_DEFAULT));
        CUDA(cuEventCreate(&done, CU_EVENT_DISABLE_TIMING));
        CUDA(cuDeviceGetAttribute(&sms, CU_DEVICE_ATTRIBUTE_MULTIPROCESSOR_COUNT, dev));
        int version{};
        char name[128]{};
        CUDA(cuDriverGetVersion(&version));
        CUDA(cuDeviceGetName(name, sizeof name, dev));
        std::cout << "device=" << name << " sm_count=" << sms << " driver=" << version << std::endl;
    }

    ~Device() {
        CUDA(cuEventDestroy(done));
        CUDA(cuStreamDestroy(stream));
        CUDA(cuDevicePrimaryCtxRelease(dev));
    }

    void wait(const unsigned* mappedFlag = nullptr) const {
        CUDA(cuEventRecord(done, stream));
        const auto deadline = std::chrono::steady_clock::now() + std::chrono::seconds(4);
        CUresult rc;
        while ((rc = cuEventQuery(done)) == CUDA_ERROR_NOT_READY) {
            if (std::chrono::steady_clock::now() >= deadline) {
                std::cerr << "HOST_WATCHDOG: launch did not finish in four seconds\n";
                if (mappedFlag) {
                    std::cerr << "first_cta_flag=" << __atomic_load_n(mappedFlag, __ATOMIC_ACQUIRE) << '\n';
                }
                std::_Exit(124);
            }
            std::this_thread::sleep_for(std::chrono::microseconds(100));
        }
        CUDA(rc);
    }
};

inline CUmodule loadProbe(const std::string& file, const std::string& cubin) {
    CUmodule module{};
    if (file.size() >= 6 && file.substr(file.size() - 6) == ".cubin") {
        CUDA(cuModuleLoad(&module, file.c_str()));
        return module;
    }
    std::ifstream input(file, std::ios::binary);
    std::string ptx{std::istreambuf_iterator<char>(input), {}};
    if (ptx.empty()) {
        std::cerr << "No PTX read from " << file << '\n';
        std::exit(2);
    }
    ptx.push_back('\0');
    char errors[8192]{};
    CUjit_option opts[]{CU_JIT_ERROR_LOG_BUFFER, CU_JIT_ERROR_LOG_BUFFER_SIZE_BYTES};
    void* values[]{errors, reinterpret_cast<void*>(sizeof errors)};
    CUlinkState link{};
    CUDA(cuLinkCreate(2, opts, values, &link));
    const CUresult linked = cuLinkAddData(link, CU_JIT_INPUT_PTX, ptx.data(), ptx.size(),
                                         file.c_str(), 0, nullptr, nullptr);
    if (linked != CUDA_SUCCESS) std::cerr << errors << '\n';
    CUDA(linked);
    void* image{};
    std::size_t size{};
    const CUresult completed = cuLinkComplete(link, &image, &size);
    if (completed != CUDA_SUCCESS) std::cerr << errors << '\n';
    CUDA(completed);
    std::ofstream dump(cubin, std::ios::binary);
    if (!dump.write(static_cast<const char*>(image), size)) {
        std::cerr << "Cannot write JIT cubin to " << cubin << '\n';
        std::exit(2);
    }
    CUDA(cuModuleLoadData(&module, image));
    CUDA(cuLinkDestroy(link));
    return module;
}
