#!/usr/bin/env python3
"""MINITWIN1: compile the Triton and Gluon central kernels' mini twins to PTX, offline (no GPU, driver, torch or launch).

Only each tutorial's @triton.jit / @gluon.jit functions are taken, by AST (a `triton.jit(launch_metadata=...)` decorator
loses its arguments), and executed in a fixed scope, so none of the tutorials' module code runs; the corpus captured the
full kernels the same way (CAP1 build.py; m1prime gluon_compile.py). Sources are copied unchanged into py/src/:
  triton-c01b6774-05-layer-norm.py        triton-lang/triton v3.8.0 (c01b6774) python/tutorials/05-layer-norm.py
  triton-c01b6774-09-persistent-matmul.py triton-lang/triton v3.8.0 (c01b6774) python/tutorials/09-persistent-matmul.py
  gluon-06-tcgen05-v3.7.1.py              Triton 3.7.1's Gluon tutorial 06 (the corpus capture's source, sha256 8b31fb70...)
Twins (each knob changed from the corpus capture is named; recorded edits are replayed by `tools/kernels.py` after compilation):
  d06-triton-ln-bwd-lock   _layer_norm_bwd_dx_fused, BLOCK_SIZE_N 1024 -> 64, num_warps 8 -> 2 (two warps keep the
                           cross-warp shared-memory reduction and its bar.sync), GROUP_SIZE_M 64 kept, sm_90a.
  triton-descriptor-sm100  matmul_kernel_descriptor_persistent, BLOCK_SIZE_N 128 -> 16, num_stages 3 -> 2, NUM_SMS 148 -> 1
                           (with M=128, N=32, K=192 so tutorial `min(NUM_SMS, cdiv(M, BM) * cdiv(N, BN))` gives 1 CTA running
                           two persistent tiles of 3 k-tiles); BLOCK_SIZE_M 128, BLOCK_SIZE_K 64, GROUP_SIZE_M 8,
                           WARP_SPECIALIZE, FLATTEN, 4 warps and `.maxnreg 256` kept.
  gluon-pipelined          blocked_matmul_pipelined_kernel, descriptor blocks 64x64 -> A 64x64, B 64x16, C 64x16 (N only).
  gluon-blocked-matmul     blocked_matmul_kernel, A/B/C descriptor blocks 64x64, TRANSPOSE_B false and 4 warps; M=N=64,
                           K=128 keeps the two-tile refill.
Usage: python3 -I -B triton_twins.py <py dir> <out dir> <case> [<case> ...]; TWIN_CC (default 103) is the sm100 target's
compute capability (d06 targets sm_90a unless TWIN_CC_D06 overrides). Writes <out>/<case>.ptx and <out>/<case>.json
(versions, signature, constexprs, metadata, and launch geometry emitted from Triton metadata + tutorial host formulas).
The d06 Triton case wants Triton 3.9.0, the descriptor case Triton 3.8.0, and the Gluon cases Triton 3.7.1 (the corpus's
versions); another version is recorded and warned about, not refused."""
import ast
import hashlib
import json
import os
import sys
from pathlib import Path

import triton
from triton.backends.compiler import GPUTarget

PY = Path(sys.argv[1]).resolve()
OUT = Path(sys.argv[2])
CC = int(os.environ.get('TWIN_CC', '103'))
CC_D06 = int(os.environ.get('TWIN_CC_D06', '90'))
SWIZZLE_NAMES = {0: 'none', 1: '32B', 2: '64B', 3: '128B'}


def cdiv(a, b):
    return (a + b - 1) // b


def jit_functions(path, decorator_module):
    """The tutorial's jit functions, decorators reduced to a bare `<module>.jit`."""
    tree = ast.parse(path.read_text(), filename=str(path))
    keep = []
    for n in tree.body:
        if not isinstance(n, ast.FunctionDef):
            continue
        for d in n.decorator_list:
            f = d.func if isinstance(d, ast.Call) else d
            if isinstance(f, ast.Attribute) and isinstance(f.value, ast.Name) and f.value.id == decorator_module and f.attr == 'jit':
                n.decorator_list = [f]
                keep.append(n)
                break
    return ast.fix_missing_locations(ast.Module(body=keep, type_ignores=[]))


def triton_case(src, fn_name, signature, constexprs, options, want, cc, launch_builder):
    import triton.language as tl
    from triton.compiler import ASTSource
    path = PY / 'src' / src
    scope = dict(__name__='twin_' + fn_name, __file__=str(path), triton=triton, tl=tl)
    exec(compile(jit_functions(path, 'triton'), str(path), 'exec'), scope)
    fn = scope[fn_name]
    if set(fn.arg_names) != set(signature) | set(constexprs):
        raise ValueError('signature and constexprs do not partition the arguments ' + str(fn.arg_names))
    compiled = triton.compile(ASTSource(fn, signature=signature, constexprs=constexprs),
                              target=GPUTarget('cuda', cc, 32), options=options)
    return path, compiled, dict(want=want, cc=cc, signature=signature, constexprs=constexprs, launch_builder=launch_builder)


def gluon_case(fn_name, blocks, extra_sig, constexprs, options, shapes, grid_fn):
    from triton.experimental import gluon
    from triton.experimental.gluon import language as gl
    from triton.experimental.gluon._runtime import GluonASTSource
    from triton.experimental.gluon.language.nvidia.blackwell import (
        TensorMemoryLayout, allocate_tensor_memory, get_tmem_reg_layout, tma, mbarrier, tcgen05_mma, tcgen05_commit,
        fence_async_shared)
    path = PY / 'src' / 'gluon-06-tcgen05-v3.7.1.py'
    scope = dict(__name__='twin_' + fn_name, __file__=str(path), triton=triton, gluon=gluon, gl=gl,
                 TensorMemoryLayout=TensorMemoryLayout, allocate_tensor_memory=allocate_tensor_memory,
                 get_tmem_reg_layout=get_tmem_reg_layout, tma=tma, mbarrier=mbarrier, tcgen05_mma=tcgen05_mma,
                 tcgen05_commit=tcgen05_commit, fence_async_shared=fence_async_shared)
    exec(compile(jit_functions(path, 'gluon'), str(path), 'exec'), scope)

    def desc(shape):
        layout = gl.NVMMASharedLayout.get_default_for(shape, gl.float16)
        return f"tensordesc<fp16[{shape[0]}, {shape[1]}],{layout!r}>"
    signature = {name: desc(shape) for name, shape in blocks.items()}
    signature.update(extra_sig)
    compiled = triton.compile(GluonASTSource(scope[fn_name], signature=signature, constexprs=constexprs),
                              target=GPUTarget('cuda', CC, 32), options=options)

    def launch_builder(md):
        entry = md['name']
        td_meta = md['tensordesc_meta']
        buffers, params, tensor_maps = [], {}, []
        for idx, (arg_name, buf_name) in enumerate((('a_desc', 'a_buf'), ('b_desc', 'b_buf'), ('c_desc', 'c_buf'))):
            tm = td_meta[idx]
            s0, s1 = shapes[arg_name]
            elem_size = tm['elem_size']
            b0, b1 = tm['block_size']
            buffers.append(dict(name=buf_name, size_bytes=s0 * s1 * elem_size, align=128))
            base_param = idx * 5
            # Triton nvidia/driver.py make_tensordesc_arg: [cu_tensor_map, *shape, *strides] with row-major strides [s1, 1].
            params[f'{entry}_param_{base_param + 1}'] = s0
            params[f'{entry}_param_{base_param + 2}'] = s1
            params[f'{entry}_param_{base_param + 3}'] = s1
            params[f'{entry}_param_{base_param + 4}'] = 1
            tensor_maps.append(dict(
                location=dict(space='param', symbol=f'{entry}_param_{base_param}', offset=0),
                global_symbol=buf_name,
                elem_bits=elem_size * 8,
                dims=[s1, s0],
                strides_bytes=[s1 * elem_size],
                box=[b1, b0],
                elem_strides=[1, 1],
                swizzle=SWIZZLE_NAMES[tm['swizzle']],
                interleave='none',
                oob_fill='zero',
            ))
        buffers.append(dict(name='scr0', size_bytes=max(1024, md.get('global_scratch_size') or 0), align=128))
        buffers.append(dict(name='scr1', size_bytes=max(1024, md.get('profile_scratch_size') or 0), align=128))
        params[f'{entry}_param_15'] = dict(addr_of='scr0')
        params[f'{entry}_param_16'] = dict(addr_of='scr1')
        gx, gy = grid_fn()
        return dict(
            buffers=buffers,
            launch=dict(
                grid=[gx, gy, 1],
                block=[md['num_warps'] * md['warp_size'], 1, 1],
                dyn_shared_bytes=md['shared'],
                params=params,
                device=dict(arch=f'sm_{CC}a', sm_count=148),
                cluster=[md.get('num_ctas', 1), 1, 1],
                tensor_maps=tensor_maps,
            ),
        )

    return path, compiled, dict(want='3.7.1', cc=CC, signature=signature, constexprs=constexprs, launch_builder=launch_builder)


def _descriptor_launch(md):
    entry = md['name']
    M, N, K = 128, 32, 192
    BM, BN, NUM_SMS = 128, 16, 1
    # Tutorial 09-persistent-matmul.py:593: grid = (min(NUM_SMS, cdiv(M, BM) * cdiv(N, BN)),)
    gx = min(NUM_SMS, cdiv(M, BM) * cdiv(N, BN))
    scr_align = max(128, md.get('global_scratch_align') or 128)
    scr_bytes = gx * (md.get('global_scratch_size') or 384)
    return dict(
        buffers=[
            dict(name='a_buf', size_bytes=M * K * 2, align=128),
            dict(name='b_buf', size_bytes=N * K * 2, align=128),
            dict(name='c_buf', size_bytes=M * N * 2, align=128),
            dict(name='tmap_scr', size_bytes=scr_bytes, align=scr_align),
            dict(name='prof_scr', size_bytes=max(1024, md.get('profile_scratch_size') or 0), align=128),
        ],
        launch=dict(
            grid=[gx, 1, 1],
            block=[md['num_warps'] * md['warp_size'], 1, 1],
            dyn_shared_bytes=md['shared'],
            params={
                f'{entry}_param_0': dict(addr_of='a_buf'),
                f'{entry}_param_1': dict(addr_of='b_buf'),
                f'{entry}_param_2': dict(addr_of='c_buf'),
                f'{entry}_param_3': M,
                f'{entry}_param_4': N,
                f'{entry}_param_5': K,
                f'{entry}_param_6': dict(addr_of='tmap_scr'),
                f'{entry}_param_7': dict(addr_of='prof_scr'),
            },
            device=dict(arch=f'sm_{CC}a', sm_count=148),
            cluster=[md.get('num_ctas', 1), 1, 1],
        ),
    )


def _d06_launch(md):
    entry = md['name']
    M, N = 2, 64
    return dict(
        buffers=[dict(name=f'b{i}', size_bytes=8192, align=128) for i in range(9)] + [
            dict(name='b11', size_bytes=1024, align=128),
            dict(name='b12', size_bytes=1024, align=128),
        ],
        launch=dict(
            grid=[M, 1, 1],
            block=[md['num_warps'] * md['warp_size'], 1, 1],
            dyn_shared_bytes=max(32, md['shared']),
            params={
                **{f'{entry}_param_{i}': dict(addr_of=f'b{i}') for i in range(9)},
                f'{entry}_param_9': N,
                f'{entry}_param_10': N,
                f'{entry}_param_11': dict(addr_of='b11'),
                f'{entry}_param_12': dict(addr_of='b12'),
            },
            device=dict(arch=f'sm_{CC_D06}a', sm_count=148),
        ),
    )


CASES = {
    'd06-triton-ln-bwd-lock': lambda: triton_case(
        'triton-c01b6774-05-layer-norm.py', '_layer_norm_bwd_dx_fused',
        dict(DX='*fp16', DY='*fp16', DW='*fp16', DB='*fp16', X='*fp16', W='*fp16', Mean='*fp32', Rstd='*fp32',
             Lock='*i32', stride='i32', N='i32'),
        dict(GROUP_SIZE_M=64, BLOCK_SIZE_N=64), dict(num_warps=2), want='3.9.0', cc=CC_D06,
        launch_builder=_d06_launch),
    'triton-descriptor-sm100': lambda: triton_case(
        'triton-c01b6774-09-persistent-matmul.py', 'matmul_kernel_descriptor_persistent',
        dict(a_ptr='*fp16', b_ptr='*fp16', c_ptr='*fp16', M='i32', N='i32', K='i32'),
        dict(BLOCK_SIZE_M=128, BLOCK_SIZE_N=16, BLOCK_SIZE_K=64, GROUP_SIZE_M=8, EPILOGUE_SUBTILE=False, NUM_SMS=1,
             WARP_SPECIALIZE=True, FLATTEN=True), dict(num_warps=4, num_stages=2), want='3.8.0', cc=CC,
        launch_builder=_descriptor_launch),
    'gluon-pipelined': lambda: gluon_case(
        'blocked_matmul_pipelined_kernel', dict(a_desc=[64, 64], b_desc=[64, 16], c_desc=[64, 16]),
        dict(num_warps='constexpr'), dict(num_warps=4), dict(num_warps=4),
        shapes=dict(a_desc=(128, 192), b_desc=(192, 16), c_desc=(128, 16)),
        grid_fn=lambda: (cdiv(128, 2 * 64), cdiv(16, 16))),
    'gluon-blocked-matmul': lambda: gluon_case(
        'blocked_matmul_kernel', dict(a_desc=[64, 64], b_desc=[64, 64], c_desc=[64, 64]),
        dict(TRANSPOSE_B='constexpr', num_warps='constexpr'), dict(TRANSPOSE_B=False, num_warps=4), dict(num_warps=4),
        shapes=dict(a_desc=(64, 128), b_desc=(128, 64), c_desc=(64, 64)),
        grid_fn=lambda: (cdiv(64, 64), cdiv(64, 64))),
}

OUT.mkdir(parents=True, exist_ok=True)
failed = False
for case in sys.argv[3:]:
    try:
        path, compiled, info = CASES[case]()
        ptx = compiled.asm['ptx']
        (OUT / f'{case}.ptx').write_text(ptx)
        md = compiled.metadata._asdict()
        emitted = info['launch_builder'](md)
        rec = dict(case=case, triton=triton.__version__, triton_wanted=info['want'], target=f"cuda:{info['cc']}:32",
                   source=path.name, source_sha256=hashlib.sha256(path.read_bytes()).hexdigest(),
                   signature=info.get('signature'), constexprs=info.get('constexprs'), name=md.get('name'),
                   num_warps=md.get('num_warps'), warp_size=md.get('warp_size'), num_ctas=md.get('num_ctas'),
                   shared=md.get('shared'), global_scratch_size=md.get('global_scratch_size'),
                   tmem_size=md.get('tmem_size'), tensordesc_meta=md.get('tensordesc_meta'),
                   emitted_spec=emitted, recorded_edits=[])
        (OUT / f'{case}.json').write_text(json.dumps(rec, indent=1, default=str) + '\n')
        warn = '' if triton.__version__ == info['want'] else f' (WARNING: Triton {triton.__version__}, corpus used {info["want"]})'
        print(f'{case} ok: {ptx.count(chr(10))} lines, entry {md.get("name")}, raw PTX{warn}', flush=True)
    except Exception as e:
        failed = True
        print(f'{case} FAILED: {type(e).__name__}: {str(e)[:400]}', flush=True)
sys.exit(1 if failed else 0)
