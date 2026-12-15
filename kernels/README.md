# Kernels

This folder holds the PTX kernels Lachesis reads. There are three kinds: production kernels, compiled from open-source GPU libraries; small toy kernels, each built around one pattern; and broken copies, each carrying one defect. Each `.ptx` file is the exact text the front end reads, with any edits applied.

The theorems about a kernel concern its file here, edits included, not the upstream kernel. Comments elsewhere cite a kernel's line as `K:name:line`, line `line` of `name.ptx` here. The edits are small and each has its reason in the index. Some add fences or waits where PTX, or the model's stricter reading of it, needs an order the code does not state. Others change nothing the claims speak of or spell out a reading, for example by dropping `.uni` from branches, cache hints, sleeps, prefetches and `printf` calls, writing `.rn` on unmarked floating-point operations, raising a shared variable's alignment, or moving the target from `sm_100a` to `sm_103a` (the B300).

## The index

[index.json](index.json) has one entry for each file. Its main fields:

- `id`, `file`, and `entry`, the kernel's entry name in the module.
- `sha256`, the SHA-256 of the file as it stands here, edits applied.
- for a production kernel, `source` or `note`, or both: where the PTX came from, as recorded: the upstream repository, commit, license, kernel and compiler.
- `kind`: `production`, `toy` or `negative` (a broken copy).
- `mechanisms`: the PTX features and patterns the kernel uses.
- `edits`: each change to the captured text, with its name, its `reason` (with PTX citations and, where measured, its cost), the number of `sites` and, for most, the `patches` as old and new text.
- `expect`, where recorded: whether the front end should decode the kernel (`lowers`) or refuse it by name (`refused`).
- `verdict`: for a toy kernel or a broken copy, the verdict it should receive: `proved` or the property proved, `refused`, or the defect, for example `race`, `deadlock` or `wrong-output`.
- `variant`, for a broken copy, the kernel it breaks, and `reduces`, for a toy kernel or its copy, the production kernel whose pattern it reduces, which need not be in this folder.
- `central`: the production kernels `lake exe frontcorpus` decodes to check the front end, apart from any that `Lachesis/Tools/Corpus.lean` expects refused by name.

After the entries, `coverage` lists for each mechanism, instruction and kind of output the kernels that exercise it.
