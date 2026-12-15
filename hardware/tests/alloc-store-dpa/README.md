# alloc-store-dpa — does the paired tcgen05 allocation's hand-over order a pre-alloc store before a post-alloc load?

Run R5 for the paired-CTA design's **D-PA** reading: that the `cta_group::2`
allocation's hand-over (the even CTA's `UTCATOMSWS.2CTA.FIND_AND_SET` handing the
base to the odd CTA through a hidden mbarrier, T294) acts as a cluster release and
acquire, so everything the even CTA did before its paired `alloc` is ordered before
everything the odd CTA does after its own. The witness is `alloc_store_dpa`: the
even CTA stores `X` into the odd CTA's shared memory then allocates paired; the odd
CTA allocates paired then loads `X`. Both are synchronized **before** with
`barrier.cluster`, which is *before* the store, so only the hand-over could order
`X`'s store before its load. Behind this is [tcgen05-alloc.md](../../index/tcgen05-alloc.md).

## The two arms (`alloc_store_dpa.cu`)

A cluster of two CTAs (rank 0 even, rank 1 odd), one warp each; `X` is a word in the
odd CTA's shared memory, written remotely by the even CTA via `mapa.shared::cluster`.
Each trial, after the odd resets `X = 0` (stale marker) and a `barrier.cluster`:

- **REAL** (mode 0): even thread 0 stores `X_odd = tag`; the warp runs
  `tcgen05.alloc.cta_group::2`; the odd warp's `alloc` waits for the even's hand-over;
  the odd thread 0 then loads `X`. Fresh = it read the trial's `tag`; stale = it read
  the reset (or an old tag). Then both free and `barrier.cluster`.
- **CAL** (mode 1, spin `S`): **no paired allocation**. The even stores `X_odd = tag`;
  the odd spins `S` cycles then loads `X`. The only synchronization is the pre-barrier,
  which is before the store, so the store→load race is open. The spin places the odd's
  load at a chosen elapsed time, so a spin matched to REAL's odd-load time is a
  delay-matched control: if it goes stale where REAL does not, the hand-over's **order**
  (not elapsed time) closed the window.

The odd records, per trial, whether the load was stale and the clock offset of the
load from a common post-barrier start (`dclk`), so REAL's timing can be matched.

`alloc_store_dpa_v2.cu` repeats both arms with a **weak** store
(`st.weak.shared::cluster`, which lowers to plain `ST.E` rather than the relaxed
store's self-draining `ST.E.STRONG.GPU`) and an optional even-side backlog of weak
remote stores, to try to keep `X` buffered past the allocation's latency.

## Rebuild and rerun

```sh
OUT=./out N=100000 TAG=13.3 BIN=./alloc_store_dpa.bin bash ./drive.sh   # one board-held GPU
```

`drive.sh` runs REAL then CAL over a spin sweep. Compile with
`nvcc -gencode arch=compute_103a,code=sm_103a` (tcgen05 needs the accelerated arch).
`alloc_store_dpa.cu` takes `mode spin trials`; the v2 adds a `backlog` argument.

## What the record found

The window exists (CAL at spin 0 went stale, up to 99.995% under ptxas 12.9), but the
even's remote store lands within ~256–512 cycles — inside the paired allocation's
~614–1561-cycle latency — so REAL's load is fresh by elapsed time, and a delay-matched
CAL is also fresh. REAL was never stale (0 of 100,000 per arm), so D-PA certifies
nothing the B300 broke, but its order is not separated from delay (HW0 cal., delay?).
See [T1545](../../b300-2026-12-11/T1545/README.md).
