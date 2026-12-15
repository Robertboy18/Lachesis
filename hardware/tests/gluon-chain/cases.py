#!/usr/bin/env python3
"""Generate the witness's row-major A/B binary16 words in launch order."""

from __future__ import annotations

from dataclasses import dataclass
from itertools import islice
from pathlib import Path
import argparse
import random
import struct

M = N = 64
K = 128
A_WORDS = M * K
B_WORDS = K * N
C_WORDS = M * N
AB = struct.Struct(f"<{A_WORDS + B_WORDS}H")
C = struct.Struct(f"<{C_WORDS}H")
SEED = 0xD150103A
DENSE_LAUNCHES = 64


@dataclass(frozen=True)
class Case:
    name: str
    inputs: bytes
    # Directed controls have a predetermined active output. The Lean oracle
    # computes the whole matrix, including these cells.
    cell: tuple[int, int] | None = None
    control: int | None = None


def directed():
    for i, j in [(0, 0), (17, 35)]:
        def row(name, terms, control=None):
            a = [0] * A_WORDS
            b = [0] * B_WORDS
            for k, x, y in terms:
                a[i * K + k] = x
                b[k * N + j] = y
            return Case(f"{name}-i{i}-j{j}", AB.pack(*a, *b), (i, j), control)

        for k in (0, 16, 64, 127):
            yield row(f"layout-k{k}", [(k, 0x3c00, 0x4000)], 0x4000)
            for side in ("a", "b"):
                for sign in (0, 0x8000):
                    small = 1 | sign
                    a, b = (small, 0x3c00) if side == "a" else (0x3c00, small)
                    suffix = "neg" if sign else "pos"
                    yield row(f"minsub-{side}-{suffix}-k{k}", [(k, a, b)])
        yield row("subnormal-products", [(k, 0x03ff, 0x03ff) for k in range(K)])

        for k in (16, 64, 112):
            large = [(0, 0x7800, 0x7800), (k, 0xf800, 0x7800)]
            yield row(f"cancel-only-k{k}", large, 0)
            for name, survivor in (("window25", 0x5000), ("window26", 0x4c00)):
                small = [(k + 1, survivor, 0x3c00)]
                yield row(f"{name}-k{k}", large + small)
                yield row(f"survivor-{name}-k{k}", small, survivor)

        yield row("many-small-terms", [(0, 0x7800, 0x7800)] +
                  [(k, 0x57ff, 0x3c00) for k in range(1, 127)] +
                  [(127, 0xf800, 0x7800)])
        large = [(0, 0x7800, 0x7800), (112, 0xf800, 0x7800)]
        at_max = [(113, 0x7bff, 0x3c00)]
        at_midpoint = at_max + [(114, 0x4c00, 0x3c00)]
        yield row("overflow-midpoint", large + at_midpoint)
        yield row("max-finite-control", at_max, 0x7bff)
        yield row("overflow-control", at_midpoint, 0x7c00)


def normal(rng, low, high):
    return ((rng.getrandbits(1) << 15) |
            ((rng.randrange(low, high + 1) + 15) << 10) |
            rng.getrandbits(10))


def normal_range(rng, launch):
    a, b = [0] * A_WORDS, [0] * B_WORDS
    ceilings = [(e, min(15, 6 - e)) for e in range(-14, 16)]
    ceilings += [(y, x) for x, y in ceilings]
    for k in range(K):
        a_max, b_max = ceilings[(k + launch) % len(ceilings)]
        for i in range(M):
            a[i * K + k] = normal(rng, a_max if i == 0 else -14, a_max)
        for j in range(N):
            b[k * N + j] = normal(rng, b_max if j == 0 else -14, b_max)
    return a, b


def subnormal_range(rng, _launch):
    def word():
        if rng.getrandbits(2) == 0:
            return normal(rng, -14, 3)
        return (rng.getrandbits(1) << 15) | rng.randrange(1, 1024)
    return [word() for _ in range(A_WORDS)], [word() for _ in range(B_WORDS)]


def mirrored_products(rng, launch):
    a, b = normal_range(rng, launch)
    # A large tile and its sign mirror straddle the A/B TMA refill. Odd
    # launches move the mirror to the last MMA to lengthen the live-D chain.
    mirror = 64 if launch % 2 == 0 else 112
    for k in range(16):
        for i in range(M):
            x = normal(rng, 8, 15)
            a[i * K + k], a[i * K + mirror + k] = x, x ^ 0x8000
        for j in range(N):
            y = normal(rng, 8, 15)
            b[k * N + j] = b[(mirror + k) * N + j] = y
    return a, b


def cases():
    yield from directed()
    for index, (name, generate) in enumerate([
        ("normal", normal_range), ("subnormal", subnormal_range),
        ("mirrored", mirrored_products),
    ]):
        rng = random.Random(SEED + index)
        for launch in range(DENSE_LAUNCHES):
            a, b = generate(rng, launch)
            yield Case(f"dense-{name}-{launch:02d}", AB.pack(*a, *b))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("inputs", type=Path)
    parser.add_argument("--limit", type=int)
    args = parser.parse_args()
    rows = cases() if args.limit is None else islice(cases(), args.limit)
    with args.inputs.open("xb") as out:
        for row in rows:
            out.write(row.inputs)


if __name__ == "__main__":
    main()
