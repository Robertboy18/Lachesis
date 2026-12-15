"""Generate one PTX entry per overlap trial and its manifest for harness.cpp."""

import argparse
from dataclasses import dataclass
from itertools import product
from pathlib import Path


PATTERNS = ((0x11223344, 0x55667788, 0x192A3B4C, 0x5D6E7F80),
            (0xD1C2B3A4, 0x95867768, 0xDEADBEEF, 0xC0DEC0DE))


@dataclass(frozen=True)
class Access:
    suffix: str
    width: int
    offset: int

    def operand(self, stem):
        if self.suffix == "u64":
            return f"%{stem}64"
        if self.width == 4:
            return f"%{stem}0"
        return "{" + ", ".join(f"%{stem}{i}" for i in range(self.width // 4)) + "}"


SCALAR = (Access("u32", 4, 4), Access("u64", 8, 0))
VECTOR = (Access("v2.b32", 8, 8), Access("v4.b32", 16, 0))


@dataclass(frozen=True)
class Row:
    name: str
    mode: str
    space: str
    cross: bool
    qualifiers: tuple
    pair: tuple
    runtime_offset: bool = False
    control: bool = False

    @property
    def offset(self):
        return max(access.offset for access in self.pair)

    @property
    def data(self):
        return "%data" if self.space == "global" else "%local_data"

    def address(self, access):
        if not access.offset:
            return self.data
        if self.runtime_offset:
            return "%other" if self.space == "global" else "%local_other"
        return f"{self.data}+{access.offset}"

    def memory(self, op, access, stem, position):
        scope = "gpu" if self.space == "global" else "cta"
        qualifier = {"plain": "", "volatile": ".volatile", "relaxed": f".relaxed.{scope}"}[self.qualifiers[position]]
        addr, operand = "[" + self.address(access) + "]", access.operand(stem)
        operands = (addr, operand) if op == "st" else (operand, addr)
        return f"{op}{qualifier}.{self.space}.{access.suffix} {', '.join(operands)};"

    def manifest(self):
        memory = [0] * 4
        operations = ("st", "ld") if self.mode == "mp" else self.mode.split("_")
        for i, (op, access) in enumerate(zip(operations, self.pair)):
            start, count = access.offset // 4, access.width // 4
            if op == "st":
                memory[start:start + count] = PATTERNS[i][:count]
            else:
                expected = memory[start:start + count]
                break
        else:
            expected = memory
        if self.mode == "vis":
            expected = [0] * 4
        fields = (self.name, self.mode, self.space, int(self.cross), self.offset,
                  len(expected), *expected, *([0] * (4 - len(expected))))
        return " ".join(map(str, fields))


def rows():
    qualifiers = ("plain", "volatile", "relaxed")
    for space in ("global", "shared"):
        for kind, (narrow, wide) in (("scalar", SCALAR), ("vector", VECTOR)):
            for first, second, direction in ((narrow, wide, "narrow_first"), (wide, narrow, "wide_first")):
                for left, right in product(qualifiers, repeat=2):
                    qualifier = left if left == right else f"{left}_{right}"
                    for mode in ("st_ld", "ld_st", "st_st"):
                        for address in ("immediate", "register"):
                            name = f"{space}_{kind}_{direction}_{qualifier}_{mode}_{address}"
                            yield Row(name, mode, space, False, (left, right), (first, second), address == "register")
                for qualifier in qualifiers:
                    yield Row(f"{space}_{kind}_{direction}_{qualifier}_vis", "vis", space,
                              space == "global", (qualifier, "volatile"), (first, first), True)
    for space, cross, place in (("shared", False, "shared_cta"), ("global", False, "global_cta"),
                                ("global", True, "global_xcta")):
        for direction, pair in (("narrow_first", SCALAR), ("wide_first", SCALAR[::-1])):
            for control, flag in ((True, "relaxed_flag"), (False, "release_acquire")):
                yield Row(f"mp_{place}_{direction}_{flag}", "mp", space, cross, ("plain", "plain"), pair,
                          control=control)


def mark(line):
    return f".loc 1 {line} 0"


def store_values(stem, access, words):
    values = [f"mov.b32 %{stem}{i}, {value};" for i, value in enumerate(words[:access.width // 4])]
    if access.suffix == "u64":
        values.append(f"mov.b64 %{stem}64, {{%{stem}0, %{stem}1}};")
    return values


def result(access, dst="%writer_out"):
    if access.suffix == "u64":
        yield "mov.b64 {%r0, %r1}, %r64;"
    for i in range(access.width // 4, 4):
        yield f"mov.b32 %r{i}, 0;"
    yield f"st.global.v4.b32 [{dst}], {{%r0, %r1, %r2, %r3}};"
    yield f"st.global.u32 [{dst}+16], 1;"


def start(row):
    yield from """
.reg .pred %p, %peer;
.reg .u32 %thread, %group, %lane, %warp, %rank, %lane_bytes, %out_bytes, %offset;
.reg .u32 %local_data, %local_other, %local_flag, %sm, %count, %flag_word, %nonce;
.reg .b32 %a<4>, %b<4>, %r<4>;
.reg .u64 %arena, %out, %gate, %flag, %data, %other, %writer_out, %reader_out;
.reg .u64 %pre, %post, %elapsed, %start, %last_stale, %fresh;
.reg .b64 %a64, %b64, %r64;
.loc 1 1 0
ld.param.u64 %arena, [arena];
ld.param.u64 %out, [out];
ld.param.u64 %gate, [gates];
ld.param.u32 %nonce, [nonce];
cvta.to.global.u64 %arena, %arena;
cvta.to.global.u64 %out, %out;
cvta.to.global.u64 %gate, %gate;
mov.u32 %thread, %tid.x;
mov.u32 %group, %ctaid.x;
and.b32 %lane, %thread, 31;
shr.u32 %warp, %thread, 5;
shl.b32 %lane_bytes, %lane, 7;
shl.b32 %out_bytes, %lane, 6;
""".strip().splitlines()
    if row.cross:
        yield "and.b32 %rank, %group, 1;"
        yield "shr.u32 %group, %group, 1;"
    else:
        yield "mov.u32 %rank, 0;"
    yield from """
mad.wide.u32 %data, %group, 8192, %arena;
cvt.u64.u32 %elapsed, %lane_bytes;
add.u64 %data, %data, %elapsed;
add.u64 %flag, %data, 4096;
mad.wide.u32 %writer_out, %group, 2048, %out;
cvt.u64.u32 %elapsed, %out_bytes;
add.u64 %writer_out, %writer_out, %elapsed;
add.u64 %reader_out, %writer_out, 32;
""".strip().splitlines()
    if row.space == "shared":
        yield from """
mov.u32 %local_data, scratch;
add.u32 %local_data, %local_data, %lane_bytes;
add.u32 %local_flag, %local_data, 4096;
setp.ne.u32 %p, %warp, 0;
@%p bra setup_done;
st.shared.v4.b32 [%local_data], {0, 0, 0, 0};
st.shared.u32 [%local_flag], 0;
setup_done:
bar.sync 0;
""".strip().splitlines()
    if row.runtime_offset:
        yield "ld.param.u32 %offset, [offset];"
        if row.space == "shared":
            yield "add.u32 %local_other, %local_data, %offset;"
        else:
            yield "cvt.u64.u32 %elapsed, %offset;"
            yield "add.u64 %other, %data, %elapsed;"
    if row.mode == "mp":
        yield mark(204)
        # Read the initial data into the reader's cache before the trial rendezvous.
        role = "%rank, 1" if row.cross else "%warp, 1"
        yield f"setp.ne.u32 %p, {role};"
        yield "@%p bra warm_done;"
        if row.cross:
            yield "setp.ne.u32 %p, %warp, 0;"
            yield "@%p bra warm_done;"
        yield row.memory("ld", row.pair[1], "r", 1)
        if row.pair[1].suffix == "u64":
            yield "setp.ne.u64 %p, %r64, 0;"
        else:
            yield "setp.ne.u32 %p, %r0, 0;"
        # A broken prefill leaves the row short, and the host rejects missing trials.
        yield "@%p st.global.u32 [%reader_out+24], 1;"
        yield "warm_done:"
        yield mark(1)
    if row.cross:
        yield from """
bar.sync 0;
setp.ne.u32 %p, %thread, 0;
@%p bra cta_start;
mad.wide.u32 %gate, %group, 4, %gate;
red.relaxed.gpu.global.add.u32 [%gate], 1;
mov.u64 %pre, %globaltimer;
gate_poll:
ld.relaxed.gpu.global.u32 %count, [%gate];
setp.ge.u32 %p, %count, 2;
@%p bra cta_start;
mov.u64 %post, %globaltimer;
sub.u64 %elapsed, %post, %pre;
setp.lt.u64 %p, %elapsed, 5000000;
@%p bra gate_poll;
st.global.u32 [%writer_out+24], 1;
cta_start:
""".strip().splitlines()
    yield "bar.sync 0;"
    yield "setp.ge.u32 %p, %warp, 2;"
    yield "@%p bra flood;"
    if row.cross:
        yield "setp.ne.u32 %p, %warp, 0;"
        yield "@%p bra finish;"
        yield "setp.ne.u32 %peer, %rank, 0;"
    else:
        yield "setp.ne.u32 %peer, %warp, 0;"
    yield "@%peer bra reader;"


def spin_writer():
    # Rotate lane delays across launches to vary the probe/flood phase.
    return """
add.u32 %count, %lane, %nonce;
and.b32 %count, %count, 31;
shl.b32 %count, %count, 4;
cvt.u64.u32 %elapsed, %count;
mov.u64 %pre, %clock64;
delay:
mov.u64 %post, %clock64;
sub.u64 %post, %post, %pre;
setp.lt.u64 %p, %post, %elapsed;
@%p bra delay;
""".strip().splitlines()


def same_thread(row):
    first, second = row.pair
    yield from spin_writer()
    for i, (operation, access) in enumerate(zip(row.mode.split("_"), row.pair)):
        if operation == "st":
            yield from store_values("ab"[i], access, PATTERNS[i])
    yield mark(101)
    yield row.memory(row.mode[:2], first, "a" if row.mode[:2] == "st" else "r", 0)
    yield mark(102)
    yield row.memory(row.mode[-2:], second, "b" if row.mode[-2:] == "st" else "r", 1)
    yield mark(103)
    if row.mode == "st_st":
        yield "st.global.u32 [%writer_out+16], 1;"
    else:
        yield from result(first if row.mode == "ld_st" else second)
    yield "bra finish;"
    yield "reader:"
    yield "bra finish;"


def message(row):
    first, second = row.pair
    flag_addr = "%flag" if row.space == "global" else "%local_flag"
    scope = "gpu" if row.cross else "cta"
    release, acquire = ("relaxed", "relaxed") if row.control else ("release", "acquire")
    yield from spin_writer()
    yield from store_values("a", first, PATTERNS[0])
    yield mark(201)
    yield row.memory("st", first, "a", 0)
    yield mark(202)
    yield f"st.{release}.{scope}.{row.space}.u32 [{flag_addr}], 1;"
    yield mark(203)
    if row.cross:
        yield "mov.u32 %sm, %smid;"
        yield "st.global.u32 [%writer_out+20], %sm;"
    yield "st.global.u32 [%writer_out+16], 1;"
    yield "bra finish;"
    yield "reader:"
    yield "mov.u32 %count, 0;"
    yield "poll_flag:"
    yield mark(211)
    yield f"ld.{acquire}.{scope}.{row.space}.u32 %flag_word, [{flag_addr}];"
    yield "setp.ne.u32 %p, %flag_word, 0;"
    yield "@%p bra flag_seen;"
    yield "add.u32 %count, %count, 1;"
    yield "setp.lt.u32 %p, %count, 2048;"
    yield "@%p bra poll_flag;"
    yield "bra finish;"
    yield "flag_seen:"
    yield mark(212)
    yield row.memory("ld", second, "r", 1)
    yield mark(213)
    if row.cross:
        yield "mov.u32 %sm, %smid;"
        yield "st.global.u32 [%reader_out+20], %sm;"
    yield from result(second, "%reader_out")
    yield "bra finish;"


def visibility(row):
    access = row.pair[0]
    yield from spin_writer()
    yield "mov.u32 %sm, %smid;"
    yield mark(300)
    yield "mov.u64 %pre, %globaltimer;"
    yield "cvt.u32.u64 %a0, %pre;"
    yield "or.b32 %a0, %a0, 1;"
    for i in range(1, access.width // 4):
        yield f"mov.b32 %a{i}, %a0;"
    if access.suffix == "u64":
        yield "mov.b64 %a64, {%a0, %a1};"
    yield mark(301)
    yield row.memory("st", access, "a", 0)
    yield mark(302)
    yield "mov.u64 %post, %globaltimer;"
    yield mark(303)
    yield "st.global.v2.u64 [%writer_out], {%pre, %post};"
    yield "st.global.u32 [%writer_out+20], %sm;"
    yield "st.global.u32 [%writer_out+16], 1;"
    yield "bra finish;"
    yield "reader:"
    yield "mov.u64 %last_stale, 0;"
    yield "mov.u32 %count, 0;"
    yield "sample:"
    yield mark(310)
    yield "mov.u64 %start, %globaltimer;"
    yield mark(311)
    yield f"ld.volatile.{row.space}.u32 %r0, [{row.address(access)}];"
    yield mark(312)
    yield "setp.ne.u32 %p, %r0, 0;"
    yield "@%p bra fresh;"
    yield "mov.u64 %last_stale, %start;"
    yield "add.u32 %count, %count, 1;"
    yield "setp.lt.u32 %p, %count, 2048;"
    yield "@%p bra sample;"
    yield "bra finish;"
    yield "fresh:"
    yield mark(313)
    yield "mov.u64 %fresh, %globaltimer;"
    yield "mov.u32 %sm, %smid;"
    yield "st.global.v2.u64 [%reader_out], {%last_stale, %fresh};"
    yield "st.global.u32 [%reader_out+20], %sm;"
    yield "st.global.u32 [%reader_out+16], 1;"
    yield "bra finish;"


def end(row):
    yield "flood:"
    yield mark(400)
    # Distinct slots for the two warps (and for each CTA of a pair); offset 16
    # is in the same 32-byte sector as the measured 4-, 8- and 16-byte accesses.
    yield "sub.u32 %count, %warp, 2;"
    yield "mad.lo.u32 %count, %rank, 2, %count;"
    yield "mad.lo.u32 %count, %count, 16, 16;"
    if row.space == "shared":
        yield "add.u32 %local_other, %local_data, %count;"
        addr = "%local_other"
    else:
        yield "cvt.u64.u32 %elapsed, %count;"
        yield "add.u64 %other, %data, %elapsed;"
        addr = "%other"
    yield "mov.u32 %count, 64;"
    yield "flood_loop:"
    yield '.pragma "nounroll";'
    yield f"st.volatile.{row.space}.v4.u32 [{addr}], {{%count, %count, %count, %count}};"
    yield "sub.u32 %count, %count, 1;"
    yield "setp.ne.u32 %p, %count, 0;"
    yield "@%p bra flood_loop;"
    yield "finish:"
    if row.mode == "st_st" and row.space == "shared":
        yield "bar.sync 0;"
        yield "setp.ne.u32 %p, %warp, 1;"
        yield "@%p bra done;"
        yield mark(401)
        yield "ld.volatile.shared.v4.b32 {%r0, %r1, %r2, %r3}, [%local_data];"
        yield from result(Access("v4.b32", 16, 0), "%reader_out")
        yield "done:"
    yield "ret;"


def entry(row):
    params = ".param .u64 arena, .param .u64 out, .param .u64 gates, .param .u32 offset, .param .u32 nonce"
    yield f".visible .entry {row.name}({params})"
    yield "{"
    body = {"mp": message, "vis": visibility}.get(row.mode, same_thread)
    for instructions in (start, body, end):
        yield from ("    " + line for line in instructions(row))
    yield "}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("arch")
    parser.add_argument("out", type=Path)
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    matrix = list(rows())
    header = f'.version 8.8\n.target {args.arch}\n.address_size 64\n.file 1 "overlap-order.ptx"'
    shared = ".shared .align 128 .b8 scratch[8192];"
    ptx = "\n\n".join((header, shared, *("\n".join(entry(row)) for row in matrix)))
    (args.out / "overlap.ptx").write_text(ptx + "\n")
    (args.out / "rows.txt").write_text("\n".join(row.manifest() for row in matrix) + "\n")


if __name__ == "__main__":
    main()
