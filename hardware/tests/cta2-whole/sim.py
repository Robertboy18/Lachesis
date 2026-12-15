"""A protocol simulation of the odd ring's relay as edit.py writes it into the captured kernel. Read README.md first.
Usage: python3 -I -B sim.py [seeds]   (default 200 random schedules per arm and tile list)

It models the ring words of both CTAs and the roles that touch them, at the kernel's protocol, not its code:
- each producer (both CTAs), per tile, fills K0, Q0, Q1, V0, then Kj, Vj for j < n (K:402-662): it waits its own
  EMPTY word at the parity the kernel tracks (KV: starting 1, flipped when the stage index wraps; Q: starting 1,
  flipped per tile), the even one arms FULL (its expect_tx), and each CTA's copy lands on the even CTA's FULL some
  time later; after its last tile it waits the six KV EMPTY words and Q1's (K:712-820);
- the MMA warp (even CTA) waits each fill's FULL in that order and, some time after, its commit arrives on both CTAs'
  EMPTY word of the KV stage; Q0's and Q1's EMPTY words get the tile's commit after its last fill (K:1460, K:1465);
- an mbarrier phase completes when its count of arrivals is reached (FULL: the expect_tx arrive and both copies), and a
  parity wait passes once the phase of that parity has completed (a fresh word passes parity 1);
- G1 (edit.py's counters and guards): the even producer's elected lane, at each fill, waits FULL at the EMPTY wait's
  parity (E-reacquire) and relays to the odd CTA's EMPTY word when the fill counter passes the guard (KV: more than
  six fills begun; Q0: a tile done; Q1: more than one Q1 begun), and the drain relays each filled stage's last fill
  and Q1's; the odd EMPTY words count two. G4: a relay warp waits every fill's FULL in the producer's order and relays
  KV and Q1 fills at once, Q0's at the next tile's start; the producer keeps E-reacquire's wait, no relays.
- HWCTA6's arms: G7 is G1 with each relay a fence and a .relaxed.cluster arrive, the same protocol; F is G1's fences
  without its arrives or counts, E's protocol. G8 relays in pairs at each K fill, after E-reacquire's wait: it also
  waits the next stage's FULL (the V fill's stage) at its parity, and relays the K and V stages' previous fills (more
  than six KV fills begun: a K fill is an odd-numbered one, so the pair's stages were both filled before or neither),
  and at K0 Q0's and Q1's (a tile done), after waiting their FULL; the Q, V0 and Vj fills keep E's wait only. G9
  makes the same relays after the K fill's copies, before the producer's next EMPTY wait (Q0's after K0, the V fill's
  after Kj), the K stage's with the phase E's wait saw at the K fill (the one producer thread, as edit.py's elected
  lane is one). Both keep G1's drain.
It checks, for every schedule: every role finishes (no hang); every relay lands on a phase of the odd CTA's word that
the odd producer waits (none after it stops waiting, which could land after the CTA exits); and each phase k of an odd
EMPTY word that the odd producer waits for refill k + 1 (or drains) holds the relay of fill k, made after the even
side saw fill k's FULL phase complete, which is what the relay is for. Mutants with the guards one fill late or one fill
early, or with the drain relays dropped, must fail; and for G8 and G9 each, the pair's guard one pair early or late,
the added FULL wait dropped, and the Q relays one tile early or late.
"""
import random, sys

STAGES = 6


ARRIVALS = [0]  # every arrive, so a pass that changed nothing is seen


class Word:
    def __init__(self, count):
        self.count, self.pending, self.phase, self.log = count, count, 0, []  # log: per completed phase, its arrivals

    def arrive(self, what):
        ARRIVALS[0] += 1
        self.log_cur = getattr(self, "log_cur", []) + [what]
        self.pending -= 1
        if self.pending == 0:
            self.log.append(self.log_cur)
            self.log_cur, self.pending, self.phase = [], self.count, self.phase + 1

    def passes(self, parity):
        return (self.phase & 1) != parity  # the phase of that parity has completed (a fresh word passes parity 1)


def fills_of(n):
    order = [("KV", "K"), ("Q", 0), ("Q", 1), ("KV", "V")]
    for _ in range(1, n):
        order += [("KV", "K"), ("KV", "V")]
    return order


RELAYS = ("G1", "G4", "G7", "G8", "G9")  # the arms whose relays the odd words count
REACQUIRE = ("E", "G1", "G4", "G7", "F", "G8", "G9")  # the arms with E-reacquire's waits


def run(arm, tiles, rng, late=0, nodrain=False, qlate=0, nowait=False):
    odd_count = 2 if arm in RELAYS else 1
    empty = [{("KV", s): Word(1 if c == 0 else odd_count) for s in range(STAGES)} for c in range(2)]
    for c in range(2):
        for q in (0, 1):
            empty[c][("Q", q)] = Word(1 if c == 0 else odd_count)
    full = {("KV", s): Word(3) for s in range(STAGES)}
    full.update({("Q", q): Word(3) for q in (0, 1)})
    events = []  # (time, action)
    now = [0]
    errors = []

    def later(action):
        events.append((now[0] + rng.randint(1, 30), rng.random(), action))

    def relay(key, observed):  # an arrive on the odd CTA's EMPTY word, carrying the FULL phase the sender saw complete
        later(lambda: empty[1][key].arrive(("relay", observed)))

    def producer(c):
        s, kvpar, qpar, kvn, qn = 0, 1, 1, 0, 0  # stage, KV parity, Q parity, G1's counters (%hw0, %hw1)
        seen = {}  # the FULL phase E-reacquire's wait saw complete at each word's latest fill (G9's relays carry it)

        def pairs(i, key, s, kvpar, qpar, kvn, qn):  # G8's and G9's relays of a K fill (edit.py's pairs)
            nxt, npar = ("KV", (s + 1) % STAGES), kvpar ^ (s + 1 == STAGES)
            if not nowait:
                while not full[nxt].passes(npar):
                    yield "wait"
            if i == 0:
                for q in (("Q", 0), ("Q", 1)):
                    while not full[q].passes(qpar):
                        yield "wait"
            if kvn > STAGES + late:
                relay(key, seen[key])
                relay(nxt, full[nxt].phase - 1)
            if i == 0 and qn > qlate:
                for q in (("Q", 0), ("Q", 1)):
                    relay(q, full[q].phase - 1)
        for t, n in enumerate(tiles):
            for i, (kind, which) in enumerate(fills_of(n)):
                key = ("KV", s) if kind == "KV" else ("Q", which)
                par = kvpar if kind == "KV" else qpar
                if kind == "KV":
                    kvn += 1
                elif which == 1:
                    qn += 1
                while not empty[c][key].passes(par):
                    yield "wait"
                if c == 0:
                    if arm in REACQUIRE:
                        while not full[key].passes(par):
                            yield "wait"
                        seen[key] = full[key].phase - 1
                    if arm in ("G1", "G7"):
                        guard = (kvn > STAGES + late) if kind == "KV" else (qn > (0 if which == 0 else 1) + late)
                        if guard:
                            relay(key, full[key].phase - 1)
                    if arm == "G8" and which == "K":  # before the K fill's expect_tx (edit.py's K:420, K:591)
                        yield from pairs(i, key, s, kvpar, qpar, kvn, qn)
                    full[key].arrive("expect_tx")
                later(lambda key=key: full[key].arrive(("copy", c)))
                if c == 0 and arm == "G9" and which == "K":  # after the K fill's copies (edit.py's K:447, K:626)
                    yield from pairs(i, key, s, kvpar, qpar, kvn, qn)
                if kind == "KV":
                    s += 1
                    if s == STAGES:
                        s, kvpar = 0, kvpar ^ 1
            qpar ^= 1
        for i in range(STAGES):  # the drain
            key = ("KV", s)
            kvn += 1
            while not empty[c][key].passes(kvpar):
                yield "wait"
            if c == 0 and arm in RELAYS and arm != "G4" and not nodrain:
                while not full[key].passes(kvpar):
                    yield "wait"
                if kvn > STAGES + late:
                    relay(key, full[key].phase - 1)
            s += 1
            if s == STAGES:
                s, kvpar = 0, kvpar ^ 1
        while not empty[c][("Q", 1)].passes(qpar):
            yield "wait"
        if c == 0 and arm in RELAYS and arm != "G4" and not nodrain:
            while not full[("Q", 1)].passes(qpar):
                yield "wait"
            if qn > late:
                relay(("Q", 1), full[("Q", 1)].phase - 1)
        stopped[c] = True

    def mma():
        s, kvpar, qpar = 0, 0, 0
        for n in tiles:
            for kind, which in fills_of(n):
                key = ("KV", s) if kind == "KV" else ("Q", which)
                while not full[key].passes(kvpar if kind == "KV" else qpar):
                    yield "wait"
                if kind == "KV":
                    for c in range(2):
                        later(lambda c=c, key=key: empty[c][key].arrive("commit"))
                    s += 1
                    if s == STAGES:
                        s, kvpar = 0, kvpar ^ 1
            for q in (0, 1):
                for c in range(2):
                    later(lambda c=c, q=q: empty[c][("Q", q)].arrive("commit"))
            qpar ^= 1

    def relay_warp():
        s, kvpar, qpar, pending_q0 = 0, 0, 0, None
        for t, n in enumerate(tiles):
            if pending_q0 is not None:  # Q0's relay at the next tile's start
                relay(("Q", 0), pending_q0)
                pending_q0 = None
            for kind, which in fills_of(n):
                key = ("KV", s) if kind == "KV" else ("Q", which)
                par = kvpar if kind == "KV" else qpar
                while not full[key].passes(par):
                    yield "wait"
                if key == ("Q", 0):
                    pending_q0 = full[key].phase - 1
                else:
                    relay(key, full[key].phase - 1)
                if kind == "KV":
                    s += 1
                    if s == STAGES:
                        s, kvpar = 0, kvpar ^ 1
            qpar ^= 1

    stopped = [False, False]
    roles = [producer(0), producer(1), mma()] + ([relay_warp()] if arm == "G4" else [])
    live = list(roles)
    while live or events:
        rng.shuffle(live)
        before = (ARRIVALS[0], len(events))
        waiting = True
        for r in list(live):
            try:
                waiting &= next(r) == "wait"
            except StopIteration:
                live.remove(r)
                waiting = False
        if events and (waiting or rng.random() < 0.5):
            events.sort()
            tm, _, action = events.pop(0)
            now[0] = max(now[0], tm)
            action()
        elif waiting and live and before == (ARRIVALS[0], len(events)):
            return [f"a role hangs ({len(live)} waiting, no event pending)"]
        now[0] += 1
    # every relay that completed an odd phase carried that phase's fill; and no relay is left outside a waited phase
    if arm in RELAYS:
        for key, word in empty[1].items():
            waited = len(word.log)
            for k, arrivals in enumerate(word.log):
                carried = [a[1] for a in arrivals if isinstance(a, tuple) and a[0] == "relay"]
                if carried != [k]:
                    errors.append(f"odd {key} phase {k} holds relays {carried}, not fill {k}'s")
            leftover = [a for a in getattr(word, "log_cur", []) if isinstance(a, tuple) and a[0] == "relay"]
            if leftover:
                errors.append(f"odd {key}: relays {leftover} land on phase {waited}, which nobody waits")
    return errors


def main(seeds):
    tile_lists = [[1], [2], [3, 1], [1, 1, 1], [4, 2, 2, 1], [8, 7, 6, 5, 4, 3, 2, 1], [5] * 5]
    failed = 0
    for arm in ("B", "E", "G1", "G4", "G7", "F", "G8", "G9"):
        bad = 0
        for tiles in tile_lists:
            for seed in range(seeds):
                errs = run(arm, tiles, random.Random(seed))
                if errs:
                    bad += 1
                    if bad <= 3:
                        print(f"{arm} tiles {tiles} seed {seed}: {errs[:2]}")
        print(f"{arm}: {len(tile_lists) * seeds - bad}/{len(tile_lists) * seeds} schedules clean")
        failed += bad
    mutants = [("G1", "guards one fill late", {"late": 1}), ("G1", "guards one fill early", {"late": -1}),
               ("G1", "without the drain relays", {"nodrain": True}), ("G7", "without the drain relays", {"nodrain": True})]
    for arm in ("G8", "G9"):
        mutants += [(arm, "pair's guard one pair early", {"late": -2}), (arm, "pair's guard one pair late", {"late": 2}),
                    (arm, "without the added FULL wait", {"nowait": True}), (arm, "Q relays one tile early", {"qlate": -1}),
                    (arm, "Q relays one tile late", {"qlate": 1})]
    for arm, name, kw in mutants:
        name = f"{arm} {name}"
        results = [run(arm, tiles, random.Random(s), **kw) for tiles in tile_lists for s in range(seeds)]
        caught = [r for r in results if r]
        print(f"mutant {name}: caught in {len(caught)}/{len(results)} schedules" + (f", e.g. {caught[0][0]}" if caught else ""))
        failed += not caught
    sys.exit(1 if failed else 0)


if __name__ == "__main__":
    main(int(sys.argv[1]) if len(sys.argv) > 1 else 200)
