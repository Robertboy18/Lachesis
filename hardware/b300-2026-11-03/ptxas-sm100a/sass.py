import re, sys
def parse(path):
    """Return {function: [(addr, text, ctrl)]} where ctrl = (stall, yield, wbar, rbar, wait, reuse)."""
    funcs, cur, pend = {}, None, None
    for line in open(path):
        m = re.match(r'\s*Function : (\S+)', line)
        if m: cur = m.group(1); funcs[cur] = []; continue
        m = re.match(r'\s*/\*([0-9a-f]{4,})\*/\s+(.*?)\s*;\s*/\* (0x[0-9a-f]{16}) \*/', line)
        if m and cur:
            pend = (int(m.group(1), 16), ' '.join(m.group(2).split())); continue
        m = re.match(r'\s*/\* (0x[0-9a-f]{16}) \*/\s*$', line)
        if m and pend and cur:
            hi = int(m.group(1), 16)
            ctrl = ((hi >> 41) & 15, (hi >> 45) & 1, (hi >> 46) & 7, (hi >> 49) & 7, (hi >> 52) & 63, (hi >> 58) & 15)
            funcs[cur].append(pend + (ctrl,)); pend = None
    return funcs
def fmt(i):
    a, t, (st, y, wb, rb, w, r) = i
    return f'{a:04x} {t:60s} st{st:2d} wb{wb if wb!=7 else "-"} rb{rb if rb!=7 else "-"} wait{w:06b}'
if __name__ == '__main__':
    for f, ins in parse(sys.argv[1]).items():
        print('==', f)
        for i in ins: print(fmt(i))
