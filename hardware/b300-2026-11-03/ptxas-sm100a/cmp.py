import sys, re
sys.path.insert(0, sys.argv[0].rsplit('/',1)[0]); from sass import parse
def norm(ins): return [(re.sub(r'0x[0-9a-f]+', 'X', t) if t.startswith(('BRA','CALL','BSSY','JMP','RET','WARPSYNC','BREAK','BSYNC')) else t, c) for a, t, c in ins]
a, b = parse(sys.argv[1]), parse(sys.argv[2])
same = 0
for f in a:
    if f not in b: print('only in first:', f); continue
    if norm(a[f]) == norm(b[f]) and [x[0] for x in a[f]] == [x[0] for x in b[f]]: same += 1
    else:
        ta, tb = [t for _, t, _ in a[f]], [t for _, t, _ in b[f]]
        print(f'DIFF {f[:60]}: {len(ta)} vs {len(tb)} instrs; text equal: {ta == tb}')
print(f'{same}/{len(a)} functions identical (text, addresses and control bits)')
