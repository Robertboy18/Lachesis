import re, sys
from collections import defaultdict
FN=re.compile(r'^\s*Function\s*:\s*(\w+)')
INS=re.compile(r'^\s*/\*([0-9a-f]{4,})\*/\s*(.*?)\s*;\s*/\*\s*(0x[0-9a-f]+)\s*\*/')
HI=re.compile(r'^\s*/\*\s*(0x[0-9a-f]+)\s*\*/\s*$')
def read(path):
    secs={}; cur=None; pend=None
    for line in open(path):
        m=FN.match(line)
        if m: cur=secs.setdefault(m[1],[]); continue
        m=INS.match(line)
        if m and cur is not None:
            pend=[int(m[1],16),m[2],int(m[3],16),None]; cur.append(pend); continue
        m=HI.match(line)
        if m and pend is not None and pend[3] is None: pend[3]=int(m[1],16)
    return secs
def ctl(h):
    return dict(stall=(h>>41)&15, yld=(h>>45)&1, wsb=(h>>46)&7, rsb=(h>>49)&7, wait=(h>>52)&63)
PRED=re.compile(r'^(@!?U?P[T0-9]+)\s+(.*)$')
def sim(code, tid):
    idx={a:i for i,(a,_,_,_) in enumerate(code)}
    # state: pc index, regs(frozenset of known), preds dict
    reach=defaultdict(set)  # addr -> set of flags (bar0 passed)
    start=(0, (), (), False)
    stack=[start]; seen=set()
    steps=0
    while stack:
        st=stack.pop()
        if st in seen: continue
        seen.add(st); steps+=1
        if steps>200000: raise Exception('blowup')
        i,regs,preds,bar0=st
        if i>=len(code): continue
        regs=dict(regs); preds=dict(preds)
        a,text,_,_=code[i]
        reach[a].add(bar0)
        g=None; m=PRED.match(text)
        if m: g=m[1]; text=m[2]
        def ev(g):
            if g is None: return True
            neg=g.startswith('@!'); p=g.lstrip('@!')
            if p=='PT': v=True
            else: v=preds.get(p,None)
            if v is None: return None
            return (not v) if neg else v
        gv=ev(g)
        op=text.split()[0] if text else ''
        outs=[]
        def nxt(regs,preds,bar0): return (i+1,tuple(sorted(regs.items())),tuple(sorted(preds.items())),bar0)
        if op=='EXIT':
            if gv is True: continue
            stack.append(nxt(regs,preds,bar0))
            continue
        if op.startswith('BRA'):
            tgt=int(text.split()[-1].rstrip(';'),16) if text.split()[-1].startswith('0x') else None
            if tgt is None: continue
            if gv is not False and tgt in idx and tgt!=a:
                stack.append((idx[tgt],tuple(sorted(regs.items())),tuple(sorted(preds.items())),bar0))
            if gv is not True:
                stack.append(nxt(regs,preds,bar0))
            continue
        if op.startswith('BAR.SYNC') and re.search(r'BAR\.SYNC\S*\s+0x0\b',text):
            stack.append(nxt(regs,preds,True)); continue
        # register tracking
        if gv is False: stack.append(nxt(regs,preds,bar0)); continue
        dm=re.match(r'S2R (R\d+), SR_TID\.X',text)
        args=[x.strip() for x in text[len(op):].split(',')]
        def val(x):
            x=x.strip().replace('.reuse','')
            if x=='RZ': return 0
            if x.startswith('0x') or x.startswith('-0x'): return int(x,16)
            if re.fullmatch(r'-?\d+',x): return int(x)
            return regs.get(x)
        if dm:
            regs[dm[1]]=tid
        elif op.startswith('ISETP') or op.startswith('UISETP'):
            parts=op.split('.')
            cmp=parts[1];
            dst=args[0]; a1=val(args[2]); a2=val(args[3]); comb=args[4] if len(args)>4 else 'PT'
            r=None
            if a1 is not None and a2 is not None:
                r={'NE':a1!=a2,'EQ':a1==a2,'GE':a1>=a2,'GT':a1>a2,'LT':a1<a2,'LE':a1<=a2}[cmp]
            cv=ev('@'+comb) if comb!='PT' else True
            if r is not None and cv is not None:
                r = (r and cv) if 'AND' in parts else (r or cv)
            elif 'AND' in parts and cv is False: r=False
            else: r=None if r is None or cv is None else r
            if dst!='PT':
                if r is None: preds.pop(dst,None)
                else: preds[dst]=r
        elif op.startswith('MOV') or op.startswith('IMAD.MOV'):
            d=args[0]; s=args[-1]
            v=val(s)
            if v is None: regs.pop(d,None)
            else: regs[d]=v
        elif op.startswith('PLOP3'):
            # unknown: clobber
            preds.pop(args[0],None); preds.pop(args[1],None)
        else:
            if args and re.fullmatch(r'R\d+',args[0]): regs.pop(args[0],None)
            if args and re.fullmatch(r'U?P\d',args[0]): preds.pop(args[0],None)
        stack.append(nxt(regs,preds,bar0))
    return reach
if __name__=='__main__':
    path,sites=sys.argv[1],sys.argv[2]
    exp={}
    for line in open(sites):
        m=re.match(r'^(\w+) sites-\S+ expected_prefill_fence_tid=(\S+) expected_probe_fence_tid=(\S+) expected_copy_tid=(\S+)',line)
        if m: exp[m[1]]=m.groups()[1:]
    secs=read(path)
    nthreads=lambda n: 256 if ('shared' in n or 'global' in n) else 96 if 'quiet' in n else 3 if n=='adjacent_third_after' else 2 if n.startswith('adjacent') else 1
    for name,code in secs.items():
        N=nthreads(name)
        fences=[c[0] for c in code if 'FENCE.VIEW.ASYNC.S' in c[1]]
        stg=[c[0] for c in code if 'UTMASTG' in c[1]]
        bar0=[c[0] for c in code if re.search(r'BAR\.SYNC\S*\s+0x0\b',c[1])]
        res={f:defaultdict(set) for f in fences+stg}
        for t in range(N):
            r=sim(code,t)
            for f in res:
                if f in r:
                    for b in r[f]: res[f][t].add(b)
        out=[]
        for f in fences:
            ts=sorted(res[f]); sides=set().union(*res[f].values()) if res[f] else set()
            out.append(f"F@{f:04x} tids={ts} afterbar0={sorted(sides)}")
        for f in stg:
            ts=sorted(res[f]); sides=set().union(*res[f].values()) if res[f] else set()
            out.append(f"TMA@{f:04x} tids={ts} afterbar0={sorted(sides)}")
        print(name, exp.get(name), 'bar0@'+','.join('%04x'%b for b in bar0), ' | '.join(out))
