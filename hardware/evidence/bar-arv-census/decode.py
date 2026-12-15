import re,sys
def decode(path):
    L=open(path).read().split('\n'); fn=None; res={}
    for i,l in enumerate(L):
        f=re.search(r'Function : (\S+)',l)
        if f: fn=f.group(1); res[fn]=[]; continue
        m=re.match(r'\s*/\*([0-9a-f]{4})\*/\s+(.*?)\s*;\s*/\* (0x[0-9a-f]+) \*/',l)
        if m and fn:
            h=int(re.search(r'/\* (0x[0-9a-f]+) \*/',L[i+1]).group(1),16)
            res[fn].append((m.group(1),m.group(2),(h>>46)&7,(h>>49)&7,(h>>52)&0x3f))
    return res
for p in sys.argv[1:]:
    print("==",p)
    for fn,ins in decode(p).items():
        print(" -",fn)
        for a,s,wr,rd,w in ins:
            if any(k in s for k in ("STTM","LDTM","BAR","DEPBAR","UBLKCP","STS","SYNCS","FENCE","NOP","UTC","ARRIVE")):
                print(f"   {a} {s:55s} wr={wr if wr!=7 else '-'} rd={rd if rd!=7 else '-'} wait={w:06b}")
