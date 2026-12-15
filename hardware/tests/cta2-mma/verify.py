#!/usr/bin/env python3
# Independent re-verification of the Oct-17 paired-MMA layout run from the raw
# per-cell dumps (raw_m*.txt). Does NOT trust the binary's VERDICT line.
# Decodes each TMEM cell as f32 / scale, expects an integer label v = i + 256*j
# with i the D row and j the D column index, and checks it against the paired-MMA
# placement map. Also runs negative controls: a correct map must reject the wrong
# mode's data, and a shifted map must reject the correct data.
import sys, struct, os

RAW = sys.argv[1] if len(sys.argv) > 1 else "."   # dir holding raw_m*.txt (the record's outputs/)
SENT = 0xDEADBEEF

# (ts, M, N, dcol, acol, nmma, chain) per mode; scale = 36 if chain else nmma.
MODES = {
 0:(0,256,128,  0,  0,1,0), 1:(0,256,128,256,  0,1,0), 2:(1,256,128,  0,256,1,0),
 3:(0,128,128,  0,  0,1,0), 4:(0,256,256,  0,  0,1,0), 5:(0,256,128,128,  0,2,0),
 6:(0,256,128,128,  0,1,0), 7:(1,256,128,256, 64,8,1), 8:(0,256,128,  0,  0,8,1),
 9:(0,128, 64,  0,  0,1,0),10:(0,128,256,  0,  0,1,0),11:(0,256,256,256,  0,1,0),
}

def scale_of(m):
    ts,M,N,dcol,acol,nmma,chain = MODES[m]
    return 36 if chain else nmma
def acols(m):
    ts,M,N,dcol,acol,nmma,chain = MODES[m]
    return (8*nmma if chain else 8) if ts else 0
def in_A(m,col):
    ts,M,N,dcol,acol,nmma,chain = MODES[m]
    return ts and acol <= col < acol+acols(m)

def decode(x, scale):
    if x == SENT: return ('sent',)
    f = struct.unpack('<f', struct.pack('<I', x))[0]
    f /= scale
    if not (0 <= f < 65536) or f != int(f): return ('junk', f)
    v = int(f); return ('ok', v % 256, v // 256)

def predict(m, c, L, col):
    ts,M,N,dcol,acol,nmma,chain = MODES[m]
    rel = col - dcol
    if M == 256:
        if rel < 0 or rel >= N: return None
        return (128*c + L, rel)
    Nh = N//2
    if rel < 0 or rel >= Nh: return None
    return (64*c + L % 64, rel + Nh*(L//64))

def load(m):
    cells = {}
    with open(os.path.join(RAW, f"raw_m{m}.txt")) as f:
        for ln in f:
            if ln.startswith('#') or not ln.strip(): continue
            c,L,col,hx = ln.split()
            cells[(int(c),int(L),int(col))] = int(hx,16)
    return cells

def check(m, predfn=None, cells=None):
    ts,M,N,dcol,acol,nmma,chain = MODES[m]
    sc = scale_of(m)
    if cells is None: cells = load(m)
    if predfn is None: predfn = lambda c,L,col: predict(m,c,L,col)
    match=mism=junk=extra=oor=0; seen={}
    for (c,L,col),x in cells.items():
        if in_A(m,col): continue
        d = decode(x, sc)
        pr = predfn(c,L,col)
        if d[0]=='junk': junk+=1
        if d[0]=='ok':
            i,j = d[1],d[2]
            if i<M and j<N: seen[(i,j)] = seen.get((i,j),0)+1
            else: oor+=1
            if pr is not None and i==pr[0] and j==pr[1]: match+=1
            elif pr is not None: mism+=1
            elif d[0]!='sent': extra+=1
        elif d[0]=='junk' and pr is not None: mism+=1
    missing = sum(1 for i in range(M) for j in range(N) if (i,j) not in seen)
    dup = sum(1 for v in seen.values() if v>1)
    return dict(match=match,total=M*N,mism=mism,junk=junk,extra=extra,oor=oor,missing=missing,dup=dup)

print("=== positive check: each mode against its own placement map ===")
allok=True
for m in range(12):
    r = check(m)
    ok = (r['match']==r['total'] and r['mism']==0 and r['junk']==0 and r['extra']==0
          and r['oor']==0 and r['missing']==0 and r['dup']==0)
    allok &= ok
    print(f"  m{m:<2} {'PASS' if ok else 'FAIL'}  match {r['match']}/{r['total']}  mism {r['mism']} junk {r['junk']} extra {r['extra']} oor {r['oor']} missing {r['missing']} dup {r['dup']}")
print(f"  -> ALL {'PASS' if allok else 'FAIL'}")

print("=== negative controls (a sound map MUST reject the wrong data/shift) ===")
# (a) mode 3 (M=128) data checked against mode 0's M=256 map
c3 = load(3)
r = check(0, cells=c3)   # use m0's predict, m3's scale(=1) via check(0,...)? scale differs only by chain; both 1
print(f"  (a) m3 data vs M256 map: match {r['match']}/{r['total']} mism {r['mism']} missing {r['missing']}  (expect large mism/missing)")
# (b) mode 0 data vs mode 3's M=128 map
c0 = load(0)
r = check(3, cells=c0)
print(f"  (b) m0 data vs M128 map: match {r['match']}/{r['total']} mism {r['mism']} missing {r['missing']}  (expect large mism/missing)")
# (c) mode 0 data vs its own map but lane->row shifted by +1
shift = lambda c,L,col: (lambda p: None if p is None else ((p[0]+1), p[1]))(predict(0,c,L,col))
r = check(0, predfn=shift, cells=c0)
print(f"  (c) m0 data vs row+1 shifted map: match {r['match']}/{r['total']} mism {r['mism']}  (expect ~all mism)")
