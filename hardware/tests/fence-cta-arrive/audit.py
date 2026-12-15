import sys,re,subprocess,collections
# usage: fca_audit.py SASS : per row, A's data store and what lies between it and A's arrive on FULL; C's FULL wait's invalidate
txt=open(sys.argv[1]).read().split('\n'); funcs=collections.OrderedDict(); cur=None
for l in txt:
    m=re.search(r'Function : (\S+)',l)
    if m: cur=m.group(1); funcs[cur]=[]; continue
    if cur:
        m=re.match(r'\s*/\*([0-9a-f]{4})\*/\s+(.*?);',l)
        if m: funcs[cur].append((m.group(1),re.sub(r'^@!?U?P\w+\s+','',m.group(2)).split()[0]))
names=list(funcs); dem=subprocess.run(['/usr/local/cuda-13.3/bin/cu++filt'],input='\n'.join(names),capture_output=True,text=True).stdout.split('\n')
F=['fn','fr','fa','fx','ar']; D=['g','s','a']
order=re.compile(r'^(MEMBAR|FENCE|ERRBAR|CGAERRBAR|CCTL)')
ok=True
for n,d in zip(names,dem):
    m=re.search(r'probe<\(int\)(\d), \(bool\)(\d), \(int\)(\d), \(int\)(\d)>',d)
    if not m: continue
    f,cta,dd,fl=map(int,m.groups()); row='%s_%s_%s_f%d'%(F[f],'cta' if cta else 'clu',D[dd],fl)
    L=funcs[n]; found=[]
    for i,(a,op) in enumerate(L):
        if op.startswith('SYNCS.ARRIVE'):
            j=i-1; between=[]
            while j>=0 and i-j<=8 and not re.match(r'^(ST\.E|STG|STS|ST$)',L[j][1]):
                if order.match(L[j][1]): between.append(L[j][1])
                j-=1
            if j>=0 and i-j<=8: found.append((L[j][0],L[j][1],' '.join(reversed(between)) or '-',a,op))
    waits=[(L[i][0],L[i+1][1]) for i,(a,op) in enumerate(L[:-1]) if 'TRYWAIT' in op]
    print(row,'| A:',' ; '.join('%s %s, then %s, then %s %s'%x for x in found) or 'NO STORE BEFORE AN ARRIVE','| C waits:',' '.join('%s+%s'%w for w in waits))
