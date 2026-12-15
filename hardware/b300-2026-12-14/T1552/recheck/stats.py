import numpy as np
from pathlib import Path
import collections,csv,sys,statistics,math
def kv(path): return dict(x.split('=',1) for x in path.read_text().splitlines() if '=' in x)
def readgroup(group):
    rows = []
    for name in Path(group+'.txt').read_text().splitlines():
        path=Path(name)
        if not (path/'result.txt').exists() and '--partial' in sys.argv: continue
        r=kv(path/'result.txt')
        r['dir']=path
        r['family']=r['family'].split('/')[-1]
        r['old']=kv((path/'meta.txt').resolve().parent/'result.txt')
        for k in ('o_violations','o_unwritten','o_undecided','o_out_of_scope','o_nonfinite','lse_violations','lse_unwritten','lse_undecided','lse_out_of_scope','lse_nonfinite'):
            assert r[k]=='0',(path,k,r[k])
        for k in ('o_checked','lse_checked','o_rounded','o_max_err','lse_max_err','lse_ratio_p50','lse_ratio_p99','lse_ratio_max','kappa_max','kappa_min'):
            assert r[k]==r['old'][k],(path,k)
        for k in ('p50','p99','max'):
            assert r['o_column_ratio_'+k]==r['old']['o_ratio_'+k],(path,k)
        rows.append(r)
    return rows
def dump(rows,name):
    bylength=collections.defaultdict(list)
    basename='pilot' if '--partial' in sys.argv else name
    labels=['family','sq','sk','nh','nb','seed','o_checked','o_column_ratio_max','o_ratio_max','o_column_ratio_p99','o_ratio_p99','o_column_ratio_p50','o_ratio_p50','o_worst']
    with open(basename+'-configs.tsv','w') as f:
        w=csv.DictWriter(f,fieldnames=labels,delimiter='\t',extrasaction='ignore')
        w.writeheader()
        for r in rows:
            w.writerow(r)
            bylength[(r['family'],int(r['sk']),int(r['nh']) if name=='extra' else 0)].append(r)
    def array(r,kind):
        a=np.fromfile(r['dir']/('o-'+kind+'.f32'),dtype='<f4')
        assert a.size==int(r['o_checked']) and np.isfinite(a).all() and a.max()<=1
        return a
    def quant(a):
        n=len(a)
        i=(n+1)//2-1; j=(n*99+99)//100-1
        a.partition((i,j))
        return a.max(),a[j],a[i]
    def pool(subset,check=False):
        old=np.concatenate([array(r,'column') for r in subset])
        new=np.concatenate([array(r,'weighted') for r in subset])
        assert (old<=new).all() and (old>=0).all()
        if check:
            print('ratio increased over',int(np.count_nonzero(old<new)),'of',len(old),'elements')
            print('ratio equal at zero',int(np.count_nonzero((old==0)&(new==0))))
        return len(old),quant(old),quant(new)
    def line(label,key,subset,total=False):
        n,o,x=pool(subset,total)
        vals=[label,key,str(len(subset)),f'{n:,}']+[f'{float(y):.5g}' for pair in zip(o,x) for y in pair]
        return '| '+' | '.join(vals)+' |'
    print('group',name)
    for k in ['o_checked','lse_checked','o_violations','lse_violations','o_undecided','lse_undecided','o_unwritten','lse_unwritten','o_out_of_scope','lse_out_of_scope','o_nonfinite','lse_nonfinite']:
        print(k,sum(int(r[k]) for r in rows))
    for k in ['o_column_ratio_p50','o_ratio_p50','o_column_ratio_p99','o_ratio_p99','o_column_ratio_max','o_ratio_max','lse_ratio_max']:
        r=max(rows,key=lambda x:float(x[k]))
        print(k, 'median of configs',statistics.median(float(x[k]) for x in rows),'max',r[k],r['dir'])
        if k=='o_ratio_max': print((r['dir']/'worst.txt').read_text().splitlines()[0])
        if k=='o_column_ratio_max': print(r['old']['o_worst'])
    print('median of per-configuration p50 improvements',statistics.median(float(r['o_ratio_p50'])/float(r['o_column_ratio_p50']) for r in rows))
    print('max reference error',max(float(x['o_max_ref_err']) for x in rows))
    print('kappa_min',min(float(x['kappa_min']) for x in rows),'kappa_max',max(float(x['kappa_max']) for x in rows))
    with open(basename+'-table.md','w') as f:
        print('| Family | Keys | Runs | O elements | Old max | New max | Old p99 | New p99 | Old median | New median |',file=f)
        print('|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|',file=f)
        family_order=list(dict.fromkeys(t[0].split('-')[0] for t in bylength))
        def key_order(item):
            fam,nk,nh=item[0]
            return (family_order.index(fam.split('-')[0]),nk,nh,fam)
        for (fam,key,nh),grp in sorted(bylength.items(),key=key_order):
            if fam.startswith(('mistral','llama')):
                fam=fam.split('-')[0].capitalize()
                if int(grp[0]['sq'])!=key: fam+=' last 1,000'
                if name=='extra': fam+=' '+grp[0]['nh']+'×'+grp[0]['nb']
            print(line(fam,str(key),grp),file=f)
        print(line('All','all',rows,True),file=f)
if __name__=='__main__':
    for group in ([arg for arg in sys.argv[1:] if not arg.startswith('--')] or ['recorded','extra']):
        rows=readgroup(group)
        if rows: dump(rows,group)
