from pathlib import Path
import math,os,subprocess,time,sys
def kv(path): return dict(x.split('=',1) for x in path.read_text().splitlines() if '=' in x)
threads=sys.argv[1]
for group in sys.argv[2:]:
    for name in Path(group+'.txt').read_text().splitlines():
        path=Path(name)
        src=(path/'meta.txt').resolve().parent
        old=kv(src/'result.txt')
        n=int(old['sq'])*int(old['nh'])*int(old['nb'])
        pairs=n*int(old['sk'])
        cap=max(180,3*math.ceil(5+25*pairs/1e9))
        print(time.strftime('%FT%TZ',time.gmtime()),'checking',name,'timeout',cap,flush=True)
        start=time.monotonic()
        with (path/'check.out').open('w') as f:
            run=subprocess.run(['timeout',str(cap),'./check',name,threads],env={**os.environ,'FA4E_RATIOS':'1'},stdout=f,stderr=subprocess.STDOUT)
        if run.returncode:
            print(name,run.returncode,(path/'check.out').read_text(),flush=True)
            sys.exit(run.returncode)
        res=kv(path/'result.txt')
        print('seconds=%.3f'%(time.monotonic()-start),'O',res['o_checked'],'column/weighted',*(res['o_column_ratio_'+p]+'/'+res['o_ratio_'+p] for p in ['p50','p99','max']),flush=True)
        assert float(res['o_ratio_max'])<=1, res
        for k in ('o_violations','o_unwritten','o_undecided','o_out_of_scope','o_nonfinite','lse_violations','lse_unwritten','lse_undecided','lse_out_of_scope','lse_nonfinite'):
            assert res[k]=='0',(name,k,res[k])
        assert int(res['o_checked'])==128*n and int(res['lse_checked'])==n
        for k in ('kappa_min','kappa_max','o_checked','o_max_err','o_rounded','lse_max_err','lse_checked','lse_ratio_max','lse_ratio_p50','lse_ratio_p99'):
            assert old[k]==res[k],(name,k,old[k],res[k])
        for p in ('p50','p99','max'):
            assert old['o_ratio_'+p]==res['o_column_ratio_'+p],(name,p,old['o_ratio_'+p],res['o_column_ratio_'+p])
        for f in ('o-column.f32','o-weighted.f32'): assert (path/f).stat().st_size==128*n*4
    print('OK',group,time.strftime('%FT%TZ',time.gmtime()),flush=True)
