from pathlib import Path
from statistics import median
from collections import defaultdict
from csv import DictReader
with open('recorded-configs.tsv') as inp:
    runs=list(DictReader(inp,delimiter='\t'))
byfam=defaultdict(list); bylen=defaultdict(list)
for r in runs:
    fam=r['family'].split('-')[0]
    byfam[fam].append(r)
    if fam in ('gauss','large','qlarge','dominant','equal','outlier') and r['nh']==r['nb']=='2':
        bylen[int(r['sk'])].append(r)
def line(group,a):
    ratios=[]
    for stat,agg in (('max',max),('p99',max),('p50',median)):
        for tag in ('o_column_ratio_','o_ratio_'):
            ratios.append(agg(float(r[tag+stat]) for r in a))
    return '| '+str(group)+' | '+str(len(a))+' | '+' | '.join(f'{r:.5g}' for r in ratios)+' |'
def table(title,data,file):
    with open(file,'w') as f:
        print('| '+title+' | Runs | Old max | New max | Old peak p99 | New peak p99 | Old typical | New typical |',file=f)
        print('|---|---:|---:|---:|---:|---:|---:|---:|',file=f)
        for key,a in data:print(line(key,a),file=f)
assert sorted(len(x) for x in bylen.values())==[1]+7*[18]
assert sum(map(len,byfam.values()))==141
table('Keys',sorted(bylen.items()),'length.md')
table('Family',list(byfam.items())+[('All',runs)],'family.md')
print(line('All',runs))
print('Largest new ratio, improvement',47.3255821169073736/1.8614954371802375)
print('131072 keys, kappa=0, maximum possible improvement', (3/2048+2048/131072)/(5*1024/1048576))
