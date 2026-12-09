from pathlib import Path
from baseline import is_h3
from curves import quartics
from hunt import hunt
import sys
lo,hi,H,K=map(int,sys.argv[1:])
covered={int(line.split()[0]) for x in [Path('nakao.txt'),*Path('.').glob('hits-*.txt')] for line in x.read_text().splitlines()}
for n in range(lo,hi+1):
    if n in covered or not is_h3(n): continue
    rows=sorted(quartics(n,H),key=lambda x:max(map(abs,x[:5])))
    for i,row in enumerate(rows):
        hit=hunt(row,n,K)
        if hit:
            print('hit',n,i,hit,flush=True)
            Path(f'hits-curve-{n}.txt').write_text(' '.join(map(str,hit))+'\n',encoding='ascii')
            break
    else: print(n,len(rows),'no hit',flush=True)
