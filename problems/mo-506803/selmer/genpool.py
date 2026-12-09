from primeclass import *
import sys, json
n = int(sys.argv[1])
cap = int(sys.argv[2])
t=time.monotonic()
out=[]
for i,(a,b) in enumerate(slopes(n)):
    if i%500000==0: print('tested',i,'events',len(out),'time',round(time.monotonic()-t,1),flush=True)
    row=solve_slope(a,b,cap)
    if row:out.append(row)
print('count',len(out),'time',round(time.monotonic()-t,2),flush=True)
Path(f'pool-{n}.json').write_text(json.dumps(out,separators=(',',':')),encoding='ascii')
B=lower_bound(out,[5,7,11,13,17,19,23,29,31])
print([float(x) for x in B],float(sum(B)/4),flush=True)
