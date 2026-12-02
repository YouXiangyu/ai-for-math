"""Combine two short prime tuples with a backwards tree of smooth cofactors."""
import argparse,json,random,time
from bisect import bisect_left,bisect_right
from pathlib import Path
from sympy import primerange
from search import parity_slopes,prime_parameters
from reverse import parent_phases


def go(k,limit,wheel,oddwheel,beam,cap,maxpairs,out):
    e,o=parity_slopes(k);e=[x*wheel for x in e];o=[x*(oddwheel or wheel) for x in o]
    a,b=e[0],o[0];minx=10
    yl=max(2,a*minx//b);yh=k*a*limit//((k-1)*b)+1
    ps=list(primerange(2,min(15000,1+min(min(e[1:])*minx,min(o)*yl))))
    xs=list(prime_parameters(e[1:],minx,limit,ps));ys=list(prime_parameters(o,yl,yh,ps))
    pairs=[]
    for x in xs:
        start=bisect_right(ys,a*x//b);stop=bisect_right(ys,(k*a*x-1)//((k-1)*b));pairs.extend((x,y) for y in ys[start:stop]);
    print('k',k,'e',len(xs),'o',len(ys),'pairs',len(pairs),flush=True)
    random.Random(38119).shuffle(pairs);best=k-1;t=time.monotonic()
    for i,(x,y) in enumerate(pairs[:maxpairs]):
        chain=[1+(e[j//2]*x if j%2==0 else o[j//2]*y) for j in range(k+1)];assert all(a<b for a,b in zip(chain,chain[1:]));
        nodes=[(chain[1],k*chain[0])];depth=k
        while nodes:
            attempts=set()
            for q,c in nodes:
                for p,v,d in parent_phases(q,c,cap, max(2,q//250)):
                    attempts.add((p,v))
            if depth>best:
                z,w=nodes[0];best=depth;receipt={'lower_bound':depth,'start':z*w,'initial_prime':z,'initial_cofactor':w,'tuple':chain,'parameters':[x,y],'tuple_length':k,'wheel':wheel,'odd_wheel':oddwheel or wheel}
                out.write_text(json.dumps(receipt,indent=2)+'\n',encoding='utf8');print('best',best,z*w,'pair',i,'time',round(time.monotonic()-t,2),flush=True)
            nodes=sorted(attempts,reverse=True)[:beam];depth+=1
        if i%50==49:print('processed',i+1,'best',best,'seconds',round(time.monotonic()-t,1),flush=True)

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('k',type=int);ap.add_argument('limit',type=int);ap.add_argument('wheel',type=int);ap.add_argument('--odd-wheel',type=int,default=0);ap.add_argument('--beam',type=int,default=80);ap.add_argument('--cap',type=int,default=100);ap.add_argument('--pairs',type=int,default=5000);ap.add_argument('--out',required=True,type=Path);args=ap.parse_args();go(args.k,args.limit,args.wheel,args.odd_wheel,args.beam,args.cap,args.pairs,args.out)
