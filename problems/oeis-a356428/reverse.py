"""Find exact long orbits backwards from a semiprime terminal state, without a global sieve."""
import argparse,heapq,json,random,time
from functools import lru_cache
from pathlib import Path
from sympy import factorint, nextprime

@lru_cache(maxsize=50000)
def factors(x):
    return tuple(sorted((int(q),int(e)) for q,e in factorint(x).items()))

def parent_phases(q,c,run_limit,min_factor):
    # q*c has greatest prime factor q. Increasing its cofactor by one extends the phase
    # backwards precisely while the new cofactor stays q-smooth.
    for d in range(run_limit):
        m=c+d
        fm=factors(m)
        if fm[-1][0]>q:
            return
        for p,_ in reversed(fm):
            if p>=q:continue
            if p<min_factor:break
            v=q*(m//p)+1
            fv=factors(v)
            if fv[-1][0]<=p:
                yield p,v,d

def search(terminal,previous,beam,cap,min_factor,record):
    # The terminal cofactor is less than the greatest prime, so this is its final phase.
    if factors(terminal+1)[-1][0]>previous: return None
    nodes=[(previous,terminal+1,[(terminal,previous,0),(previous,terminal+1,0)])]
    highest=None
    while nodes:
        out={}
        for q,c,path in nodes:
            for p,v,d in parent_phases(q,c,cap,min_factor):
                key=(p,v)
                if key not in out:out[key]=(p,v,path+[(p,v,d)])
        if not out:break
        # Prefer a large greatest factor; it leaves more room for continued reverse descent.
        nodes=heapq.nlargest(beam,out.values(),key=lambda v:v[0]);highest=nodes[0][2]
        if len(highest)>record:
            record=len(highest);print('record',record,'start',highest[-1][0]*highest[-1][1],flush=True)
    return highest

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--seeds',type=int,default=40);ap.add_argument('--seed',type=int,default=85312);ap.add_argument('--scale',type=int,default=1000000);ap.add_argument('--gap',type=int,default=0);ap.add_argument('--low',type=float,default=.55);ap.add_argument('--high',type=float,default=.90);ap.add_argument('--beam',type=int,default=48);ap.add_argument('--cap',type=int,default=50);ap.add_argument('--out',type=Path,required=True);args=ap.parse_args()
    rand=random.Random(args.seed);beg=time.monotonic();record=0
    for serial in range(args.seeds):
        while True:
            end=int(nextprime(rand.randrange(args.scale,2*args.scale)))
            if int(nextprime(end))-end >= args.gap:break
        prev=int(nextprime(rand.randrange(int(args.low*end),int(args.high*end))))
        path=search(end,prev,args.beam,args.cap,max(2,args.scale//200),record)
        if path is not None and len(path)>record:
            record=len(path);args.out.write_text(json.dumps({'length':record,'start':path[-1][0]*path[-1][1],'backwards':path,'terminal':end,'penultimate':prev,'seed':args.seed,'serial':serial},indent=2)+'\n',encoding='utf8')
        if serial%25==24:print('seeds',serial+1,'best',record,'seconds',round(time.monotonic()-beg,2),flush=True)

if __name__=='__main__':main()
