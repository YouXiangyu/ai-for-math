"""Prime-density bound. Each step conditions on already inspected prime characters.
All probability arithmetic is dyadic, with each failure bound rounded upwards.
"""
from collections import defaultdict, Counter
from functools import lru_cache
import sys,json,time
from pathlib import Path

Q=1<<50


def load_pool(path):
    rows = json.loads(Path(path).read_text(encoding='ascii'))
    return [(a,b,tuple(qs),{int(k):v for k,v in good.items()}) for a,b,qs,good in rows]


def predict(rows,common,mode=0):
    C={q:i for i,q in enumerate(common)}
    n=1<<len(C)
    global_ids=sorted(set(q for _,_,qs,_ in rows for q in qs if q not in C))
    seq={q:i for i,q in enumerate(global_ids)}
    total=0
    prob=[]
    for p8 in [1,3,5,7]:
        items=[]
        for a,b,qs,good in rows:
            choices=good.get(p8)
            if not choices:continue
            private=tuple(j for j,q in enumerate(qs) if q not in C)
            links=tuple((j,C[q]) for j,q in enumerate(qs) if q in C)
            m=sum(1<<i for j,i in links)
            vv=tuple(1<<seq[qs[j]] for j in private)
            h=defaultdict(list)
            for res in choices:
                t=sum(((res>>j)&1)<<i for j,i in links)
                h[t].append(sum(((res>>j)&1)<<i for i,j in enumerate(private)))
            for t,allowed in h.items():
                if len(allowed)!=len(set(allowed)):raise ValueError('duplicate')
                # An event independent of a private variable is projected
                # exactly, both values of this variable having identical outcomes.
                J=list(vv)
                S=set(allowed)
                for z in reversed(range(len(J))):
                    if all(v^(1<<z) in S for v in S):
                        S={(v & ((1<<z)-1)) | ((v>>(z+1))<<z) for v in S}
                        J.pop(z)
                D=len(J)
                score=(len(S)<<(12-D))/(1+D)
                items.append((score, m,t,sum(J),len(S),D,tuple(J),tuple(S)))
        items.sort(key=lambda z:z[0],reverse=True)
        miss=0
        for j in range(n):
            pm=Q
            seen=0
            for score,m,t,f,k,d,J,S in items:
                if j&m!=t:continue
                known=seen&f
                if known:
                    if not mode or known==f:continue
                    b=known.bit_count()
                    if k<(1<<b):continue
                    mask=sum(1<<i for i,w in enumerate(J) if w&known)
                    cs=Counter(x&mask for x in S)
                    if len(cs)<1<<b:continue
                    k=min(cs.values())
                    d-=b
                seen|=f
                pm-=(pm*k)>>d
                if not pm:break
            miss+=pm
        total+=miss
        prob.append(1-miss/(Q*n))
    return 4*n*Q-total,4*n*Q,prob


if __name__=='__main__':
    rows=load_pool(sys.argv[1])
    count=int(sys.argv[2])
    start=time.monotonic()
    freq=Counter()
    for a,b,qs,g in rows:
        total=sum(len(v) for v in g.values())
        freq.update({q:total<<(12-len(qs)) for q in qs})
    common=[q for q,v in freq.most_common(count)]
    print('common',common,flush=True)
    lo,den,ps=predict(rows,common,1)
    print(lo,den,lo/den,ps,round(time.monotonic()-start,2),flush=True)
