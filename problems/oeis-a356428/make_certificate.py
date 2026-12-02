"""Construct a transparent trajectory and Lucas primality certificate for a positive starting value."""
import argparse
import json
from pathlib import Path
from sympy import factorint


def trace(start):
    x=start
    steps=[]
    while True:
        fs={int(p):int(e) for p,e in factorint(x).items()};p=max(fs);fs[p]-=1
        cofactors=[r for r,e in sorted(fs.items()) for _ in range(e)]
        steps.append({'greatest_prime':p,'cofactors':cofactors})
        if x//p<=p:break
        x-=p
    return steps


def prime_tree(ps):
    known={2:None}
    def prove(p):
        if p in known:return
        fs={int(q):int(e) for q,e in factorint(p-1).items()}
        for q in fs:prove(q)
        g=2
        while pow(g,p-1,p)!=1 or any(pow(g,(p-1)//q,p)==1 for q in fs):g+=1
        known[p]={'prime':p,'base':g,'factors':[q for q,e in sorted(fs.items()) for _ in range(e)]}
    for p in sorted(set(ps)):prove(p)
    return [known[p] for p in sorted(known) if p!=2]

if __name__=='__main__':
    ap=argparse.ArgumentParser();ap.add_argument('start',type=int);ap.add_argument('out',type=Path);args=ap.parse_args()
    steps=trace(args.start); ps=[s['greatest_prime'] for s in steps];rows=prime_tree(ps)
    result={'start':args.start,'distinct_count':len(set(ps)),'steps':steps,'lucas_certificates':rows}
    args.out.write_text(json.dumps(result,indent=2)+'\n',encoding='utf8')
    print('start',args.start,'count',len(set(ps)),'nonterminal steps',len(ps)-1,'primality nodes',len(rows))
