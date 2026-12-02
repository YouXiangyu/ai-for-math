"""Create or audit a finite decimal-prefix coverage certificate. No third-party dependencies."""
import argparse
import json
from pathlib import Path
import sys

K=22
RADIX=8192
OFFSET=104


def position(lo, hi):
    left=str(lo);right=str(hi)
    if len(left)!=len(right):return None
    for j in range(1,len(left)):
        if left[j-1]!=right[j-1] or left[j]!=right[j]:break
        if left[j-1]==left[j]:return len(left)-1-j
    return None


def choose(a,depth):
    lower=upper=1;self_hit=(1,0) if a==1 else None
    for k in range(1,K+1):
        lower*=a;upper*=a+1
        i=position(lower,upper-1)
        if i is not None: kind=0;break
        if self_hit is None:
            v=str(lower)[::-1]
            i=next((idx for idx,(x,y) in enumerate(zip(v,v[1:])) if x==y),None)
            if i is not None and i<128:self_hit=k,i
    else:
        if self_hit is None:raise ValueError(('uncovered integer',a))
        k,i=self_hit;kind=1
    code=64*(i if kind else i-depth*k+OFFSET)+2*(k-1)+kind
    if not 0<=code<RADIX:raise ValueError(('code size',a,k,i,code))
    return code


def next_stack(stack,code):
    a,d=stack.pop(); k=(code%64)//2+1;branch=code%2
    if k>K:raise ValueError('exponent out of bounds')
    i=code//64 if branch else max(0,d*k+code//64-OFFSET);power=10**i;low=a**k//power
    digit_ok=low>=10 and low%10==low//10%10
    if branch:
        if a>=2 and not digit_ok:raise ValueError(('bad singleton',a,k,i))
        stack.extend((10*a+j,d+1) for j in reversed(range(10)))
    elif not digit_ok or ((a+1)**k-1)//power!=low:
        raise ValueError(('bad cylinder',a,k,i))


def create():
    stack=[(j,0) for j in range(9,0,-1)];rows=[];nodes=branches=0;deepest=0
    while stack:
        start=stack[-1];word=0;count=0
        while count<96 and stack:
            a,d=stack[-1];code=choose(a,d);next_stack(stack,code)
            word|=code<<(13*count);count+=1;nodes+=1;branches+=code%2;deepest=max(deepest,d+1)
        end=stack[-1] if stack else (0,0)
        rows.append([*start,*end,count,hex(word)])
    return dict(K=K,nodes=nodes,branches=branches,leaves=nodes-branches,depth=deepest,rows=rows)


def audit(data):
    if data['K']!=K:raise ValueError('wrong bound')
    stack=[(j,0) for j in range(9,0,-1)];branches=nodes=depth=0
    for a,d,b,e,count,w in data['rows']:
        if not stack or stack[-1]!=(a,d):raise ValueError('unexpected starting prefix')
        w=int(w,16)
        for _ in range(count):
            if not stack:raise ValueError('ran beyond complete tree')
            depth=max(depth,stack[-1][1]+1); c=w%RADIX;w//=RADIX;next_stack(stack,c);nodes+=1;branches+=c%2
        if w or (stack[-1] if stack else (0,0))!=(b,e):raise ValueError('incorrect block boundary')
    if stack or (nodes,branches,nodes-branches,depth)!=(data['nodes'],data['branches'],data['leaves'],data['depth']):raise ValueError('incomplete tree')
    print('K',K,'nodes',nodes,'branch',branches,'leaves',nodes-branches,'max input digits',depth,'blocks',len(data['rows']))

if __name__=='__main__':
    if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
    ap=argparse.ArgumentParser();ap.add_argument('mode',choices=['create','audit']);ap.add_argument('file',type=Path);opt=ap.parse_args()
    if opt.mode=='create':
        data=create();audit(data);opt.file.write_text(json.dumps(data,separators=(',',':'))+'\n',encoding='utf8')
    else:audit(json.loads(opt.file.read_text(encoding='utf8')))
