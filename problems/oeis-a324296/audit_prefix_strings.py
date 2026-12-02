"""Audit profile coverage independently with decimal strings and a numeric DFS cursor."""
import json
from pathlib import Path
import sys

def repeated(s):return any(a==b for a,b in zip(s,s[1:]))

def next_prefix(n,d):
    while n%10==9:
        if d==0:return 0,0
        n//=10;d-=1
    return n+1,d

if hasattr(sys,'set_int_max_str_digits'):sys.set_int_max_str_digits(0)
proof=json.loads(Path(sys.argv[1]).read_text(encoding='utf8'));assert proof['K']==22
n,d=1,0; nodes=branches=deepest=0
for first,level,last,lastlevel,count,word in proof['rows']:
    assert (n,d)==(first,level)
    word=int(word[2:],16)
    for _ in range(count):
        assert n>0
        code=word&8191;word>>=13;k=1+((code&63)>>1);assert 1<=k<=22
        low=str(n**k);depth=d+1;deepest=max(deepest,depth);nodes+=1
        if code&1:
            assert n==1 or repeated(low)
            n,d=10*n,d+1;branches+=1
        else:
            high=str((n+1)**k-1);assert len(low)==len(high)
            pos=next((j for j,(a,b) in enumerate(zip(low,high)) if a!=b),len(low))
            assert repeated(low[:pos])
            n,d=next_prefix(n,d)
    assert word==0 and (n,d)==(last,lastlevel)
assert (n,d)==(0,0) and nodes==proof['nodes'] and branches==proof['branches'] and deepest==proof['depth']
print('All prefix intervals exhausted. Bound',proof['K'],'nodes',nodes,'leaves',nodes-branches,'singleton checks',branches,'max depth',deepest)
