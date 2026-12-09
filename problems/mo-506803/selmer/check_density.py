"""Independent density check. Standalone, pure Python 3.10+, no optimization.
Input is the authentic pool JSON. Does not import the search or probability code.
"""
if not __debug__:
    raise RuntimeError("Run without -O to keep all exact checks active.")

from collections import Counter,defaultdict
from itertools import product
from pathlib import Path
from fractions import Fraction
from time import monotonic
import sys,json,hashlib
raw=Path(sys.argv[1]).read_bytes()
rows=json.loads(raw)
print('SHA256',hashlib.sha256(raw).hexdigest(),flush=True)
weights=Counter()
for a,b,qs,g in rows:
    for q in qs:
        weights[q]+=sum(map(len,g.values()))*(2**(10-len(qs)))
common=[q for q,_ in weights.most_common(10)]
assert common==[5,7,11,17,13,19,41,29,37,23]
cells=list(product((0,1),repeat=len(common)))
scale=2**50
total=0
start=monotonic()
for label in ("1","3","5","7"):
    schedules=[[] for _ in cells]
    for a,b,qs,g in rows:
        if label not in g:
            continue
        cp=[q for q in qs if q in common]
        other=[q for q in qs if q not in common]
        partition=defaultdict(set)
        for code in g[label]:
            word={q for i,q in enumerate(qs) if (code>>i)&1}
            key=frozenset(word.intersection(cp))
            partition[key].add(frozenset(word.intersection(other)))
        assert sum(map(len,partition.values()))==len(g[label])
        free=[q for q in common if q not in cp]
        for required,patterns in partition.items():
            # A private bit can be dropped iff toggling it preserves the event.
            active=frozenset(q for q in other if any((p^{q}) not in patterns for p in patterns))
            good={v&active for v in patterns}
            assert len(good)*2**(len(other)-len(active))==len(patterns)
            d=len(active)
            score=(len(good)*27720*(2**(10-d)))//(1+d)
            assert score*(1+d)==len(good)*27720*(2**(10-d))
            # Expand into the matching common-bit cells now.
            base=sum(1<<(9-common.index(q)) for q in required)
            slots=[base]
            for q in free:
                val=1<<(9-common.index(q))
                slots+=[s+val for s in slots]
            item=(score,active,good)
            for slot in slots:
                schedules[slot].append(item)
    missed=0
    uses=0
    for events in schedules:
        events.sort(key=lambda e:-e[0])
        inspected=set()
        upper=scale
        for score,active,good in events:
            shared=active&inspected
            fresh=active-inspected
            if not fresh and active:
                continue
            if shared:
                if 2**len(shared)>len(good):
                    continue
                sizes=Counter(x&shared for x in good)
                if len(sizes)!=2**len(shared):
                    continue
                k=min(sizes.values())
            else:
                k=len(good)
            den=2**len(fresh)
            assert 1<=k<=den
            inspected.update(fresh)
            upper=(upper*(den-k)+den-1)//den
            uses+=1
            if upper==0:
                break
        missed+=upper
    total+=missed
    print('mod8',label,'miss upper numerator',missed,'uses',uses,'elapsed',round(monotonic()-start,1),flush=True)
denominator=4*len(cells)*scale
print('lower bound',denominator-total,denominator,float(Fraction(denominator-total,denominator)))
assert (denominator-total,denominator)==(4610289455290032719,4611686018427387904)
