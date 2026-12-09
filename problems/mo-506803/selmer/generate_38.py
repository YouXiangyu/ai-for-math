"""Rebuild the 38 records from scratch, writing witnesses.json in this directory."""
from pathlib import Path
from json import dumps
from audit import eligible
from selmer import find


def main():
    rows=[]
    for n in range(1001,1201):
        if not eligible(n):
            continue
        q,_=find(n,381)
        if not q:
            raise ArithmeticError(('unresolved',n))
        rows.append(dict(n=n,a=q['a'],b=q['b'],
                         local={str(p):[r[:2] for r in gg] for p,gg,_ in q['local']}))
    if len(rows)!=38:
        raise ArithmeticError('interval inconsistent')
    payload='[\n'+',\n'.join(dumps(r,sort_keys=True,separators=(',',':')) for r in rows)+'\n]\n'
    Path(__file__).with_name('witnesses.json').write_bytes(payload.encode('ascii'))


if __name__=='__main__':
    main()
