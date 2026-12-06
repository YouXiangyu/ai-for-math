"""Decode the integer words in the Lean file and independently audit each window."""
import sys
import re
from pathlib import Path

def digits_hit(x, i):
    s = str(x)
    return i + 1 < len(s) and s[-1-i] == s[-2-i]

def audit(file):
    source = Path(file).read_text(encoding="utf-8-sig")
    chunks = re.findall(r"private theorem c(\d+) : coverFrom (\d+) (\d+) → coverFrom (\d+) (\d+) :=\s+word (\d+) (0x[0-9a-f]+)", source)
    assert chunks
    a,d = 1,0
    count = extra = singleton = max_scale = 0
    for expected,(idx,b0,f0,a0,d0,length,word) in enumerate(chunks):
        assert (int(idx),int(a0),int(d0)) == (expected,a,d)
        w = int(word,16)
        for _ in range(int(length)):
            v = w & ((1<<38)-1); w >>= 38
            f = v & 127; jump=(v>>7)&127; k=1+((v>>14)&31)
            offs=(v>>19)&127; j=1+((v>>26)&31); u=v>>31
            b=a*10**f//10**d+jump
            c=max(d,f); s=a*10**(c-d);t=b*10**(c-f)
            i=max(0,(c+1)*k-offs)
            assert 1<=k<=22 and s<t
            # A string comparison of the common decimal prefix, not modular digit tests.
            first=str(s**k);last=str(t**k-1)
            assert len(first)==len(last) and digits_hit(s**k,i)
            assert first[:len(first)-i]==last[:len(last)-i]
            h=i//k+1; P=10**h; z=(t-1)//P
            if z*P>=s:
                extra+=1
                assert (s-1)//P+1==z
                v0=z//10 if z%10==0 else z
                assert v0%10!=0
                if v0>=2:
                    singleton+=1
                    assert 1<=j<=22 and digits_hit(v0**j,u)
            count+=1;max_scale=max(max_scale,c);a,d=b,f
        assert (int(b0),int(f0),w)==(a,d,0)
    assert (a,d)==(10,0)
    print(f"chunks={len(chunks)} windows={count} short_integer_hits={singleton} special_windows={extra} max_scale={max_scale}")

if __name__=='__main__':
    sys.set_int_max_str_digits(0)
    audit(sys.argv[1])
