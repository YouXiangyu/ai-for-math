from baseline import is_h3
from pathlib import Path
import sys
lo,hi=map(int,sys.argv[1:])
known={int(s.split()[0]) for s in Path('nakao.txt').read_text().splitlines()}
print(*[n for n in range(lo,hi+1) if is_h3(n) and n not in known])
