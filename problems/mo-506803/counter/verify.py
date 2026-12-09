from baseline import check, is_h3
from pathlib import Path
if not __debug__:
    raise RuntimeError('Use Python without -O so all integer checks run.')
data={}
for file in [Path('nakao.txt'), *sorted(Path('.').glob('hits-*.txt'))]:
    for raw in file.read_text().splitlines():
        n,a,b,c,d=map(int,raw.split())
        check(n,a,b,c,d)
        if n not in data or data[n][3]>d: data[n]=a,b,c,d,file.name
unknown=[n for n in range(1001,1201) if is_h3(n) and n not in data]
print('Uncovered H3 through 1200:',unknown)
print('All checked:',len(data))
out=['import Std','', '/- The displayed n values have explicit integer witnesses. The file verifies',
    'the Diophantine equalities without assuming a completeness theorem. -/','namespace NakaoChecks','',
    'def Represents (n : Nat) : Prop :=','  ∃ A B C D : Int, D ≠ 0 ∧ A ^ 4 + B ^ 4 + C ^ 4 = 2 * (n : Int) ^ 2 * D ^ 4','']
for n,(a,b,c,d,file) in sorted(data.items()):
    out += [f'-- {file}',f'theorem witness_{n} : Represents {n} := by',
            f'  exact ⟨{a}, {b}, {c}, {d}, by decide, by decide +kernel⟩','']
out += ['theorem known_witnesses (n : Nat)',f'    (hn : n ∈ {sorted(data)}) : Represents n := by',
        '  simp only [List.mem_cons, List.not_mem_nil, or_false] at hn',
        '  rcases hn with '+' | '.join(['rfl']*len(data))]
out += [f'  · exact witness_{n}' for n in sorted(data)]
out += ['','end NakaoChecks','']
Path('Witnesses.lean').write_text('\n'.join(out),encoding='utf8')
