#!/usr/bin/env python3
"""Check explicit dependencies, with compiler-generated helper proofs included."""
from pathlib import Path
import json, csv, re, sys
from collections import Counter
ROOT=Path(__file__).resolve().parents[1]
wd=ROOT/'audit'
g={x['name']:x for x in map(json.loads,(wd/'dependencies.jsonl').open())}
entries=['TreeColors.'+s for s in re.findall(r'theorem index\d+ : A \d+ = (\w+Entry)', (ROOT/'proof/Sixteen.lean').read_text())]
assert len(set(entries))==len(entries)==16
names={k:i for i,k in enumerate(entries,1)}
assert not [x for x in g.values() if x['kind']=='axiom']
def closure(start):
    seen=set()
    todo=[start]
    while todo:
        x=todo.pop()
        if x in seen: continue
        seen.add(x)
        todo+=g[x]['deps']
    return seen
pairs=[]
for key,i in names.items():
    reach=closure(key)
    for other,j in names.items():
        if i!=j:pairs.append((i,j,other in reach))
assert len(pairs)==240 and not any(p[2] for p in pairs)
with (wd/'definition-pairs.csv').open('w') as out:
    w=csv.writer(out);w.writerow(['definition','other_entry','depends_on_other']);w.writerows(pairs)
jumps={'TreeColors.PlotScale.'+a.split('.')[1][:-5]+'Jump' for a in entries[1:]}
used=closure('Sixteen.strict')
assert jumps <= used,sorted(jumps-used)
print('Checked 240 directed pairs. No entry definition reaches another entry. Distinct algorithms remain a mathematical assessment.')
print('All 15 local inequalities contribute to Sixteen.strict.')
print('Kernel graph:',len(g),'project declarations. Strict order uses',len(used),'of them.')
print('Explicit graph nodes by kind:',dict(Counter(x['kind'] for x in g.values())))
core="Calculus Combinators Lamps Emulation Census Signals Transversals Constraints Mergers Decisions Graphs Trees Interaction Traces Returns Experiments Sixteen Extension LampsNaming Comparisons Order Catalogue".split()
def exportable(x):
    return (x['module'] in core and x['kind']=='theorem' and x['line'] and
       x['module'] in ('Sixteen','Experiments','Extension','Comparisons','Order') and
       not x['name'].startswith('_private.') and re.fullmatch(r'[A-Za-z_][A-Za-z0-9_.]*',x['name']) and
       not any(a.startswith(('proof_','match_','_','inst')) or a=='eq_def' for a in x['name'].split('.')))
roots=sorted(set(x['name'] for x in g.values() if exportable(x))|jumps)
(wd/'roots.txt').write_text('\n'.join(roots)+'\n')
print(len(roots),'root declarations selected for independent export.')

