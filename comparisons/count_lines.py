"""Recount implementation source ranges, including the dedicated proofs."""
from pathlib import Path
import csv, re, io, sys
from collections import defaultdict
base=Path(__file__).resolve().parent
core="ESM_1/proof/"
bench="Benchmarks/"
files={f.relative_to(base).as_posix():f.read_bytes().decode("utf-8").splitlines()
       for d in [base/core,base/bench] for f in d.glob("*.lean")}
names={"TREE(3)":"Friedman's three-color trees","BBB(1000)":"Beeping Busy Beaver","R":"Rayo's number"}
names.update({f"A{j}":n for j,n in enumerate(["Lamps on a line","Sensitive bits","Signal bank","Rooks","Forbidden distances","Permitted swaps","Binary merges","Ticket reader","Committees","Rectangle flips","Triangle-free graphs","Subsequences","Branching recursion","Interacting functions","Universal simulation","Random walks"],1)})
totals=dict.fromkeys(names,0)
parts=defaultdict(list)
seen=defaultdict(set)
def add(key,filename,start=1,end=None):
    lines=files[filename]
    if end is None: end=len(lines)
    assert 1<=start<=end<=len(lines),(key,filename)
    span=range(start,end+1)
    assert seen[filename].isdisjoint(span),(key,filename)
    seen[filename].update(span)
    parts[key].append((filename,start,end,len(span)))
    totals[key]+=len(span)
def whole(key,d,mod):
    for m in mod.split():add(key,d+m+'.lean')
# Assign each specialized implementation and its local proofs once.
# The tree search belongs to TREE, and the set representation of the last
# signal belongs to BBB. Shared syntax and the pairwise driver are excluded.
for fname in sorted(files):
    if fname.startswith(bench+'Tree'):add("TREE(3)",fname)
whole("BBB(1000)",bench,"CitedMachines BeepName SetTrace SetTables SetMoves SetCoding SourceChecks")
whole("R",bench,"RankRayoModel Duel DuelSource RayoBound BenchmarkOrder")
c=bench+'Cited.lean'
splits=[next(i for i,s in enumerate(files[c],1) if s.startswith(t))
        for t in ['-- Section 5.10.', '-- Friedman,', '-- The set-coded run lemma', 'theorem rayoBeep', 'end']]
u,v,w,x,y=splits
add("BBB(1000)",c,u,v-1)
add("TREE(3)",c,v,w-1)
add("BBB(1000)",c,w,x-1)
add("R",c,x,y-1)
whole('A1',core,'Lamps Emulation LampsNaming Comparisons MovingDepth')
whole('A2',core,'Census')
whole('A3',core,'Signals')
whole('A4',core,'Transversals')
for i,mod,marker in [(5,'Constraints','LocksExchange'),(7,'Mergers','TicketsWords'),
                    (9,'Decisions','ParityMatrix'),(11,'Graphs','GalleryRuns')]:
    f=core+mod+'.lean'
    n=files[f].index('/- '+marker+' -/')+1
    # Omit the common import preamble at the start of each split file.
    a=next(i for i,line in enumerate(files[f],1) if line.startswith('/- '))
    add(f'A{i}',f,a,n-1)
    add(f'A{i+1}',f,n)
whole('A13',core,'Trees')
whole('A14',core,'Interaction')
whole('A15',core,'Traces')
whole('A16',core,'Returns Experiments')
shared={core+m+'.lean' for m in ['Calculus','Combinators','Language','ColorTypes','Naming','Sixteen','Order','Extension','Catalogue']}|{bench+m+'.lean' for m in ['AllPairs','FinalPair','SetSyntax']}
assert set(files)-set(seen)==shared, (set(files)-set(seen))^shared
assert len(totals)==19 and all(totals.values())
assert sum(totals.values())==sum(map(len,seen.values()))
entries=re.findall(r'theorem index\d+ : A \d+ = (\w+Entry)', '\n'.join(files[core+'Sixteen.lean']))
assert len(entries)==16
for idx,e in enumerate(entries,1):
    assert any(re.search(r'\bdef\s+'+e+r'\b','\n'.join(files[p][u-1:v])) for p,u,v,_ in parts['A'+str(idx)]),e
def csvdata(detail):
    buf=io.StringIO()
    w=csv.writer(buf,lineterminator='\n')
    w.writerow(['Entry','Construction']+(['Source','First line','Last line','LoC'] if detail else ['Lean LoC']))
    for k,n in names.items():
        for x in (parts[k] if detail else [(totals[k],)]):w.writerow([k,n,*x])
    return buf.getvalue().encode()
if __name__=='__main__':
    for key,detail in [('ImplementationLines.csv',False),('SourceRanges.csv',True)]:
        t=csvdata(detail)
        if '--write' in sys.argv: (base/key).write_bytes(t)
        assert (base/key).read_bytes()==t,key
    print(csvdata(False).decode(),end='')
