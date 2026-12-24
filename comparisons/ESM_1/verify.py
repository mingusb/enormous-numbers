#!/usr/bin/env python3
"""Rebuild the sixteen definitions, comparison proofs and independent checks."""
from __future__ import annotations
import argparse
from pathlib import Path
import hashlib, json, os, re, subprocess, sys, time

ROOT=Path(__file__).resolve().parent
PROOF=ROOT / 'proof'
TOOLS=ROOT / 'tools'
BUILD=ROOT / 'build'
AUDIT=ROOT / 'audit'
CORE="Calculus Combinators Lamps Emulation Census Signals Transversals Constraints Mergers Decisions Graphs Trees Interaction Traces Returns Experiments Sixteen Extension LampsNaming Comparisons Order Catalogue".split()
EXTRA="Language ColorTypes Naming MovingDepth".split()
AXIOMS={'Classical.choice','propext','Quot.sound'}

def require(test, reason):
    if not test:
        raise SystemExit(reason)

def digest(p):
    return hashlib.sha256(p.read_bytes()).hexdigest()

def check_source():
    manifest=ROOT/'checksums.sha256'
    if manifest.is_file():
        for row in manifest.read_text().splitlines():
            h,name=row.split('  ',1)
            require(digest(ROOT/name)==h,"Changed file: "+name)
    require(set(CORE+EXTRA)=={p.stem for p in PROOF.glob('*.lean')},'Unexpected list of Lean modules')

def run(args,cwd,env,log=None):
    proc=subprocess.run(args,cwd=cwd,env=env,text=True,encoding='utf8',
                        stdout=subprocess.PIPE if log else None,stderr=subprocess.STDOUT)
    if log:
        log.write_text(proc.stdout)
    if proc.returncode:
        if log:print(proc.stdout[-3000:])
        raise SystemExit("Check failed: "+" ".join(map(str,args)))
    return proc.stdout or ''

def main():
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--all',action='store_true',help='Also build the Mathlib modules and audit dependencies.')
    ap.add_argument('--external',action='store_true',help='Run all checks plus LeanChecker, Lean4Lean and Nanoda.')
    ap.add_argument('-j','--jobs',type=int,default=6,help='Number of Lean worker threads.')
    options=ap.parse_args()
    complete=options.all or options.external
    require(__debug__,'Run Python without -O.')
    check_source()
    base=dict(os.environ,LEAN_ABORT_ON_PANIC='1',LEAN_PATH=str(BUILD))
    path=os.environ.get('MATH16','')
    if complete:
        require(path,'Set MATH16 to the compiled Mathlib search path (see README).')
        base['MATH16']=os.pathsep.join(str(Path(t).resolve()) for t in path.split(os.pathsep) if t)
    version=subprocess.check_output(['lean','--version'],env=base,cwd=ROOT,text=True).strip()
    print(version,flush=True)
    require(re.search(r'\b4\.36\.0\b',version),'Expected Lean 4.36.0.')
    BUILD.mkdir(exist_ok=True)
    AUDIT.mkdir(exist_ok=True)
    modules=CORE+(EXTRA if complete else [])
    records={}
    for i,m in enumerate(modules,1):
        env=base.copy()
        if m in EXTRA:env['LEAN_PATH']+=os.pathsep+env['MATH16']
        source=PROOF/(m+'.lean')
        imports=re.findall(r'^import\s+(\S+)',source.read_text(),re.M)
        require(all(u in records or u=='Init' or (m in EXTRA and u.startswith('Mathlib.')) for u in imports),
                'Unexpected import order in '+m)
        start=time.monotonic()
        print(f'[{i:2d}/{len(modules)}] {m}',flush=True)
        log=AUDIT/(m+'.log')
        listing=run(['lean','-j'+str(options.jobs),'-o',str(BUILD/(m+'.olean')),source.name],PROOF,env,log)
        require('sorryAx' not in listing and 'uses \'sorry\'' not in listing, 'Placeholder in '+m)
        reports=re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",listing)
        require(len(reports)==len(re.findall(r'^#print axioms ',source.read_text(),re.M)), 'Missing axiom report in '+m)
        for name,ax in reports:
            found={a.strip() for a in ax.split(',') if a.strip()}
            require(found<=AXIOMS, name+': unexpected axioms '+str(found-AXIOMS))
        records[m]=dict(sha256=digest(source),reports=reports,seconds=round(time.monotonic()-start,2))
    (AUDIT/'build.json').write_text(json.dumps(dict(lean=version,modules=records),indent=2)+'\n')
    print(sum(len(x['reports']) for x in records.values()),'axiom reports checked.',flush=True)
    if complete:
        env=dict(base,LEAN_PATH=base['LEAN_PATH']+os.pathsep+base['MATH16'])
        run(['lean','-j'+str(options.jobs),str(TOOLS/'DependencyGraph.lean')],AUDIT,env)
        run([sys.executable,str(TOOLS/'verify_graph.py')],ROOT,base)
    if options.external:
        for name in ['replay','export_core']:
            run([sys.executable,'-u',str(TOOLS/(name+'.py'))],ROOT,base)
    print('All requested checks passed.',flush=True)

if __name__=='__main__':main()

