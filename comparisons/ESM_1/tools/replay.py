from pathlib import Path
import subprocess,os,json,concurrent.futures as cf,hashlib,time,re
base=Path(__file__).resolve().parents[1]
proof=base/'proof'
target=base/'audit'/'independent'
target.mkdir(exist_ok=True,parents=True)
def dig(path):return hashlib.sha256(path.read_bytes()).hexdigest()
core="Calculus Combinators Lamps Emulation Census Signals Transversals Constraints Mergers Decisions Graphs Trees Interaction Traces Returns Experiments Sixteen Extension LampsNaming Comparisons Order Catalogue".split()
extras="Language ColorTypes Naming MovingDepth".split()
def run(pair):
  mod,exe=pair
  name=Path(exe).name
  sr=proof/(mod+'.lean')
  if not sr.exists():raise RuntimeError(mod)
  r=target/(mod+'-'+name+'.json');log=r.with_suffix('.log')
  env=os.environ.copy()
  env['LEAN_PATH']=str(base/'build')+((':'+env['MATH16']) if mod in extras else '')
  sig={'module':mod,'tool':name,'sha256':dig(sr),'olean':dig(base/'build'/(mod+'.olean'))}
  if r.exists() and json.loads(r.read_text())['key']==sig and json.loads(r.read_text())['okay']:
    print('cached',mod,name,flush=True);return True
  t=time.monotonic()
  cmd=[exe]+(['--config:lazyDelta=8192'] if name=='lean4lean' else [])+[mod]
  with log.open('w') as f:
    proc=subprocess.run(cmd,env=env,cwd=proof,stdout=f,stderr=subprocess.STDOUT)
  s=log.read_text()
  ok=(proc.returncode==0 and (name!='lean4lean' or (mod=='Catalogue' and re.search('checked 0 declarations',s) is not None) or re.search(r'checked [1-9]\d* declarations',s) is not None))
  r.write_text(json.dumps(dict(key=sig,okay=ok,status=proc.returncode,seconds=round(time.monotonic()-t,2),summary=s[-160:]),indent=2))
  print('ok' if ok else 'FAILED',mod,name,round(time.monotonic()-t,1),s[-95:].strip() if s else '',flush=True)
  return ok
def both(m):return [(m,'leanchecker'),(m,os.environ.get('LEAN4LEAN','lean4lean'))]
if __name__=='__main__':
  with cf.ThreadPoolExecutor(3) as p:
    assert all(list(p.map(run,both(core[0]))))
    result=list(p.map(run,[t for m in core[1:] for t in both(m)]))
  for m in extras:
    result+=[run(k) for k in both(m)]
  assert all(result)

