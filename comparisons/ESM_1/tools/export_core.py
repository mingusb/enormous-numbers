from pathlib import Path
import os,subprocess,json,hashlib,re,tempfile
root=Path(__file__).resolve().parents[1]
out=root/'audit';p=root/'proof'
env=dict(os.environ,LEAN_PATH=str(root/'build'))
base="""Quot Quot.mk Quot.lift Quot.ind Classical.choice Quot.sound propext
Nat.add Nat.sub Nat.mul Nat.pow Nat.gcd Nat.div Nat.mod Nat.beq Nat.ble
Nat.land Nat.lor Nat.xor Nat.shiftLeft Nat.shiftRight String.ofList
Char.ofNat List eagerReduce Nat String String.mk Char optParam autoParam
semiOutParam outParam""".split()
mods=(out/'roots.txt').read_text().split()
with tempfile.TemporaryDirectory() as tmp:
 f=Path(tmp)/'graph.ndjson'
 with f.open('wb') as w:
    subprocess.run(['leanexport','Catalogue','--',*base,*mods],cwd=p,env=env,stdout=w,check=True)
 with f.open('rb') as w:
    sha=hashlib.file_digest(w,'sha256').hexdigest()
 print(len(mods),'theorems plus primitives,',f.stat().st_size,'bytes',sha,flush=True)
 for ok in [True,False]:
    opts={'use_stdin':True,'permitted_axioms':['propext','Quot.sound']+(['Classical.choice'] if ok else []),
    'unpermitted_axiom_hard_error':True,'nat_extension':True,'string_extension':True,'print_success_message':True,'pp_to_stdout':True}
    path=Path(tmp)/'config.json';path.write_text(json.dumps(opts))
    with f.open('rb') as inp:
        r=subprocess.run([os.environ.get('NANODA','nanoda_bin'),str(path)],stdin=inp,cwd=p,env=env,text=True,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
    if ok:
        assert r.returncode==0 and re.search(r'Checked [1-9]\d* declarations with no errors',r.stdout),r.stdout[-1500:]
        print(r.stdout.strip()[-490:],flush=True)
    else:
        assert r.returncode!=0 and 'unpermitted axiom "Classical.choice"' in r.stdout,r.stdout[-1200:]
        print('Negative control passed. The identical graph was rejected after removing Classical.choice from the permitted axioms.')

