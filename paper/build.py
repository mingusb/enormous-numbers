"""Render one paper edition from a verified proof bundle. No proof work runs here."""
from pathlib import Path
from hashlib import sha256
from datetime import datetime
from zoneinfo import ZoneInfo
from zipfile import ZipFile
import json
import csv
import os
import re
import shutil
import subprocess
import sys
from figures import make, paper_years, year_axis

PAPER = Path(__file__).resolve().parent
HERE = PAPER.parent
OUT = HERE / '.build' / 'white'
OUT.mkdir(exist_ok=True,parents=True)
PDF = 'Enormous finite numbers in Lean - Increasing jumps.pdf'
BASE = [('First appearances of tree colors', 'entry'),
        ('Diagonal growth operators', 'secondEntry'),
        ('A ladder of function types', 'thirdEntry')]


def check_numbered_references(source, n, reports):
    """A reference to an earlier theorem family may stop before the latest record."""
    text = source.replace(r'\recordid', f'{n:03}')
    for label in re.findall(r'\\lean\{([\w.]*[A-Za-z]\d{3})\}', text):
        if not any(key == label or key.endswith('.'+label) for key in reports):
            raise ValueError('No axiom report for the cited theorem '+label)


def prepare():
    records = json.loads((HERE / 'records.json').read_text())
    names = BASE + [(r['title'], r['entry']) for r in records]
    info = json.loads((HERE / 'verification.json').read_text())
    n = len(names)
    digest = sha256((HERE / 'TreeColors.zip').read_bytes()).hexdigest()
    if info['record'] != n or info['entry'] != names[-1][1] or info['bundle_sha256'] != digest:
        raise ValueError("Proof ledger and verified archive differ")
    with ZipFile(HERE / 'TreeColors.zip') as archive:
        proof = archive.read('Standalone.lean')
        if sha256(proof).hexdigest() != info['standalone_sha256'] or proof != (HERE/'lean'/'Standalone.lean').read_bytes():
            raise ValueError('Standalone mismatch')
        if n >= 107:
            coins = archive.read('CoinTrees107.lean')
            if coins != (HERE/'lean'/'CoinTrees107.lean').read_bytes():
                raise ValueError('The fair-coin proof has changed since verification')
            roots = re.findall(r'^#print axioms (\S+)$', coins.decode(), re.M)
            if len(roots) != 21 or set(roots) != set(info.get('companion_axioms', {})):
                raise ValueError('Incomplete fair-coin certificate')
            for k in ('bitPrice','seven','early','openingBound','oneWalker','fullExperiment',
                      'meanMinimum','mean107','identifies107','bestDepth'):
                if 'ReturnLaw.Fair.'+k not in roots:
                    raise ValueError('Missing decision-tree theorem '+k)
            for k in ('total107','word107','labels107','rare107'):
                if 'TreeColors.StrictOrder.'+k not in info['module_axioms']:
                    raise ValueError('Missing comparison theorem '+k)
    for theorem in ('allMargins','allGaps','allRatios','increasingGaps','increasingRatios','gapCount','gapHeights','ratioHeights'):
        if 'TreeColors.Acceleration.' + theorem not in info['module_axioms']:
            raise ValueError('Missing growth theorem ' + theorem)
    dt = datetime.fromisoformat(info['checked_utc']).astimezone(ZoneInfo('America/Denver'))
    variables = {'editiondate':dt.strftime('%d %B %Y'), 'totalrecords':n, 'recordid':f'{n:03}', 'prevnum':n-1,'jumpdepth':n-77,
                 'leanversion':info['lean'], 'digestfirst':digest[:32], 'digestlast':digest[32:]}
    (OUT / 'edition.tex').write_text(''.join('\\newcommand{\\'+a+'}{'+str(b)+'}\n'
                                              for a,b in variables.items()))
    content = []
    reports = info['module_axioms'] | info.get('companion_axioms', {})
    for guide in ('overview.tex', 'finale.tex', 'coagulation.tex', 'universal.tex', 'returns.tex', 'acceleration.tex', 'references.tex'):
        check_numbered_references((PAPER/guide).read_text(), n, reports)
    for i,(title,entry) in enumerate(names,1):
        fn = f'{i:03}.tex'
        page = (PAPER/fn).read_text()
        check_numbered_references(page, n, reports)
        if page.count('\\recpage{')!=1 or page.count('\\begin{method}')!=1 or ('\\lean{'+entry+'}') not in page:
            raise ValueError(f'{fn} must have one entry, an algorithm, and its Lean name')
        if entry.encode() not in proof:
            raise ValueError(f'Missing {entry}')
        content.append('\\input{'+fn+'}\n')
    (OUT/'entries.tex').write_text(''.join(content))
    table = [r'{\small\renewcommand{\arraystretch}{1.16}%',
             r'\begin{tabular*}{\linewidth}{@{}l@{\extracolsep{\fill}}lll@{}}\toprule',
             r'Value & Construction & Lean definition & Page\\\midrule']
    subset = list(range(1,n+1)) if n <= 7 else [1,2,3,0,n-2,n-1,n]
    if n >= 18:
        subset = [1,2,0,n-1,n] if n <= 28 else [n-1,n]
    for i in subset:
        if i == 0:
            table.append(r'\multicolumn{4}{c}{\textit{Intermediate entries appear in order in the text.}}\\')
            continue
        title,entry = names[i-1]
        label = 'entry:'+str(i)
        table.append(rf'$A_{{{i}}}$ & \hyperref[{label}]{{{title}}} & \lean{{{entry}}} & \pageref{{{label}}}\\')
    table.append(r'\bottomrule\end{tabular*}}')
    (OUT/'landmarks.tex').write_text('\n'.join(table)+'\n')
    make(PAPER,OUT,HERE,n)
    return n


def render():
    n = prepare()
    env = dict(os.environ, TEXINPUTS=f'.:{PAPER}:{OUT}/styles:')
    # Older TeX Live distributions bundle a latexminted launcher for Python < 3.14.
    if sys.version_info >= (3,14) and shutil.which('uv'):
        py = subprocess.run(['uv','python','find','--no-python-downloads','3.11'],
                            capture_output=True,text=True)
        if py.returncode==0:
            env['PATH'] = str(Path(py.stdout.strip()).parent)+os.pathsep+env['PATH']
    for rep in range(3):
        with (OUT/'build.log').open('wb') as log:
            r = subprocess.run(['pdflatex','-file-line-error','-halt-on-error','-interaction=nonstopmode',
                                str(PAPER/'main.tex')],env=env,cwd=OUT,stdout=log,stderr=subprocess.STDOUT)
        if r.returncode:
            raise SystemExit((OUT/'build.log').read_text(errors='replace')[-1000:])
        log = (OUT/'main.log').read_text(errors='replace')
        if rep and not re.search('Rerun to get|has changed|undefined references',log):
            break
    notes = re.findall(r'^.*(?:Overfull|Warning:|Missing character|Error:|Undefined control).*$',
                       log,re.MULTILINE)
    pdf = OUT/'main.pdf'
    pages = int(re.search(r'Pages:\s+(\d+)',subprocess.check_output(['pdfinfo',pdf],text=True))[1])
    for note in notes[:16]:
        print(note)
    print(f'{pages} pages for {n} verified records')
    if '--draft' in sys.argv:
        return
    if notes or pages < n + 20:
        raise SystemExit('Check typesetting before publishing.')
    from pymupdf import open as open_pdf
    with (OUT/'LeanLines.csv').open() as fd:
        volumes = [int(row['lean_code_lines']) for row in csv.DictReader(fd)]
    with (HERE/'lean'/'Standalone.lean').open('rb') as source:
        physical = sum(1 for _ in source)
    with open_pdf(pdf) as doc:
        first = ' '.join(doc[0].get_text().split())
        peak = volumes.index(max(volumes))+1
        for line in (f'{physical:,} physical lines in Standalone.lean',
                     f'{sum(volumes):,} code lines across all {n} records',
                     f'{volumes[peak-1]:,} code lines in record {peak} (largest)'):
            if line not in first:
                raise ValueError('Check Figure 1 total: '+line)
        if not any(l.get('page')==peak and l['from'].width > 45
                   for l in doc[0].get_links()):
            raise ValueError('Check the Figure 1 link to the largest contribution')
        marks = [l for l in doc[0].get_links() if l.get('nameddest','').startswith('section.')
                 and l['from'].width < 6.5 and l['from'].height < 9.8]
        for initial in (1,2):
            points = sorted((l['from'].x0,l['page']) for l in marks
                            if (l['from'].height < 6) == (initial == 1))
            if [p[1] for p in points] != list(range(initial,n+1)):
                raise ValueError('Check Figure 1 record links')
        refs = paper_years(PAPER,n)
        def centre(mark):
            box = mark['from']
            return (box.x0+box.x1)/2, (box.y0+box.y1)/2
        dates = sorted((l for l in doc[0].get_links()
                        if l.get('nameddest','').startswith('cite.') and l['from'].width < 6.5),
                       key=centre)
        if len(dates) != n:
            raise ValueError('Check the number of Figure 1 paper links')
        if any(a['from'].intersects(b['from']) for a,b in zip(dates,dates[1:])):
            raise ValueError('Overlapping dates in Figure 1')
        tick = {}
        lo, hi = year_axis(refs)
        for year in range(lo,hi+1,40):
            [box] = doc[0].search_for(str(year))
            tick[year] = (box.y0+box.y1)/2
        end = max(tick)
        xvals = {m['page']:centre(m)[0] for m in marks}
        for i, (r,l) in enumerate(zip(refs,dates),1):
            dest = 'cite.'+r['key']
            x, y = centre(l)
            predicted = tick[lo]+(int(r['year'])-lo)*(tick[end]-tick[lo])/(end-lo)
            if (l['nameddest']!=dest or l['page'] < n+19 or abs(x-xvals[i])>.05
                    or abs(y-predicted)>1.2):
                raise ValueError('Check date or bibliography link at record '+str(i))
            head = doc[i].get_text(clip=(0,0,612,62))
            if (r['year'] not in head or 'Related paper' not in head
                    or not any(t.get('nameddest')==dest and t['from'].y0<62
                               for t in doc[i].get_links())):
                raise ValueError('Check header citation for record '+str(i))
        for i in range(1,n+1):
            text = doc[i].get_text()
            if f'{volumes[i-1]:,} Lean code lines' not in ' '.join(text.split()):
                raise ValueError(f'Check line count for record {i}')
            if not re.search(rf'Algorithm\s+{i}\b',text) or 'Lean' not in text:
                raise ValueError(f'Missing algorithm or certificate on page {i+1}')
        # The guides for 104 through 107 follow the catalogue.
        guides = (
            'How the tree in Section 104 gets its first input',
            'How a tree changes the growth rule',
            'How large is the jump from 103 to 104?',
            'What happens when two functions collide?',
            'How many zeros come before the first nonzero digit?',
            'A stronger lower bound on the number of zeros',
            'Reading 29 bits of history',
            'When does a zero mean forever?',
            'How small is the sum of the first 105 records?',
            'A distinct zero for every job and word',
            'Sixteen walks on eight tickets',
            'One probability fixes the price of every history',
            'Can we stop tossing the coin early?',
            'Where the walk lengths come from',
            'A single walker dwarfs the preceding records',
            'How to compare two growth rules',
            'What the green dots mean',
            'Verification and scope',
            'References',
        )
        for k, title in enumerate(guides, 1):
            if title not in ' '.join(doc[n+k].get_text().split()):
                raise ValueError('Missing guide page '+str(k)+' for '+title)
        # A correct printed page number can still link to the preceding algorithm.
        for page, expected in ((0, {107,n+13,n+15,n+16,n+17}), (104, {n+1,n+3}), (n+1, {n+16}),
                               (n+3, {104}), (105, {n+4,n+5}), (n+5, {104,105}),
                               (n+6, {n+2,n+3,n+5,n+16}),
                               (106, {n+7,n+8,n+9,n+10}), (n+7, {106}),
                               (n+8, {n+7}), (n+9, {105,n+8}), (n+10, {n+7,n+9}),
                               (107, {n+11,n+12,n+13,n+14,n+15}), (n+11, {n+12}),
                               (n+12, {107}), (n+13, {n+11,n+12,n+15}),
                               (n+14, {107,n+12}), (n+15, {n+8,n+14})):
            reached = {link.get('page') for link in doc[page].get_links()}
            if not expected <= reached:
                raise ValueError(f'Wrong guide link on page {page+1} to {expected - reached}')
        if '?'*2 in ''.join(p.get_text() for p in doc):
            raise ValueError('Unresolved cross-reference')
    key = json.loads((HERE/'verification.json').read_text()).get('edition_key',f'{n:03}')
    if not re.fullmatch(f'{n:03}'+r'(?:-[a-f0-9]{12})?',key):
        raise ValueError('Invalid archive key')
    existing = HERE/'FiniteRecords.pdf'
    previous = existing.read_bytes() if existing.is_file() else None
    for path in [HERE/'FiniteRecords.pdf']:
        if not path.parent.is_dir():
            continue
        tmp = path.with_suffix('.uploading.pdf')
        shutil.copyfile(pdf,tmp)
        try:
            os.replace(tmp,path)
        except PermissionError:
            if path.parent != globals().get('DOWNLOADS'):
                raise
            # Windows can keep several earlier editions locked. Leave any
            # unrecognised PDF intact and pick a fresh name instead.
            for suffix in ('current', str(n), f'{n} - {sha256(pdf.read_bytes()).hexdigest()[:8]}'):
                target = path.with_stem(f'{path.stem} - {suffix}')
                if target.exists():
                    prior = target.read_bytes()
                    if prior == pdf.read_bytes():
                        tmp.unlink()
                        path = target
                        break
                    if prior != previous and not any(prior == p.read_bytes()
                                                     for p in (HERE/'history').glob('*.pdf')):
                        continue
                try:
                    os.replace(tmp,target)
                except PermissionError:
                    continue
                path = target
                break
            else:
                raise
            print(f'Open copy locked. Saved {path.name}')
        if path.read_bytes()!=pdf.read_bytes():
            raise ValueError(f'Copy mismatch for {path}')
    print(f'{PDF}  {sha256(pdf.read_bytes()).hexdigest()[:16]}')


if __name__ == '__main__':
    render()
