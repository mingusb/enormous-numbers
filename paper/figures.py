"""Build the comparison curve and extract Lean source directly from the checked ZIP."""
import json
import re
from zipfile import ZipFile


def extract(archive, part):
    module, names = part.split(':')
    source = archive.read(module+'.lean').decode()
    found = []
    for selector in names.split():
        name,_,lines = selector.partition('#')
        head = r'^(?:def|inductive|abbrev|structure|noncomputable def) '+re.escape(name)+r'\b'
        m = re.search(head+r'[^\n]*(?:\n(?:[ \t]+|termination_by |decreasing_by |deriving )[^\n]*)*',
                      source, re.MULTILINE)
        if not m:
            raise ValueError(f'No declaration {name} in {module}')
        block = m[0].splitlines()
        if lines:
            lo,hi = map(int,lines.split('-'))
            if not 1 <= lo <= hi <= len(block):
                raise ValueError(selector)
            block = block[lo-1:hi]
        excerpt = '\n'.join(block)
        if excerpt not in source:
            raise ValueError('Incorrect line extraction '+selector)
        found.append(excerpt)
    return '\n'.join(found)+'\n'


def graph(data):
    n = len(data)
    # A single scale for the entire sequence. The gaps are ordinal only.
    w = 427/(n-1)
    h = 64/(n-1)
    def p(i):
        return f'({i*w:.2f},{i*h:.2f})'
    tex = [r'\begin{tikzpicture}[x=1pt,y=1pt,baseline]',
           r'\definecolor{lineink}{HTML}{12677C}',
           r'\definecolor{tint}{HTML}{E6F1F2}',
           r'\draw[mute!65,line width=.32pt] (-13,-17)--(440,-17);']
    for i in range(n):
        tex.append(rf'\draw[thin,black!16] ({w*i:.2f},-17) -- {p(i)};')
    for i,(label,bound,_) in enumerate(data):
        if i:
            a,b = p(i-1),p(i)
            seg = (a + f' .. controls +({w*.47:.2f},0) and +(-{w*.47:.2f},0) .. ' + b)
            tex.append(rf'\draw[lineink,line width=1.35pt] {seg};')
            tex.append(rf'\node[text=lineink,fill=white,inner sep=.8pt,font=\small\bfseries]'
                       rf' at ({(i-.5)*w:.2f},{(i-.5)*h-10:.2f}) ' + r'{\(\boldsymbol{'+bound+r'}\)};')
        tex.append(rf'\filldraw[fill=lineink,draw=white,line width=.85pt] {p(i)} circle (3pt);')
        tex.append(rf'\node[above=2pt,font=\small] at {p(i)} '+r'{\hyperref[entry:'+str(i+1)+r']{$A_{'+str(i+1)+r'}$}};')
        if n<=11:
            tex.append(rf'\node[below,font=\sffamily\footnotesize] at ({w*i:.2f},-18) '+r'{\hyperref[entry:'+str(i+1)+r']{'+label+r'}};')
    return '\n'.join([*tex,r'\end{tikzpicture}'])+'\n'


def make(paper,out,here,n):
    data = json.loads((paper/'figures.json').read_text())
    if len(data)!=n:
        raise ValueError('Update figures.json for the new record')
    proof = (here/'verification.json').read_text()
    with ZipFile(here/'TreeColors.zip') as archive:
        for i,(_,bound,cols) in enumerate(data,1):
            if len(cols) != 2:
                raise ValueError('Use two columns per listing')
            body = []
            for j,spec in enumerate(cols):
                code = '\n'.join(extract(archive,x) for x in spec.split(';'))
                name = f'lean-{i}-{j}.lean'
                (out/name).write_text(code)
                body.append(r'\begin{minipage}[t]{.489\linewidth}\vspace{0pt}'+
                            r'\inputminted{lean4}{'+name+r'}\end{minipage}')
            if i>=2:
                name = json.loads((here/'records.json').read_text())[i-4]['win'] if i>3 else ('secondWins' if i==2 else 'thirdWins')
                gap = name.removesuffix('Wins')+'Jump'
                if ('TreeColors.PlotScale.'+gap+'"') not in proof:
                    raise ValueError('Need a checked jump theorem for '+gap)
                text = archive.read('Standalone.lean').decode()
                labels = ['entry','secondEntry','thirdEntry']
                labels.extend(row['entry'] for row in json.loads((here/'records.json').read_text()))
                x, y = labels[i-2:i]
                rhs = {'1':f'unit {x}', 'n':f'repeatOp unit {x} {x}',
                       'T(n)':f'repeatOp unit (stack {x} {x}) {x}',
                       'J(n)':f'repeatOp unit (unit {x}) {x}',
                       'M(n)':f'repeatOp unit (Machine.best {x}) {x}',
                       'G(n)':f'repeatOp unit (Radix.window {x}) {x}'}
                expected = f'theorem {gap} : {rhs[bound]} < {y} :='
                if ' '.join(expected.split()) not in ' '.join(text.split()):
                    raise ValueError(f'Check bound for {gap}')
            (out/f'code-{i}.tex').write_text(r'\noindent'+r'\hfill'.join(body)+'%\n')
    (out/'growth.tex').write_text(graph(data))
