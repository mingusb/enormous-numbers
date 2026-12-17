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


def folded(data):
    """Each horizontal run increases in height. Turns continue the same curve."""
    n = len(data)
    rows = (n + 13) // 14
    width = 382
    rise = 33 if rows < 4 else 24 if rows == 4 else 16
    pitch = rise + (39 if rows < 5 else 36)
    pos = []
    for row in range(rows):
        count = n // rows + int(row < n % rows)
        for i in range(count):
            t = i/(count-1)
            x = width*(1-t if row%2 else t)
            pos.append((x, pitch*row+rise*t, row))
    tex = [r'\begin{tikzpicture}[x=1pt,y=1pt,baseline]',
           r'\definecolor{lineink}{HTML}{12677C}',
           r'\definecolor{tint}{HTML}{DAECEE}']
    for i,(_,k,_) in enumerate(data):
        x,y,row = pos[i]
        here = f'({x:.2f},{y:.2f})'
        if i:
            a,b,prev = pos[i-1]
            start = f'({a:.2f},{b:.2f})'
            if row == prev:
                dx = (x-a)*.43
                controls = f'+({dx:.2f},0) and +({-dx:.2f},0)'
                kx,ky = (a+x)/2,(b+y)/2-10
            else:
                dx = 14 if row%2 else -14
                controls = f'+({dx},0) and +({dx},0)'
                kx,ky = x+dx*1.78,(b+y)/2
            tex.append(r'\draw[lineink,line width=1.3pt] '+
                       f'{start} .. controls {controls} .. {here};')
            tex.append(r'\node[text=lineink,inner sep=0pt,font=\small\bfseries] at '+
                       f'({kx:.2f},{ky:.2f}) '+r'{\hyperref[entry:'+str(i+1)+
                       r']{\(\boldsymbol{'+k+r'}\)}};')
        if i == n-1:
            tex.append(rf'\fill[tint] {here} circle (5.5pt);')
        tex.append(rf'\filldraw[fill=lineink,draw=white,line width=.8pt] {here} circle (3pt);')
        tex.append(rf'\node[above=2pt,font=\small] at {here} '+
                   r'{\hyperref[entry:'+str(i+1)+r']{$A_{'+str(i+1)+r'}$}};')
    return '\n'.join([*tex,r'\end{tikzpicture}'])+'\n'


def graph(data):
    if len(data) >= 18:
        return folded(data)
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
                       'G(n)':f'repeatOp unit (Radix.window {x}) {x}',
                       'H(n)':f'repeatOp unit (Stair.height {x}) {x}',
                       'U(n)':f'repeatOp unit (Plans.haul {x}) {x}',
                       'V(n)':f'repeatOp unit (Beacons.chain {x}) {x}',
                       'Z(n)':f'repeatOp unit (Signals.depth {x}) {x}',
                       'B(n)':f'repeatOp unit (Front.gain {x}) {x}',
                       'K(n)':f'repeatOp unit (Front.speed (Front.gain {x})) {x}'}
                expected = f'theorem {gap} : {rhs[bound]} < {y} :='
                if ' '.join(expected.split()) not in ' '.join(text.split()):
                    raise ValueError(f'Check bound for {gap}')
            (out/f'code-{i}.tex').write_text(r'\noindent'+r'\hfill'.join(body)+'%\n')
    (out/'growth.tex').write_text(graph(data))
