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
    """Each dot is a proved floor on the number of iterations at that input."""
    levels = {'':0,'1':0,'n':1,'T(n)':1,'J(n)':2,'G(n)':2,'H(n)':2,'B(n)':2,
              'K(n)':2,'U(n)':2,'M(n)':3,'V(n)':4,'Z(n)':5,'Y(n)':6}
    labels = ['1','n','J(n)','M(n)','V(n)','Z(n)','Y(n)']
    colours = ['456078','11847D','166085','734190','BB5811','A02A4A','932055']
    tex = [r'\begin{tikzpicture}[x=1pt,y=1pt,baseline]',
           r'\definecolor{spine}{HTML}{658094}', r'\definecolor{light}{HTML}{D8E1E7}']
    for k,c in enumerate(colours):
        tex.append(rf'\definecolor{{lev{k}}}{{HTML}}{{{c}}}')
    split = max(40,(len(data)+1)//2)
    step = 418/(split-1)
    for part,items in enumerate([data[:split],data[split:]]):
        if not items:
            continue
        base = 130*(1-part)
        n = len(items)
        def p(j):
            return j*step,base+levels[items[j][1]]*15
        for i,lab in enumerate(labels):
            y = base+i*15
            tex.append(rf'\draw[light,line width=.47pt] (-3,{y})--({(n-1)*step+3:.2f},{y});')
            tex.append(rf'\node[anchor=east,text=lev{i},inner sep=0,font=\small] at (-7,{y})' +
                       r'{\(\boldsymbol{'+lab+r'}\)};')
        for i,(_,bound,_) in enumerate(items):
            rec = part*split+i+1
            x,y = p(i)
            if rec%5==0:
                tex.append(rf'\draw[light,densely dotted] ({x:.2f},{base-4})--({x:.2f},{base+92});')
            f = r'\bfseries' if rec%5==0 else ''
            tex.append(rf'\node[font=\sffamily\fontsize{{8.4}}{{9}}\selectfont{f},inner sep=0pt] at ({x:.2f},{base-12})' +
                       rf'{{\hyperref[entry:{rec}]{{{rec}}}}};')
        for i in range(1,n):
            x,y = p(i)
            a,b = p(i-1)
            tex.append(rf'\draw[spine,line width=1pt] ({a:.2f},{b}) .. controls +({step*.44:.2f},0) and +({-step*.44:.2f},0) .. ({x:.2f},{y});')
        for i,(_,bound,_) in enumerate(items):
            rec = part*split+i+1
            c = levels[bound]
            x,y = p(i)
            tex.append(rf'\filldraw[draw={"lev0" if not bound else "white"},fill={"lev"+str(c) if bound else "white"},line width=.8pt] ({x:.2f},{y}) circle (3.4pt);')
            if bound and bound not in labels:
                tex.append(rf'\node[font=\small,inner sep=.4pt,fill=white] at ({x:.2f},{y+9.4})' +
                           rf'{{\hyperref[entry:{rec}]{{\({bound[0]}\)}}}};')
        for rec,txt in ([(9,'9. Bit queries'),(21,'21. One message'),(35,'35. Program outputs')]
                         if not part else [(51,'51. Sensors'),(60,'60. Detectors'),(65,'65. Last change'),(75,'75. Nested tests')]):
            j = rec-part*split-1
            if j<0 or j>=n:
                continue
            x,y = p(j)
            h = base+101
            dx = -13 if rec==60 else 12 if rec==65 else 0
            tex.append(rf'\draw[lev{levels[items[j][1]]},line width=.65pt] ({x:.2f},{y+4.8})--({x:.2f},{h-6});')
            tex.append(rf'\node[font=\sffamily\bfseries\fontsize{{8.6}}{{10}}\selectfont,inner sep=0pt] at ({x+dx:.2f},{h})' +
                       rf'{{\hyperref[entry:{rec}]{{{txt}}}}};')
    tex.append(r'\end{tikzpicture}')
    big = sum(levels[b]>=3 for _,b,_ in data)
    hard = sum(levels[b]>=5 for _,b,_ in data)
    return (rf'\gdef\bigjumps{{{big}}}\gdef\hardjumps{{{hard}}}\gdef\jumpcount{{{len(data)-1}}}' + '\n' +
            '\n'.join(tex)+'\n')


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
                       'Y(n)':f'repeatOp unit (Echo.depthMax {x}) {x}',
                       'B(n)':f'repeatOp unit (Front.gain {x}) {x}',
                       'K(n)':f'repeatOp unit (Front.speed (Front.gain {x})) {x}'}
                expected = f'theorem {gap} : {rhs[bound]} < {y} :='
                if ' '.join(expected.split()) not in ' '.join(text.split()):
                    raise ValueError(f'Check bound for {gap}')
            (out/f'code-{i}.tex').write_text(r'\noindent'+r'\hfill'.join(body)+'%\n')
    (out/'growth.tex').write_text(graph(data))
