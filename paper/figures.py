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
    """The connected points are records. The aligned dots classify their proofs."""
    levels = {'':0,'1':0,'n':1,'T(n)':1,'J(n)':2,'G(n)':2,'H(n)':2,'B(n)':2,
              'K(n)':2,'U(n)':2,'M(n)':3,'V(n)':4,'Z(n)':5,'Y(n)':6}
    levels.update({f'D{j-77}(n)':7 for j in range(78,len(data)+1)})
    levels.update({f'R{j}(n)':7 for j in range(80,len(data)+1)})
    labels = ['1','x','J(x)','Q(x)',r'\widehat V(x)',r'\widehat Z(x)',r'\widehat Y(x)',r'D_d(x)']
    colours = ['456078','007C76','156591','694699','AC5200','B23149','7B194C','006A4E']
    n = len(data)
    step = 415/(n-1)
    tex = [r'\begin{tikzpicture}[x=1pt,y=1pt,baseline]',
           r'\definecolor{spine}{HTML}{176579}',r'\definecolor{light}{HTML}{D7E2E8}']
    for k,c in enumerate(colours):
        tex.append(rf'\definecolor{{lev{k}}}{{HTML}}{{{c}}}')
    def link(j,body):
        return r'\hyperref[entry:'+str(j)+']{'+body+'}'
    for i,lab in enumerate(labels):
        y = i*12
        tex.append(rf'\draw[light,line width=.43pt] (-3,{y})--(418,{y});')
        tex.append(rf'\node[anchor=east,text=lev{i},inner sep=0,font=\small] at (-7,{y})' +
                   r'{\(\boldsymbol{'+lab+r'}\)};')
    labels_at = {1:'Trees', 15:'Base changes', 28:'Block colours', 41:'Stacks',
                 55:'Learning', 70:'Calls'}
    labels_at = {j:t for j,t in labels_at.items() if j==1 or (n-j)*step >= 82}
    labels_at[n] = data[-1][0]
    top_radius, low_radius = min(2.32,.465*step), min(2.45,.47*step)
    for j,(_,b,_) in enumerate(data,1):
        x = (j-1)*step
        y = 118+71*(j-1)/(n-1)
        c = levels[b]
        if j==1 or (j%5==0 and n-j>=3) or j==n:
            tex.append(rf'\draw[light,densely dashed] ({x:.2f},-4)--({x:.2f},{y:.2f});')
            tex.append(rf'\node[font=\sffamily\bfseries\small,inner sep=0pt] at ({x:.2f},100)' +
                       '{'+link(j,str(j))+'};')
        if j>1:
            tex.append(rf'\draw[spine,line width=1.15pt] ({x-step:.2f},{y-71/(n-1):.2f})--({x:.2f},{y:.2f});')
            tex.append(rf'\filldraw[fill=lev{c},draw=white,line width=.48pt] ({x:.2f},{12*c}) circle ({low_radius:.2f}pt);')
        if j in labels_at:
            anchor = 'west' if j==1 else 'east' if j==n else 'center'
            tex.append(rf'\draw[spine] ({x:.2f},{y+2:.2f})--({x:.2f},{y+11:.2f});')
            tex.append(rf'\node[anchor={anchor},font=\sffamily\bfseries\footnotesize,inner sep=0pt] at ({x:.2f},{y+18:.2f})' +
                       '{'+link(j,rf'\(A_{{{j}}}\) '+labels_at[j])+'};')
    for j,(_,b,_) in enumerate(data,1):
        x = (j-1)*step
        y = 118+71*(j-1)/(n-1)
        tex.append(rf'\filldraw[fill=spine,draw=white,line width=.5pt] ({x:.2f},{y:.2f}) circle ({top_radius:.2f}pt);')
        # The clickable square is invisible and independent of the ink.
        for h in [y]+([12*levels[b]] if b else []):
            tex.append(rf'\node[inner sep=0pt] at ({x:.2f},{h:.2f})'+'{'+
                       link(j,r'\phantom{\rule{5pt}{7pt}}')+'};')
    tex.extend([r'\node[anchor=east,font=\sffamily\footnotesize\bfseries,text=mute] at (-5,100) {Record};',
                r'\end{tikzpicture}'])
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
                if i >= 81 and f'TreeColors.Certificate.leap{i:03}"' not in proof:
                    raise ValueError(f'Missing stronger rank comparison for {i}')
                if i >= 80:
                    if bound != f'R{i}(n)' or not all(f'TreeColors.Certificate.{k}{i:03}"' in proof
                            for k in ('oracle','comparison','growth','value','faster','increase','track','more')):
                        raise ValueError(f'Unchecked rank at {i}')
                    rhs[bound] = f'repeatOp unit (Summit.count Summit.rank{i} {x}) {x}'
                elif i >= 78:
                    rank = i-77
                    if bound != f'D{rank}(n)' or not all(f'TreeColors.Certificate.{k}{i:03}"' in proof
                            for k in ('oracle','comparison','growth','value','faster')):
                        raise ValueError(f'Unchecked change of rule at {i}')
                    rhs[bound] = f'repeatOp unit (Altitude.scale {rank} {x}) {x}'
                expected = f'theorem {gap} : {rhs[bound]} < {y} :='
                if ' '.join(expected.split()) not in ' '.join(text.split()):
                    raise ValueError(f'Check bound for {gap}')
            (out/f'code-{i}.tex').write_text(r'\noindent'+r'\hfill'.join(body)+'%\n')
    (out/'growth.tex').write_text(graph(data))
