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
    """The ordinate is a certified iteration count above the first gap.
    Colour alone distinguishes the arrow bounds. Use one point per gap."""
    levels = {'':0,'1':0,'n':1,'T(n)':1,'J(n)':2,'G(n)':2,'H(n)':2,'B(n)':2,
              'K(n)':2,'U(n)':2,'M(n)':3,'V(n)':4,'Z(n)':5,'Y(n)':6}
    levels.update({f'D{j-77}(n)':7 for j in range(78,len(data)+1)})
    levels.update({f'R{j}(n)':7 for j in range(80,len(data)+1)})
    keys = ['1','x','J(x)','Q(x)',r'\widehat V(x)',r'\widehat Z(x)',r'\widehat Y(x)',r'D_d(x)']
    colours = ['455D6D','0097A9','1065B0','7447A4','BE6000','C12642','811353','00613D']
    count = len(data)-1
    last = count-1
    w, h = 413, 130
    step = w/last
    tex = [rf'\gdef\jumpcount{{{count}}}\gdef\towercount{{{last}}}',
           r'\begin{tikzpicture}[x=1pt,y=1pt,baseline]',
           r'\definecolor{spine}{HTML}{24546D}',r'\definecolor{light}{HTML}{D1DFE6}']
    for k,c in enumerate(colours):
        tex.append(rf'\definecolor{{lev{k}}}{{HTML}}{{{c}}}')
    def node(x,y,body,anchor='center',sty='text=mute',font=r'\sffamily\bfseries\small'):
        tex.append(rf'\node[anchor={anchor},font={font},inner sep=0pt,{sty}] at ({x:.2f},{y:.2f})'+'{'+body+'};')
    def link(j,body):
        return r'\hyperref[entry:'+str(j)+']{'+body+'}'
    stride = 10 if count<116 else 20
    ticks = [v for v in range(stride,count,stride) if count-v>=.56*stride]
    for i in [1,*ticks,count]:
        x = (i-1)*step
        tex.append(rf'\draw[light,line width=.42pt,densely dashed] ({x:.2f},0)--({x:.2f},{(i-1)*h/last:.2f});')
        node(x,-13,link(i+1,str(i)))
    node(-10,-13,'Gap','east')
    for j in [0,*range(2*stride,last-6,2*stride),last]:
        y = j*h/last
        tex.append(rf'\draw[light,line width=.46pt] (-3,{y:.2f})--({w},{y:.2f});')
        node(-9,y,str(j),'east')
    node(0,h+13,'Guaranteed tower steps above the first gap','west','text=ink')
    node(w,h+13,rf'$g_{{{count}}}>T^{{[{last}]}}(g_1)$','east','text=link',r'\normalsize')
    tex.append(rf'\draw[spine,line width=1pt] (0,0) -- ({w},{h});')
    node(15,105,r'One step from 4','west','text=link',r'\sffamily\bfseries\footnotesize')
    node(15,84,r'$T(4)=2^{2^{2^2}}=65{,}536$','west','text=ink,fill=white,outer sep=0pt,inner sep=2pt',r'\normalsize')
    node(15,64,r'$T(65{,}536)$ has $65{,}536$ twos.','west','text=ink,fill=white,outer sep=0pt,inner sep=2pt',r'\small')
    node(w-12,37,r'Each dot opens the corresponding record.','east','text=mute,fill=white,inner sep=2pt',r'\sffamily\footnotesize')
    node(w-12,19,r'$g_j=A_{j+1}-A_j$','east','text=link,fill=white,inner sep=2pt',r'\normalsize')
    marks = {1:r'$g_1$',count//2:rf'$g_{{{count//2}}}$'}
    for i,(_,b,_) in enumerate(data[1:],1):
        x, y = (i-1)*step, (i-1)*h/last
        rad=min(2.43,step*.48)
        c = levels[b]
        if i in marks:
            node(x+6,y+12,marks[i],sty='text=link',font=r'\small')
        tex.append(rf'\filldraw[fill=lev{c},draw=white,line width=.42pt] ({x:.2f},{y:.2f}) circle ({rad:.2f}pt);')
        node(x,y,link(i+1,r'\phantom{\rule{4pt}{7pt}}'))
    node(-10,-36,r'$k$','east','text=ink',r'\normalsize')
    for i,(xx,t) in enumerate(zip([0,39,78,132,186,244,301,357],keys)):
        tex.append(rf'\fill[lev{i}] ({xx},-36) circle (2.6pt);')
        node(xx+7,-36,r'\(\boldsymbol{'+t+r'}\)','west',f'text=lev{i}',r'\small')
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
                if i > 91:
                    if bound != f'R{i}(n)' or not all(f'TreeColors.Certificate.{k}{i:03}"' in proof
                            for k in ('value','faster','increase','more','leap')):
                        raise ValueError(f'Unchecked independent construction at {i}')
                    rhs[bound] = f'repeatOp unit (Summit.count Summit.rank{i} {x}) {x}'
                elif i >= 80:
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
