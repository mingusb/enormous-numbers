"""Build the comparison curve and extract Lean source directly from the checked ZIP."""
import csv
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



PRIMARY = [('TreeColors',), ('ColorDiagonal','ColorScale'), ('ColorTypes','ColorThirdScale')]
COMMON = {'Standalone.lean','CoinTrees107.lean','Check.lean','Opening.lean','RankRayoModel.lean','TreeColorsVictory.lean'}


def measure(text):
    """Return Lean source lines and physical lines. Nested block comments may span lines."""
    lines = text.splitlines()
    depth = 0
    quote = ''
    code = 0
    for row in lines:
        pos = 0
        used = bool(quote and row.strip())
        while pos < len(row):
            pair = row[pos:pos+2]
            ch = row[pos]
            if depth:
                if pair in ('/-','-/'):
                    depth += 1 if pair == '/-' else -1
                    pos += 2
                else:
                    pos += 1
            elif quote:
                if ch == '\\' and quote == '"':
                    pos += 2
                else:
                    if ch == quote:
                        quote = ''
                    pos += 1
            elif pair == '--':
                break
            elif pair == '/-':
                depth += 1
                pos += 2
            else:
                if not ch.isspace():
                    used = True
                if ch in ('"','«'):
                    quote = '"' if ch == '"' else '»'
                pos += 1
        code += used
    if depth or quote:
        raise ValueError('Unterminated Lean comment or string')
    return code, len(lines)


def volumes(archive, records):
    """Assign each module once, at the record that introduces it."""
    groups = [*PRIMARY, *(row['modules'] for row in records)]
    files = [name+'.lean' for group in groups for name in group]
    available = {name for name in archive.namelist() if name.endswith('.lean')} - COMMON
    if len(files) != len(set(files)) or set(files) != available:
        raise ValueError('Each record module must be counted exactly once')
    summary = []
    for i, group in enumerate(groups,1):
        sizes = [measure(archive.read(m+'.lean').decode('utf8')) for m in group]
        code, raw = map(sum,zip(*sizes))
        if not 0 < code <= raw:
            raise ValueError(f'Invalid Lean line count at record {i}')
        summary.append((i,code,raw,len(group),' '.join(group)))
    return summary


def save_counts(out, rows):
    with (out/'LeanLines.csv').open('w',encoding='utf8',newline='') as f:
        w = csv.writer(f,lineterminator='\n')
        w.writerow(['record','lean_code_lines','physical_lines','module_count','modules'])
        w.writerows(rows)
    (out/'linecounts.tex').write_text(''.join(
        rf'\expandafter\def\csname recordlines{i}\endcsname'+'{'+format(code,',')+'}\n'
        for i,code,*_ in rows))


def paper_years(paper, n):
    """One selected reference per challenge, checked against its bibliography entry."""
    with (paper.parent/'PaperYears.csv').open(encoding='utf8',newline='') as f:
        rows = list(csv.DictReader(f))
    if [r['record'] for r in rows] != [str(i) for i in range(1,n+1)]:
        raise ValueError('PaperYears.csv needs one row per record, in order')
    bib = (paper/'references.tex').read_text().split(r'\end{thebibliography}')[0]
    items = re.findall(r'\\bibitem\{([^}]+)\}(.*?)(?=\\bibitem\{|\Z)',bib,re.S)
    refs = dict(items)
    if len(refs) != len(items):
        raise ValueError('Duplicate bibliography key')
    for r in rows:
        key, year, url = r['key'], r['year'], r['url']
        entry = refs[key]
        # Ignore years in DOI strings and old online dates. Use the cited edition.
        published = re.sub(r'\\href\{[^}]+\}', '', entry)
        if (not re.fullmatch(r'[A-Za-z0-9-]+',key)
                or not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9 '-]*",r['topic'])
                or not re.fullmatch(r'(?:1[89]|20)\d{2}',year)
                or not re.search(r'\b'+year+r'\b',published)
                or not url.startswith('https://') or r'\href{'+url+'}' not in entry
                or r['version'] not in ('journal','proceedings','chapter','preprint')
                or (r['version']=='preprint') != ('Preprint,' in entry)):
            raise ValueError('Check citation for record '+r['record'])
    return rows


def save_dates(out, refs):
    lines = []
    for r in refs:
        status = ' preprint' if r['version']=='preprint' else ''
        lines.append(r'\expandafter\def\csname related'+r['record']+r'\endcsname{'
                     + r['topic']+r'\enspace\textbf{'+r['year']+'}'+status+r'~\cite{'+r['key']+'}}')
    (out/'paperdates.tex').write_text('\n'.join(lines)+'\n')


def year_axis(refs):
    lo = min(int(r['year']) for r in refs)//20*20
    hi = (max(int(r['year']) for r in refs)//10+1)*10
    return lo, hi


def peak_name(paper, counts):
    """Return the actual section title of the first largest contribution."""
    i = counts.index(max(counts))+1
    page = (paper/f'{i:03}.tex').read_text()
    return re.search(r'\\recpage\{([^\n]+)\}',page)[1]


def graph(data, counts, refs, file_lines, peak_title):
    """Use record numbers for all three scales. Record i ends gap i-1 for i >= 2."""
    import math
    if len(counts) != len(data) or len(refs) != len(data):
        raise ValueError("One size and date per record required")
    levels = {'':0,'1':0,'n':1,'T(n)':1,'J(n)':2,'G(n)':2,'H(n)':2,'B(n)':2,
              'K(n)':2,'U(n)':2,'M(n)':3,'V(n)':4,'Z(n)':5,'Y(n)':6}
    levels.update({f'D{j-77}(n)':7 for j in range(78,len(data)+1)})
    levels.update({f'R{j}(n)':7 for j in range(80,len(data)+1)})
    keys = ['1','x','J(x)','Q(x)',r'\widehat V(x)',r'\widehat Z(x)',r'\widehat Y(x)',r'D_d(x)']
    colours = ['455D6D','0097A9','1065B0','7447A4','BE6000','C12642','811353','00613D']
    n = len(data)
    count, last = n-1, n-2
    w, h = 392, 104
    step = w/count
    bottom, top = 40, 80000
    while min(counts) <= bottom:
        bottom /= 10
    while max(counts) >= top:
        top *= 10
    def right(v):
        return h*math.log(v/bottom)/math.log(top/bottom)
    def xx(i):
        return (i-1)*step

    tex = [rf'\gdef\jumpcount{{{count}}}\gdef\towercount{{{last}}}',
           r'\begin{tikzpicture}[x=1pt,y=1pt,baseline]',
           r'\definecolor{spine}{HTML}{24546D}',r'\definecolor{light}{HTML}{D1DFE6}',
           r'\definecolor{sizeink}{HTML}{A4430B}',r'\definecolor{trace}{HTML}{CD692B}']
    for k,c in enumerate(colours):
        tex.append(rf'\definecolor{{lev{k}}}{{HTML}}{{{c}}}')
    def node(x,y,body,anchor='center',sty='text=mute',font=r'\sffamily\bfseries\small'):
        tex.append(rf'\node[anchor={anchor},font={font},inner sep=0pt,{sty}] at ({x:.2f},{y:.2f})'+'{'+body+'};')
    def link(j,body):
        return r'\hyperref[entry:'+str(j)+']{'+body+'}'

    # A single record grid passes through all three scales. Dates occupy
    # their own band, so their links cannot cover a line-count or gap link.
    base, cap = h+10, h+62
    lo, hi = year_axis(refs)
    def yy(y):
        return base+(cap-base)*(y-lo)/(hi-lo)
    tex.append(rf'\fill[paperink!3] (0,{base}) rectangle ({w},{cap});')
    for yr in range(lo,hi+1,40):
        y = yy(yr)
        tex.append(rf'\draw[paperink!19,line width=.42pt] (-3,{y:.2f})--({w},{y:.2f});')
        node(-8,y,str(yr),'east','text=paperink',r'\sffamily\bfseries\footnotesize')
    tex.append(rf'\draw[paperink!65,line width=.55pt] (0,{base})--(0,{cap});')
    stride = 10 if n<116 else 20
    ticks = [v for v in range(stride,n,stride) if n-v>=.56*stride]
    for i in [1,*ticks,n]:
        x = xx(i)
        tex.append(rf'\draw[light!70,line width=.38pt,densely dashed] ({x:.2f},0)--({x:.2f},{cap});')
        node(x,-12,link(i,str(i)))
    # The PDF link box is narrower than the spacing between consecutive dates.
    hit_width = max(.05,step-2.15)  # hyperref adds a 1 pt border on both sides.
    for i,r in enumerate(refs,1):
        x,y = xx(i),yy(int(r['year']))
        shade = 'white' if r['version']=='preprint' else 'paperink'
        edge = 'paperink' if r['version']=='preprint' else 'white'
        a = min(2.18,.50*step)
        tex.append(rf'\filldraw[draw={edge},fill={shade},line width=.36pt] '
                   rf'({x-a:.2f},{y:.2f})--({x:.2f},{y+a:.2f})--'
                   rf'({x+a:.2f},{y:.2f})--({x:.2f},{y-a:.2f})--cycle;')
        node(x,y,r'\hyperlink{cite.'+r['key']+r'}{\phantom{\rule{'+f'{hit_width:.2f}pt'+r'}{7pt}}}')
    # Label a late outlier when its year is isolated enough for a clear callout.
    yr = int(refs[-1]['year'])
    y = yy(yr)
    if yr not in range(lo,hi+1,40) and all(
            abs(yy(int(r['year']))-y)>8 for r in refs[:-1] if xx(int(r['record']))>w-34):
        node(w-6,y,str(yr),'east','text=paperink,fill=white,inner sep=.4pt',
             r'\sffamily\bfseries\footnotesize')
    ty = cap+12
    tex.append(rf'\fill[paperink] (-3,{ty})--(0,{ty+3})--(3,{ty})--(0,{ty-3})--cycle;')
    node(8,ty,'Year of cited paper','west','text=paperink')
    tex.append(rf'\fill[spine] (136,{ty}) circle (2.5pt);')
    node(143,ty,'Tower steps from the first gap','west','text=link')
    tex.append(rf'\fill[trace] (313,{ty-2.2}) rectangle (317.4,{ty+2.2});')
    node(322,ty,'Lean lines (log)','west','text=sizeink')
    node(-10,-12,'Record','east',font=r'\sffamily\bfseries\footnotesize')
    for j in [0,*range(2*stride,last-7,2*stride),last]:
        y = j*h/last
        tex.append(rf'\draw[light,line width=.45pt] (-3,{y:.2f})--({w},{y:.2f});')
        node(-8,y,str(j),'east','text=link')
    tex.append(rf'\draw[trace!66,line width=.5pt] ({w+2},0)--({w+2},{h});')
    for power in range(0,math.ceil(math.log10(top))):
        for k in (1,3):
            v = k*10**power
            if v < bottom or v > top:
                continue
            y = right(v)
            tex.append(rf'\draw[trace,line width=.55pt] ({w+2},{y:.2f})--({w+5},{y:.2f});')
            node(w+8,y,format(v,','),'west','text=sizeink',r'\sffamily\bfseries\footnotesize')
    tex.append(rf'\draw[spine,line width=1pt] ({xx(2):.2f},0) -- ({w},{h});')
    peak = counts.index(max(counts))+1
    # Separately labelled totals keep a reader from treating the file
    # length as one challenge's ordinate on the logarithmic axis.
    tex.append(rf'\fill[white] (4,{h-44}) rectangle (214,{h-2});')
    tex.append(rf'\draw[light,line width=.7pt] (6,{h-42})--(6,{h-4});')
    for row,(value,label,ink) in enumerate([
            (file_lines, 'physical lines in '+r'\texttt{Standalone.lean}', 'ink'),
            (sum(counts), f'code lines across all {n} records', 'sizeink'),
            (counts[peak-1], f'code lines in record {peak} (largest)', 'sizeink')]):
        y = h-10-row*13.5
        node(51,y,f'{value:,}','east','text='+ink,r'\sffamily\bfseries\normalsize')
        node(57,y,label,'west','text=ink',r'\sffamily\small')
    pts = [(xx(i),right(c)) for i,c in enumerate(counts,1)]
    path = ' -- '.join(f'({x:.2f},{y:.2f})' for x,y in pts)
    tex.append(rf'\draw[trace,line width=.75pt,line join=round] {path};')
    # For collisions, put the square inside the circular marker. Do
    # not move either observation or change either scale to clear it.
    def square(i,x,y):
        r = min(1.4,step*.36)
        if i>=2 and abs(y-(i-2)*h/last)<3.65:
            r = min(r,1.06)
        tex.append(rf'\filldraw[fill=trace,draw=white,line width=.24pt] ({x-r:.2f},{y-r:.2f}) rectangle ({x+r:.2f},{y+r:.2f});')
        node(x,y,link(i,r'\phantom{\rule{2.4pt}{2.6pt}}'))
    for i,(x,y) in enumerate(pts,1):
        if i==1 or abs(y-(i-2)*h/last)>=2.76:
            square(i,x,y)
    for i,(_,b,_) in enumerate(data[1:],2):
        x, y = xx(i), (i-2)*h/last
        rad=min(2.43,step*.48)
        if 2.76<=abs(y-pts[i-1][1])<3.65:
            rad=min(rad,1.45)
        c = levels[b]
        tex.append(rf'\filldraw[fill=lev{c},draw=white,line width=.5pt] ({x:.2f},{y:.2f}) circle ({rad:.2f}pt);')
        node(x,y,link(i,r'\phantom{\rule{3.35pt}{6.8pt}}'))
        if abs(y-pts[i-1][1])<2.76:
            square(i,*pts[i-1])
    x,y = pts[peak-1]
    side = 1 if x<w*.56 else -1
    label_y = max(43, min(y-14, 54, (x-117)*h/w-9))
    tex.append(rf'\draw[trace,line width=.5pt] ({x+side*2:.2f},{y-1:.2f}) -- ({x+side*10:.2f},{label_y:.2f}) -- ({x+side*18:.2f},{label_y:.2f});')
    title = f'{peak} · {peak_title}'
    if len(title)>56:
        title = f'Record {peak} · {data[peak-1][0]}'
    if len(title)>25:
        split = min((i for i,s in enumerate(title) if s==' '), key=lambda i: abs(i-len(title)/2))
        title = r'\shortstack['+('l' if side>0 else 'r')+']{'+title[:split]+r'\\'+title[split+1:]+'}'
    node(x+side*21,label_y,link(peak,r'\color{sizeink}'+title),
         'west' if side>0 else 'east','text=sizeink,fill=white,inner sep=1pt',r'\sffamily\bfseries\footnotesize')
    node(-10,-33,r'$k$','east','text=ink',r'\normalsize')
    for i,(pos,t) in enumerate(zip([0,39,78,132,186,244,301,357],keys)):
        tex.append(rf'\fill[lev{i}] ({pos},-33) circle (2.6pt);')
        node(pos+7,-33,r'\(\boldsymbol{'+t+r'}\)','west',f'text=lev{i}',r'\small')
    return '\n'.join([*tex,r'\end{tikzpicture}'])+'\n'


def make(paper,out,here,n):
    data = json.loads((paper/'figures.json').read_text())
    if len(data)!=n:
        raise ValueError('Update figures.json for the new record')
    refs = paper_years(paper,n)
    save_dates(out,refs)
    proof = (here/'verification.json').read_text()
    records = json.loads((here/'records.json').read_text())
    with ZipFile(here/'TreeColors.zip') as archive:
        rows = volumes(archive, records)
        save_counts(out, rows)
        standalone = archive.read('Standalone.lean').decode()
        file_lines = len(standalone.splitlines())
        text = ' '.join(standalone.split())
        labels = ['entry','secondEntry','thirdEntry'] + [row['entry'] for row in records]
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
                name = records[i-4]['win'] if i>3 else ('secondWins' if i==2 else 'thirdWins')
                gap = name.removesuffix('Wins')+'Jump'
                if ('TreeColors.PlotScale.'+gap+'"') not in proof:
                    raise ValueError('Need a checked jump theorem for '+gap)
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
                # Lean accepts a short name inside PlotScale or a qualified
                # name from TreeColors. Both require the same checked theorem
                # and the same exact inequality for the plotted point.
                claim = ' '.join(f'{rhs[bound]} < {y} :='.split())
                if not any(f'theorem {prefix}{gap} : {claim}' in text
                           for prefix in ('', 'PlotScale.', 'TreeColors.PlotScale.')):
                    raise ValueError(f'Check bound for {gap}')
            (out/f'code-{i}.tex').write_text(r'\noindent'+r'\hfill'.join(body)+'%\n')
    (out/'growth.tex').write_text(graph(data, [r[1] for r in rows], refs, file_lines, peak_name(paper, [r[1] for r in rows])))
