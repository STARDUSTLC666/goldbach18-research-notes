"""R66 independent finite replay. Uses the R64 absolute-coordinate interpreter."""
import ast
from itertools import product
from pathlib import Path
import re
import subprocess
import sys

if not __debug__:
    raise RuntimeError("Enable assertions")
here = Path(__file__).resolve().parent
old = here/'R65'/'R64' if (here/'R65').exists() else here.parent/'r64'
sys.path.insert(0, str(old))
from Audit64 import template, replay, slots, letters, pairs, counts


def verify(title):
    A = template(title)
    for i in slots:
        A[i] = '???'
    oldnet = (old/'new'/(title+'Base64.lean')).read_text()
    newnet = (here/'new'/(title+'Pair66.lean')).read_text()
    net = {}
    def extract(text, key):
        data = ast.literal_eval(re.search(r'def '+key+r' \(a : Digit\).*?show List ℕ from (\[.*?\])',text)[1])
        assert len(data)==73 and all(0<=r<2**73 for r in data)
        return {(x,y) for x,r in enumerate(data) for y in range(73) if r>>y&1}
    def rows():
        for (g,k),(l,m) in product(net[0,1],net[2,3]):
            if g==59 or k==64:
                continue
            if (g,l) in net[0,2] and (g,m) in net[0,3] and (k,l) in net[1,2] and (k,m) in net[1,3]:
                yield g,k,l,m
    delta = {}
    for i,j in pairs:
        code = letters[i]+letters[j]
        net[i,j] = extract(oldnet,title.lower()+'Base'+code)
        prefix = title.lower()+'Pair'+code
        group = newnet.split('def '+prefix+'Cases')[1].split('theorem')[0]
        delta[i,j] = replay(group,A,(i,j))
        assert delta[i,j] <= net[i,j]
        assert net[i,j] - delta[i,j] == extract(newnet,prefix)
    x = sum(1 for _ in rows())
    for e in pairs:
        net[e] -= delta[e]
    y = sum(1 for _ in rows())
    print(title, 'edges removed', sum(map(len,delta.values())), 'rows', x, 'to', y, 'tables', 73*y, flush=True)
    return x, y


if __name__ == '__main__':
    for name in ('AuditOne66','AuditFirst66','CounterAudit66','MidAudit66'):
        subprocess.run([sys.executable,'-B',str(here/(name+'.py'))], check=True)
    x, a = verify('Fast')
    y, b = verify('Mid')
    assert (x,y,a,b)==(114956,122513,95108,98019)
    print('pair certificates',dict(sorted(counts.items())))
    remaining = 73*(a+b)
    before = 68966+73*(x+y)
    print('before',before,'remaining',remaining,'decrease',before-remaining,'excluded',4174541427-remaining)
    assert before==17404203 and remaining==14098271
