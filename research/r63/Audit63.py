"""Independent absolute-coordinate check of R63 traces and a direct join.
Run with Python 3.10+ next to the new/ directory and the R62 distribution."""
import ast
import re
import sys
from pathlib import Path
from itertools import product, combinations

here = Path(__file__).resolve().parent
prev = here / 'R62' if (here / 'R62').exists() else here.parent / 'r62'
sys.path.insert(0, str(prev))
import Audit62 as audit

letters = 'GKLM'
slots = (12,20,22,24)


def inspect(c, title):
    old = (prev/'new'/('Four'+title+'62.lean')).read_text()
    lists = ast.literal_eval('['+old.split('Mask : Allow := ⟨')[1].split('⟩')[0]+']')
    starts = ['Single','Fast','Mid']
    table = audit.template(starts[c])
    table[12] = table[20] = '???'
    edges = {}
    for i, j in combinations(range(4), 2):
        name = letters[i]+letters[j]
        text = (here/'new'/(title+name+'63.lean')).read_text()

        def assign(ab):
            m = table.copy()
            m[slots[i]], m[slots[j]] = map(audit.action, ab)
            return m

        denied = audit.entries(text, assign)
        if name == 'GK':
            assert (59,64) not in denied
            denied.add((59,64))
        all_pairs = set(product(lists[i],lists[j]))
        assert denied <= all_pairs
        edges[name] = all_pairs-denied
        masks = ast.literal_eval(re.search(r'show List ℕ from (\[.*?\])',text)[1])
        assert len(masks) == 73
        for a, row in enumerate(masks):
            assert row == sum(1<<b for b in range(73) if (a,b) in edges[name])

    # Explicit join over complete pairs, independent of the Lean mask evaluation.
    count = old_g = old_k = 0
    for (g,k),(l,m) in product(edges['GK'],edges['LM']):
        if (g,l) not in edges['GL'] or (g,m) not in edges['GM']:
            continue
        if (k,l) not in edges['KL'] or (k,m) not in edges['KM']:
            continue
        count += 1
        old_g += g == 59
        old_k += k == 64
    factor = 1 if c == 0 else 73
    print(title, 'edges', {n:len(e) for n,e in edges.items()})
    print('quadruples',count,'G unchanged',old_g,'K unchanged',old_k,'tables',factor*count)
    return factor*count, factor*old_g, factor*old_k


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Use Python with assertions enabled')
    stats = [inspect(i,t) for i,t in enumerate(('One','Fast','Mid'))]
    total, g, k = map(sum, zip(*stats))
    assert sum(audit.counts.values()) == 5708
    assert total == 42474105
    print('traces',audit.counts,'total',sum(audit.counts.values()))
    print('filter',total,'excluded at least',73**4*147-total)
    print('three changed',g+k,'four changed',total-g-k)

