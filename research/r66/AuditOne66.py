"""Audit the finite One branch using the actual Lean literals, without search JSON.
Run python3 -B AuditOne66.py [path-to-R65] with Python 3.10 or newer.
The six infinite computations require separate proofs.
"""
import ast
from collections import Counter
from itertools import combinations
from pathlib import Path
import re
import sys

if not __debug__:
    raise RuntimeError('Use Python with assertions enabled')
sys.dont_write_bytecode = True
here = Path(__file__).resolve().parent


def find(name, places):
    for directory in places:
        if (directory/name).is_file():
            return directory
    raise FileNotFoundError(name)


src = find('Point00x66.lean', [here/'new', here])
locations = [here/'R65', here.parent/'r65', here.parent/'R65',
             here.parent, here.parents[1]/'results']
if len(sys.argv) > 1:
    locations = [Path(sys.argv[1]).resolve()]
archive = find('Audit64.py', [d/sub for d in locations for sub in ('R64', 'r64', '.')])
prior = [here.parent/'r64'] if len(sys.argv) == 1 else []
old = find('OneBase64.lean', prior + [archive/'new', archive])
sys.path.insert(0, str(archive))
from Audit64 import action, template, run, drift, early, check


def universe():
    """Join six binary relations by ordinary set intersection."""
    data = (old/'OneBase64.lean').read_text(encoding='utf-8')
    masks = {}
    for i, j in combinations('GKLM', 2):
        key = i+j
        rx = r'def oneBase'+key+r' \(a : Digit\).*?show List ℕ from (\[.*?\])'
        raw, = re.findall(rx, data)
        rows = ast.literal_eval(raw)
        assert len(rows) == 73 and all(0 <= n < 2**73 for n in rows)
        masks[key] = [{d for d in range(73) if n & (1 << d)} for n in rows]
    rows = set()
    for g, targets in enumerate(masks['GK']):
        if g == 59:
            continue
        for k in targets - {64}:
            for l in masks['GL'][g] & masks['KL'][k]:
                for m in masks['GM'][g] & masks['KM'][k] & masks['LM'][l]:
                    rows.add((g,k,l,m))
    assert len(rows) == 68966
    return rows


def digit(s):
    if s == 'none':
        return None
    assert re.fullmatch(r'some \d+', s)
    v = int(s[5:])
    assert 0 <= v < 73
    return v


def assembled(text, name, parts):
    # Verify that the Lean concatenations use all the parsed batches exactly once.
    expression, = re.findall(r'^def '+name+r' : Batch := (.+)$', text, re.M)
    assert expression.replace('(', '').replace(')', '').split(' ++ ') == parts
    assert 'theorem '+name+'Ok : safe .one '+name+'=true' in text


def records(path):
    """Read every group and check the two routing keys, including wildcards."""
    text = path.read_text(encoding='utf-8')
    name = path.stem[:-3].lower()
    parts = re.findall(r'^def (\w+) : Batch :=$', text, re.M)
    assert parts and parts == [name+'p'+str(i) for i in range(len(parts))]
    assembled(text, name, parts)
    route = None
    n = 0
    for lineno, raw in enumerate(text.splitlines(), 1):
        line = raw.strip()
        header = re.fullmatch(r'\[?\((none|some \d+),(none|some \d+),\[', line)
        if header:
            assert route is None
            route = tuple(map(digit, header.groups()))
        elif line.startswith('(⟨'):
            found = re.fullmatch(r'\(⟨([^⟩]+)⟩,\.(early|drift|stop) (.*?)\)(,|\]\)[,\]])', line)
            assert found, (path, lineno)
            fields, mode, args, end = found.groups()
            key = tuple(map(digit, fields.split(',')))
            assert len(key) == 5 and key[:2] == route and key[-1] is None
            n += 1
            yield key[:4], mode, args.split()
            if end != ',':
                route = None
        else:
            assert route is None, (path, lineno)
    assert route is None and n == text.count('⟨') == text.count('⟩,.') and n > 0


def replay(key, mode, args):
    # The unknown cells are '???'. Reading one as a transition or a halt fails.
    machine = template('Single')
    for slot, value in zip((12,20,22,24), key, strict=True):
        machine[slot] = action(value)
    if mode == 'drift':
        p,q,n,d,k,j = args
        assert d in ('true','false')
        state, tape, _ = run(machine, int(p), int(q), int(n))
        drift(machine, state, tape, d == 'true', int(k), int(j))
    elif mode == 'early':
        early(machine, *map(int,args))
    else:
        assert mode == 'stop' and len(args) == 4
        assert re.fullmatch(r'\d+|\(-\d+\)', args[3])
        check(machine, 'stop', [int(x.strip('()')) for x in args])


def main():
    rows = universe()
    seen, counts = set(), Counter()
    patterns = {}
    for family, size, expected in [('Sparse',5,4401), ('Point',8,6171)]:
        files = sorted(src.glob(family+'??x66.lean'))
        assert [p.name for p in files] == [f'{family}{i:02}x66.lean' for i in range(size)]
        joined = (src/(family+'All66.lean')).read_text(encoding='utf-8')
        assembled(joined, family.lower()+'All', [p.stem[:-3].lower() for p in files])
        total = 0
        for path in files:
            for key, mode, args in records(path):
                assert key not in seen and (None in key) == (family == 'Sparse')
                replay(key, mode, args)
                seen.add(key)
                counts[mode] += 1
                total += 1
                fixed = tuple(i for i,x in enumerate(key) if x is not None)
                patterns.setdefault(fixed, set()).add(tuple(key[i] for i in fixed))
        assert total == expected
        print(family, 'records', total)
    assert len(seen) == 10572
    print('checked', len(seen), dict(sorted(counts.items())))

    # Compare projected tuples directly. Overlaps must count only once.
    remaining, hits = set(), Counter()
    for row in rows:
        matches = sum(tuple(row[i] for i in fixed) in values
                      for fixed, values in patterns.items())
        hits[matches] += 1
        if not matches:
            remaining.add(row)
    expected = [(45,27,5,45), (48,25,47,41), (52,25,17,51),
                (52,25,37,51), (52,25,53,51), (52,45,25,51)]
    assert sorted(remaining) == expected
    seal = (src/'Grid66.lean').read_text(encoding='utf-8')
    literal, = re.findall(r'def tail6 : List RMask64[.]Row := (\[[^\]]+\])', seal)
    assert sorted(ast.literal_eval(literal)) == expected
    print('multiplicity', dict(sorted(hits.items())))
    print('One', len(rows), 'covered', len(rows)-len(remaining), 'left', len(remaining))
    print('tail6', sorted(remaining))


if __name__ == '__main__':
    main()
