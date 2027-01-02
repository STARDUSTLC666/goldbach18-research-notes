"""Audit the interface read from Wang's pinned commit. No upstream proof is imported."""

import argparse
from collections import Counter
from hashlib import sha256
from itertools import product
import json
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent


def extract(s, names):
    return [re.search(r'^(?:noncomputable )?def '+name+r' [\s\S]*?(?=\n\n)', s, re.M)[0]
            for name in names]


def interface(wang=None, typecheck=False):
    info = json.loads((ROOT/'gem-upstream.json').read_bytes())
    names = info['definitions']
    text = (ROOT/'GoldbachGemInput.lean').read_text(encoding='utf8')
    ds = extract(text, names)
    assert len(ds) == 10 and '\n\n'.join(ds) in text
    assert sha256((ROOT/'gem-Wang-LICENSE.txt').read_bytes()).hexdigest() == info['source_sha256']['LICENSE']
    if wang is not None:
        git = ['git', '-C', str(wang), 'show']
        raw = {}
        for path, digest in info['source_sha256'].items():
            data = subprocess.check_output(git+[info['commit']+':'+path])
            assert sha256(data).hexdigest() == digest, path
            raw[path] = data.decode('utf8')
        assert raw['lean-toolchain'].strip() == 'leanprover/lean4:v4.33.1'
        assert 'theorem endpoint_29_225 : Endpoint.SumEndpoint (29 / 225) :=' in raw[
            'b1/GoldbachB1/B1_Endpoint29_225.lean']
        ds2 = extract('\n\n'.join(raw.values()), names)
        assert ds2 == ds
        ds = ds2
        print('Pinned upstream files OK.', len(raw), 'blobs,', len(ds), 'matching definitions.', flush=True)
    if typecheck:
        # The assumption is a variable, never a declaration of the endpoint as a fact.
        s = ('import GoldbachGemBounds\nopen Filter\nnamespace GoldbachT12\n' +
             '\n\n'.join(ds[:2])+'\nnamespace Endpoint\nnoncomputable section\n' +
             '\n\n'.join(ds[2:])+'\nend\nend Endpoint\nend GoldbachT12\n' +
             'example (t : ℝ) : GoldbachT12.Endpoint.SumEndpoint t = GemInput.SumEndpoint t := rfl\n' +
             'example (h : GoldbachT12.Endpoint.SumEndpoint (29 / 225)) :\n' +
             '    GemInput.SumEndpoint (29 / 225) := h\n' +
             '#check fun h : GoldbachT12.Endpoint.SumEndpoint (29 / 225) => GemBounds.towards_one h\n')
        with tempfile.TemporaryDirectory(prefix='gem-audit-') as d:
            f = Path(d)/'Check.lean'
            f.write_bytes(s.encode())
            subprocess.run(['lean','-j3','-DautoImplicit=false','-DrelaxedAutoImplicit=false',
                            '-DwarningAsError=true','--tstack=131072',str(f)], check=True)
        print('Definitional equality and conditional application OK. Upstream proof not run.')
    return info


def examples():
    p = {i for i in range(2, 257) if all(i % j for j in range(2, i))}
    for n in range(257):
        one = [i for i in range(2, n) if i in p and n-i in p]
        two = [i for i in range(2, n+1) if i in p and n-i in p]
        assert one == two
    assert [x for x in p if 4-x in p] == [2]
    assert sorted(x for x in p if 10-x in p) == [3, 5, 7]
    # Small examples of the integer relations only. These are not claimed to be U4 exceptions.
    a = set(range(40, 81, 2))
    for k in (2, 3, 4):
        b = set()
        for x in sorted(a):
            seen = {}
            for u in product(sorted(b | {x}), repeat=k):
                if seen.setdefault(sum(u), u) != u and Counter(seen[sum(u)]) != Counter(u):
                    v = seen[sum(u)]
                    q = v.count(x)-u.count(x)
                    if q == 0:
                        continue
                    assert 1 <= abs(q) <= k
                    assert q*x == sum(t for t in u if t != x)-sum(t for t in v if t != x)
                    break
            else:
                b.add(x)
        counts = Counter(map(sum, product(b, repeat=k)))
        assert sum(c*c for c in counts.values()) <= len(b)**k*k**k
        print('k =', k, 'basis', sorted(b), 'other terms recovered', len(a-b))
    print('257 ordered prime-pair checks and integer relation examples OK.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--wang', type=Path, help="Local checkout containing the pinned commit.")
    parser.add_argument('--typecheck', action='store_true', help="Requires the compiled Gem modules in LEAN_PATH.")
    args = parser.parse_args()
    if not __debug__:
        raise RuntimeError('Use Python without -O.')
    interface(args.wang, args.typecheck)
    examples()
