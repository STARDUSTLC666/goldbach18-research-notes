"""Check small-modulus obstructions and stability of the 37 fixed witnesses."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import verify_census as census

ROOT = Path(__file__).resolve().parent


COMMIT = census.COMMIT
REUSED = 'ProductMean ProductSeries ProductTransfer ProductBand RareMean'.split()
ADDED = 'Cells Transfer Weights Mask Mass Band Tail Bound Levels Witness Normal Many Density Motion Spread'.split()
NEW = ['Goldbach'+s for s in REUSED] + ['GoldbachBeacon'+s for s in ADDED]
COUNTS = [5, 3, 2, 1, 2, 4, 4, 7, 7, 4, 3, 2, 3, 3, 3, 4, 3, 3, 4, 5]
ENTRY = NEW[-1]
EXTRA = {'BEACON.md', 'DISTANCES.md', 'audit_beacon.py', 'check_beacon.py', 'verify_beacon.py',
         'replay_beacon.lean', 'beacon-switches.json', 'beacon-results.csv',
         'beacon-axioms.txt', 'beacon-kernel.txt', 'beacon-verification.txt'} | {n+'.lean' for n in NEW[5:]}
EARLIER = {n+'.lean' for n in NEW[:5]} | {'rare-SHA256SUMS', 'GoldbachRareSparse.lean',
           'rare-imports.json', 'rare-verification.txt', 'verify_rare.py'}


def heritage():
    assert sha256((ROOT/'rare-SHA256SUMS').read_bytes()).hexdigest() == (
        '59eacf720e7e25789acd1a82e4de9e67111be36858e32edc17d951d685d3ed29')
    old = census.echo.prism.manifest('rare-SHA256SUMS')
    for name in (EARLIER | {'GoldbachRareCut.lean','GoldbachRarePowers.lean'}) - {'rare-SHA256SUMS'}:
        assert sha256((ROOT/name).read_bytes()).hexdigest() == old[name], name
    # The community theorem is referenced separately. This graph ends at an explicit
    # hypothesis equal to RareSparse.all_exponents 1 and does not import the analytic files.
    analytic = (ROOT/'GoldbachRareSparse.lean').read_text(encoding='utf8')
    assert 'theorem all_exponents (k : ℕ) :' in analytic
    assert '((targets X).card:ℝ) ≤ (X:ℝ)/(log X)^k' in analytic
    print('v24 sources and recorded analytic interface OK.', flush=True)


def verify_manifest():
    census.verify_manifest()
    heritage()
    listed = census.echo.prism.manifest('beacon-SHA256SUMS')
    assert set(listed) == set(census.echo.prism.manifest('census-SHA256SUMS')) | {
        'census-SHA256SUMS'} | EARLIER | EXTRA
    for name, digest in listed.items():
        assert name == Path(name).name and sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    print('v39 manifest OK.', len(listed), 'files.', flush=True)


def sources(directory, separate=False):
    mods, names = census.sources(directory, separate)
    redirects = {'GoldbachProductMean':'GoldbachPeelRemaining', 'GoldbachRareMean':'GoldbachRareCut'}
    deps = {}
    for n, count in zip(NEW, COUNTS, strict=True):
        s = (ROOT/(n+'.lean')).read_bytes().decode('utf8')
        if n in redirects:
            old = 'import '+redirects[n]+'\n'
            assert s.startswith(old)
            s = 'import '+census.ENTRY+'\n'+s[len(old):]
        deps[n] = set(re.findall(r'^import (\S+)', s, re.M))
        assert deps[n] and deps[n] <= set(mods), n
        assert '\r' not in s and not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', s)
        ns, = re.findall(r'^namespace (\S+)', s, re.M)
        assert s.endswith('end '+ns+'\n')
        ds = re.findall(r'^theorem ([^\s:]+)', s, re.M)
        assert len(ds) == count, n
        names.extend(ns+'.'+d for d in ds)
        mods[n] = s
    reached = {ENTRY}
    for n in reversed(NEW):
        assert n in reached
        reached.update(deps[n])
    assert reached == set(NEW) | {census.ENTRY}
    assert len(names) == len(set(names)) == 2233+sum(COUNTS) == 2305
    assert {'BeaconWeights.computed', 'BeaconMask.upper', 'BeaconBand.main', 'BeaconBound.bound',
            'BeaconWitness.detect', 'BeaconMany.positive', 'BeaconDensity.progression',
            'BeaconMotion.edit', 'BeaconSpread.robust'} <= set(names)
    print('v39:', len(ADDED), 'new files,', sum(COUNTS[5:]), 'new theorems,',
          len(mods), 'build modules,', len(names), 'theorem names.', flush=True)
    return mods, names


def replay(td, cmd, env):
    path = ROOT/'replay_beacon.lean'
    proc = subprocess.run(cmd[:-1]+['--run', str(path), *NEW], cwd=td, env=env,
                          stdout=subprocess.PIPE, encoding='utf8', check=True)
    rows = proc.stdout.splitlines()
    for n, line, c in zip(NEW, rows, COUNTS, strict=True):
        mod, num, ok = line.split()
        assert mod == n and ok == 'OK' and int(num) >= c, (n, line)
    assert rows == (ROOT/'beacon-kernel.txt').read_text(encoding='ascii').splitlines()
    print('Kernel replay OK.', len(NEW), 'modules.', flush=True)


def axioms(td, names, cmd, env):
    check = td/'BeaconAxioms.lean'
    check.write_bytes(('import '+ENTRY+'\n'+''.join('#print axioms '+n+'\n' for n in names)).encode())
    proc = subprocess.run(cmd+[str(check)], env=env, encoding='utf8', stdout=subprocess.PIPE)
    if proc.returncode:
        print('\n'.join(s for s in proc.stdout.splitlines() if 'error' in s)[:2400])
        proc.check_returncode()
    # Long names can cause Lean to wrap after a comma in the axiom list.
    report = re.sub(r',\n[ \t]*', ', ', proc.stdout)
    found = {}
    for line in report.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        assert m and m[1] not in found, line
        found[m[1]] = set(m[2].split(', ')) if m[2] else set()
        assert found[m[1]] <= census.echo.prism.relay.v34.ALLOWED, line
    assert set(found) == set(names), set(found)^set(names)
    prev = (ROOT/'census-axioms.txt').read_text(encoding='utf8').splitlines()
    assert sorted(prev) == sorted(report.splitlines()[:2233])
    rec = ROOT/'beacon-axioms.txt'
    if rec.exists():
        assert sorted(rec.read_text(encoding='utf8').splitlines()) == sorted(report.splitlines())
    else:
        rec.write_bytes(report.encode())
    print('Axioms OK.', len(found), 'theorems.', ', '.join(sorted(set.union(*found.values()))), flush=True)


def command(td, jobs):
    return ['lean', f'-j{jobs}', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
            '-DwarningAsError=true', '--tstack=131072', '--root='+str(td)]


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--openai-lean', type=Path, default=ROOT.parent/'openai-math'/'lean',
                    help='Directory containing OAI/ at openai/math '+COMMIT)
    ap.add_argument('--use-lean-path', action='store_true', help='Use the current PATH and LEAN_PATH.')
    ap.add_argument('--static', action='store_true', help='Verify digests and source structure only.')
    ap.add_argument('--separate', action='store_true', help='Do not group the 322 earlier U4 files.')
    ap.add_argument('--kernel', action='store_true', help='Replay all 15 new and 5 reused modules.')
    ap.add_argument('--jobs', type=int, default=4)
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError('Use Python without -O.')
    verify_manifest()
    mods, names = sources(args.openai_lean, args.separate)
    if args.static:
        return
    if not args.use_lean_path:
        query = 'import os,json; print(json.dumps({k:os.environ[k] for k in ("PATH","LEAN_PATH")}))'
        settings = subprocess.check_output(['lake', 'env', sys.executable, '-c', query], encoding='utf8')
        os.environ.update(json.loads(settings))
    env = census.echo.prism.relay.v34.environment(True)
    with tempfile.TemporaryDirectory(prefix='beacon-') as work:
        td = Path(work).resolve()
        env['LEAN_PATH'] = str(td)+os.pathsep+env['LEAN_PATH']
        cmd = command(td, args.jobs)
        for n, src in mods.items():
            path = td/(n+'.lean')
            path.write_bytes(src.encode('utf8'))
            subprocess.run(cmd+['-o', str(path.with_suffix('.olean')), str(path)], env=env, check=True)
            print('Compiled', n, flush=True)
        axioms(td, names, cmd, env)
        if args.kernel:
            replay(td, cmd, env)


if __name__ == '__main__':
    main()
