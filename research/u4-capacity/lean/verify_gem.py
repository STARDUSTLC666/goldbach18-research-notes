"""Verify the moving detector and the conditional transfer of the strong exceptional set."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import verify_anchor as anchor

ROOT = Path(__file__).resolve().parent


COMMIT = anchor.COMMIT
NEW = ['GoldbachGem'+s for s in
       'Cut Range Level Detector Input Free Span Basis Transfer Result Bounds'.split()]
COUNTS = [4, 4, 3, 3, 0, 3, 5, 3, 6, 3, 3]
ENTRY = NEW[-1]
EXTRA = {'GEM.md', 'GEM-SOURCES.md', 'GEM-LISTS.md', 'verify_gem.py', 'audit_gem.py',
         'gem-axioms.txt', 'gem-kernel.txt', 'gem-verification.txt', 'gem-Wang-LICENSE.txt',
         'gem-upstream.json'} | {n+'.lean' for n in NEW}


def verify_manifest():
    anchor.verify_manifest()
    manifest = anchor.beacon.census.echo.prism.manifest
    listed = manifest('gem-SHA256SUMS')
    assert set(listed) == set(manifest('anchor-SHA256SUMS')) | {'anchor-SHA256SUMS'} | EXTRA
    for name, digest in listed.items():
        assert name == Path(name).name and sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    print('v41 manifest OK.', len(listed), 'files.', flush=True)


def sources(directory, separate=False):
    mods, names = anchor.sources(directory, separate)
    deps = {}
    for n, count in zip(NEW, COUNTS, strict=True):
        s = (ROOT/(n+'.lean')).read_bytes().decode('utf8')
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
    assert reached == set(NEW) | {anchor.ENTRY}
    assert len(names) == len(set(names)) == 2417+sum(COUNTS) == 2454
    assert {'GemCut.fixed', 'GemRange.small', 'GemDetector.necessary', 'GemTransfer.count_eq',
            'GemFree.reduce', 'GemSpan.solve', 'GemBasis.maximal', 'GemBasis.shrink',
            'GemResult.transfer', 'GemResult.endpoint', 'GemBounds.towards_one'} <= set(names)
    print('v41:', len(NEW), 'new files,', sum(COUNTS), 'new theorems,',
          len(mods), 'build modules,', len(names), 'theorem names.', flush=True)
    return mods, names


def replay(td, cmd, env):
    path = ROOT/'replay_beacon.lean'
    modules = anchor.beacon.NEW+anchor.NEW+NEW
    proc = subprocess.run(cmd[:-1]+['--run', str(path), *modules], cwd=td, env=env,
                          stdout=subprocess.PIPE, encoding='utf8', check=True)
    rows = proc.stdout.splitlines()
    for n, line, c in zip(modules, rows, anchor.beacon.COUNTS+anchor.COUNTS+COUNTS, strict=True):
        mod, num, ok = line.split()
        assert mod == n and ok == 'OK' and int(num) >= c, (n, line)
    assert rows[:len(anchor.beacon.NEW)+len(anchor.NEW)] == (ROOT/'anchor-kernel.txt').read_text('ascii').splitlines()
    rec = ROOT/'gem-kernel.txt'
    if rec.exists():
        assert rows == rec.read_text('ascii').splitlines()
    else:
        rec.write_bytes(('\n'.join(rows)+'\n').encode('ascii'))
    print('Kernel replay OK.', len(modules), 'modules.', flush=True)


def axioms(td, names, cmd, env):
    check = td/'GemAxioms.lean'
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
        assert found[m[1]] <= anchor.beacon.census.echo.prism.relay.v34.ALLOWED, line
    assert set(found) == set(names), set(found)^set(names)
    prev = (ROOT/'anchor-axioms.txt').read_text(encoding='utf8').splitlines()
    assert sorted(prev) == sorted(report.splitlines()[:2417])
    rec = ROOT/'gem-axioms.txt'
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
    ap.add_argument('--kernel', action='store_true', help='Replay all 11 new and 44 v39/v40 modules.')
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
    env = anchor.beacon.census.echo.prism.relay.v34.environment(True)
    with tempfile.TemporaryDirectory(prefix='gem-') as work:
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
