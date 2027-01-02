"""Verify the U4 common test subfamily. Run from the pinned mathlib project."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import verify_polar as v34

ROOT = Path(__file__).resolve().parent
NEW = ['GoldbachRelay' + s for s in 'Round Body Bridge Sample Tail Gate Rate Final Power'.split()]
COUNTS = [5, 10, 2, 5, 4, 7, 5, 4, 9]
ENTRY = NEW[-1]


def verify_manifest():
    manifest = ROOT / 'relay-SHA256SUMS'
    if not manifest.is_file():
        raise RuntimeError('Missing relay-SHA256SUMS')
    seen = set()
    for line in manifest.read_text(encoding='utf8').splitlines():
        digest, name = line.split('  ', 1)
        assert name not in seen and name == Path(name).name
        assert hashlib.sha256((ROOT / name).read_bytes()).hexdigest() == digest, name
        seen.add(name)
    expected = {n+'.lean' for n in NEW} | {'verify_polar.py', 'polar-SHA256SUMS', 'RELAY.md',
            'relay-axioms.txt', 'verify_relay.py', 'audit_relay.py', 'check_relay_tables.py',
            'relay-checks.json', 'relay-kernel.txt', 'relay-verification.txt'}
    expected.update(line.split('  ', 1)[1] for line in
                    (ROOT/'polar-SHA256SUMS').read_text(encoding='utf8').splitlines())
    assert expected == seen
    print('Manifest OK.', len(seen), 'files.', flush=True)


def sources():
    modules, names = v34.sources()
    old = set(modules)
    dependencies = {}
    for name, count in zip(NEW, COUNTS, strict=True):
        data = (ROOT/(name + '.lean')).read_bytes()
        assert b'\r' not in data
        src = data.decode('utf8')
        imports = re.findall(r'^import (\S+)', src, re.M)
        assert imports and set(imports) <= set(modules)
        dependencies[name] = set(imports)
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', src)
        ns, = re.findall(r'^namespace (\S+)', src, re.M)
        assert src.endswith('end '+ns+'\n')
        declarations = re.findall(r'^theorem ([^\s:]+)', src, re.M)
        assert len(declarations) == count
        names.extend(ns + '.' + d for d in declarations)
        modules[name] = src
    reached = {ENTRY}
    for n in reversed(NEW):
        assert n in reached
        reached.update(dependencies[n])
    assert reached == set(NEW) | {'GoldbachPolarFinal'}
    assert len(old) == 313 and len(modules) == 322
    assert len(names) == len(set(names)) == 1759 + sum(COUNTS)
    assert {'RelayRound.round', 'RelayBody.scarce', 'RelayBridge.integral',
            'RelayBridge.separate', 'RelaySample.normalized', 'RelayTail.budget',
            'RelayTail.select', 'RelayGate.reject', 'RelayGate.finite', 'RelayRate.main',
            'RelayFinal.little', 'RelayFinal.sparse_transfer', 'RelayFinal.equivalent', 'RelayPower.certify',
            'RelayPower.others', 'RelayPower.screen', 'RelayPower.necessary'} <= set(names)
    print('v35:', len(modules), 'source files,', len(NEW), 'new files,', sum(COUNTS),
          'new theorem declarations.', flush=True)
    return modules, names


def grouped(modules):
    # All 313 inputs have been checked against the v34 manifest. The first
    # six compile as written. Preserve every later declaration and proof,
    # replacing old imports by one per group, with file-local sections.
    old = list(modules.items())[:313]
    result = dict(old[:6])
    for start, end, name, parent in [(6, 160, 'U4Base', 'GoldbachSlices'),
                                     (160, 284, 'U4Quota', 'U4Base'),
                                     (284, 313, 'GoldbachPolarFinal', 'U4Quota')]:
        src = 'import ' + parent + '\n'
        for dep, text in old[start:end]:
            src += '\n-- '+dep+'\nsection\n'+re.sub(r'^import \S+', '', text, flags=re.M)+'\nend\n'
        result[name] = src
    result.update((n, modules[n]) for n in NEW)
    return result


def build(td, env, modules, names, replay, jobs):
    env = env.copy()
    env['LEAN_PATH'] = str(td) + os.pathsep + env['LEAN_PATH']
    cmd = ['lean', f'-j{jobs}', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
           '-DwarningAsError=true', '--tstack=131072', '--root='+str(td)]
    for n, src in modules.items():
        path = td / (n+'.lean')
        path.write_bytes(src.encode('utf8'))
        subprocess.run(cmd + ['-o', str(path.with_suffix('.olean')), str(path)], env=env, check=True)
        print('Compiled', n, flush=True)
    check = td / 'CheckRelay.lean'
    check.write_bytes(('import '+ENTRY+'\n'+''.join('#print axioms '+n+'\n' for n in names)).encode())
    report = subprocess.check_output(cmd + [str(check)], env=env, encoding='utf8')
    found = {}
    for line in report.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        assert m and m[1] not in found, line
        found[m[1]] = set(m[2].split(', ')) if m[2] else set()
        assert found[m[1]] <= v34.ALLOWED, line
    assert set(found) == set(names)
    prev = (ROOT / 'polar-axioms.txt').read_text(encoding='utf8').splitlines()
    assert sorted(prev) == sorted(report.splitlines()[:1759])
    record = ROOT / 'relay-axioms.txt'
    if record.exists():
        assert sorted(record.read_text(encoding='utf8').splitlines()) == sorted(report.splitlines())
    else:
        record.write_bytes(report.encode('utf8'))
    print('Lean OK.', len(found), 'theorem declarations. Axioms:',
          ', '.join(sorted(set.union(*found.values()))), flush=True)
    if replay:
        for n in NEW:
            subprocess.run(['leanchecker', '-v', n], cwd=td, env=env, check=True)
        print('Kernel replay OK.', len(NEW), 'new modules.', flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--use-lean-path', action='store_true', help='Use PATH and LEAN_PATH from the shell.')
    ap.add_argument('--separate', action='store_true', help='Compile all 322 modules individually.')
    ap.add_argument('--kernel', action='store_true', help='Replay the nine new modules with leanchecker.')
    ap.add_argument('--static', action='store_true', help='Check only sources and the manifest.')
    ap.add_argument('--jobs', type=int, default=4)
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError('Use Python without -O.')
    verify_manifest()
    modules, names = sources()
    if args.static:
        return
    if not args.use_lean_path:
        query = 'import os,json; print(json.dumps({k:os.environ[k] for k in ("PATH","LEAN_PATH")}))'
        settings = subprocess.check_output(['lake', 'env', sys.executable, '-c', query], encoding='utf8')
        os.environ.update(json.loads(settings))
    env = v34.environment(True)
    with tempfile.TemporaryDirectory(prefix='relay-') as work:
        build(Path(work).resolve(), env, modules if args.separate else grouped(modules),
              names, args.kernel, args.jobs)


if __name__ == '__main__':
    main()
