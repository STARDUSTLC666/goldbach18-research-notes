"""Check finite extremality and asymptotic limits of principal character screens."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import verify_echo as echo

ROOT = Path(__file__).resolve().parent


COMMIT = echo.COMMIT
NEW = ['GoldbachCensus'+s for s in
       'Rows Select Screen Scale Bulk Limited Sieve Avoid Pairs Asymptotic Reserve Window Band Crop Extend Short Repack Cost Maximum Final Weighted Gap'.split()]
COUNTS = [7, 5, 4, 3, 5, 4, 4, 4, 7, 4, 6, 7, 4, 6, 4, 4, 4, 5, 4, 4, 3, 5]
ENTRY = NEW[-1]
EXTRA = {'CENSUS.md', 'CASES.md', 'audit_census.py', 'check_census.py', 'verify_census.py',
         'census-cases.csv', 'census-powers.csv', 'census-recipes.csv', 'census-sets.txt',
         'census-axioms.txt', 'census-kernel.txt', 'census-verification.txt'} | {n+'.lean' for n in NEW}


def verify_manifest():
    echo.verify_manifest()
    listed = echo.prism.manifest('census-SHA256SUMS')
    assert set(listed) == set(echo.prism.manifest('echo-SHA256SUMS')) | {'echo-SHA256SUMS'} | EXTRA
    for name, digest in listed.items():
        assert name == Path(name).name and sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    print('v38 manifest OK.', len(listed), 'files.', flush=True)


def sources(directory, separate=False):
    mods, names = echo.sources(directory, separate)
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
    assert reached == set(NEW) | {echo.ENTRY}
    assert len(names) == len(set(names)) == 2130+sum(COUNTS)
    assert {'CensusMaximum.exact_maximum', 'CensusReserve.between',
            'CensusAsymptotic.upper', 'CensusAsymptotic.lower',
            'CensusCost.order', 'CensusCost.upper', 'CensusRepack.extension',
            'CensusFinal.equivalent', 'CensusFinal.infinite',
            'CensusWeighted.exact_maximum', 'CensusGap.lower'} <= set(names)
    print('v38:', len(NEW), 'new files,', sum(COUNTS), 'new theorems,',
          len(mods), 'build modules,', len(names), 'theorem names.', flush=True)
    return mods, names


def axioms(td, names, cmd, env):
    check = td/'CensusAxioms.lean'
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
        assert found[m[1]] <= echo.prism.relay.v34.ALLOWED, line
    assert set(found) == set(names), set(found)^set(names)
    prev = (ROOT/'echo-axioms.txt').read_text(encoding='utf8').splitlines()
    assert sorted(prev) == sorted(report.splitlines()[:2130])
    rec = ROOT/'census-axioms.txt'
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
    ap.add_argument('--kernel', action='store_true', help='Replay all 22 new modules.')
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
    env = echo.prism.relay.v34.environment(True)
    with tempfile.TemporaryDirectory(prefix='census-') as work:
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
            for n in NEW:
                subprocess.run(['leanchecker', '-v', n], cwd=td, env=env, check=True)
            print('Kernel replay OK.', len(NEW), 'modules.', flush=True)


if __name__ == '__main__':
    main()
