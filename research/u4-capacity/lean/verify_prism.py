"""Check the U4 second moment against the two finite results from openai/math."""

import argparse
from hashlib import sha256
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

import verify_relay as relay

ROOT = Path(__file__).resolve().parent
COMMIT = 'a2bbc6fd79ca59f967fa6599169d1e688ca75185'
EXTERNAL = 'PrismOAI'
NEW = ['GoldbachPrism'+n for n in
       'Mass Rows Lift Exchange Scale Bound Spectrum Return Moment Kernel Events Final Cover'.split()]
COUNTS = [9, 8, 5, 4, 6, 10, 4, 5, 6, 6, 8, 4, 5]
ENTRY = NEW[-1]
EXTRA = {'PRISM.md', 'OPENAI-REVIEW.md', 'prism-openai-SHA256SUMS', 'verify_prism.py',
         'audit_prism.py', 'prism-checks.json', 'prism-verification.txt',
         'prism-kernel.txt', 'prism-axioms.txt'} | {n+'.lean' for n in NEW}


def manifest(name):
    seen = {}
    for line in (ROOT/name).read_text(encoding='utf8').splitlines():
        digest, rel = line.split('  ', 1)
        assert re.fullmatch('[0-9a-f]{64}', digest)
        assert rel not in seen and not Path(rel).is_absolute() and '..' not in Path(rel).parts
        seen[rel] = digest
    return seen


def verify_manifest():
    relay.verify_manifest()
    listed = manifest('prism-SHA256SUMS')
    assert set(listed) == set(manifest('relay-SHA256SUMS')) | {'relay-SHA256SUMS'} | EXTRA
    for name, digest in listed.items():
        assert name == Path(name).name and sha256((ROOT/name).read_bytes()).hexdigest() == digest, name
    print('v36 manifest OK.', len(listed), 'files.', flush=True)


def external(directory):
    # Concatenate in dependency order, retaining each original proof and scope.
    # See OPENAI-REVIEW.md for upstream attribution, path and license.
    parts, seen, theorems = ['import Mathlib\n'], set(), []
    for rel, digest in manifest('prism-openai-SHA256SUMS').items():
        assert rel.startswith('OAI/NumberTheory/Ostmann/') and rel.endswith('.lean')
        data = (directory/rel).read_bytes()
        assert sha256(data).hexdigest() == digest, rel
        s = data.decode('utf8')
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', s), rel
        name = rel[:-5].replace('/', '.')
        for dep in re.findall(r'^(?:public )?import (OAI\.[\w.]+)', s, re.M):
            assert dep in seen, (name, dep)
        seen.add(name)
        ns = '.'.join(re.findall(r'^namespace (\S+)', s, re.M))
        for thm in re.findall(r'^[ \t]*(?:@\[simp\] )?theorem ([^\s:(]+)', s, re.M):
            theorems.append(ns+'.'+thm)
        body = re.sub(r'^(?:public )?import [\w.]+.*$', '', s, flags=re.M)
        # The local U4 source guard disallows notation declarations. Expand
        # the sole abbreviation in this scope, without changing the raw input.
        if name.endswith('.Supply.CenteredProjection'):
            decl = 'local notation "H" => EuclideanSpace ℂ ι'
            assert body.count(decl) == 1
            body, hits = re.subn(r'\bH\b', '(EuclideanSpace ℂ ι)', body.replace(decl, ''))
            assert hits == 5
            # The guard also rejects the named addition field of a submodule.
            # Use ordinary positional constructors, keeping the original tactics.
            changes = [
                ('(EuclideanSpace ℂ ι) where\n  carrier := ', '(EuclideanSpace ℂ ι) :=\n  ⟨⟨⟨'),
                ("\n  zero_mem' := by simp\n  add_mem' := by", ', by'),
                ("\n  smul_mem' := by", '⟩, by simp⟩, by'),
                ('hv.2, mul_zero]\n\ndef centeredProjection', 'hv.2, mul_zero]⟩\n\ndef centeredProjection'),
            ]
            for a, b in changes:
                assert body.count(a) == 1
                body = body.replace(a, b)
        parts.append('\n-- '+name+'\nsection\n'+body+'\nend\n')
    assert len(seen) == 35 and len(theorems) == len(set(theorems)) == 142
    assert {'OAI.Ostmann.publishedAdditiveLargeSieve',
            'OAI.Ostmann.Supply.primitiveEnergy_centered_expansion'} <= set(theorems)
    print('openai/math', COMMIT, '35 source digests OK, 142 theorems.', flush=True)
    return ''.join(parts), theorems


def sources(directory, separate=False):
    prev, names = relay.sources()
    mods = prev if separate else relay.grouped(prev)
    mods[EXTERNAL], more = external(directory)
    names.extend(more)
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
    assert reached == set(NEW) | {EXTERNAL, relay.ENTRY}
    assert len(names) == len(set(names)) == 1810+142+sum(COUNTS)
    assert {'PrismMoment.simultaneous', 'PrismMoment.hit', 'PrismMoment.equivalent',
            'PrismFinal.count', 'PrismFinal.primes', 'PrismCover.common'} <= set(names)
    print('v36:', len(NEW), 'new files,', sum(COUNTS), 'new theorems,',
          len(mods), 'build modules,', len(names), 'theorem names.', flush=True)
    return mods, names


def axioms(td, names, cmd, env):
    check = td/'PrismAxioms.lean'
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
        assert found[m[1]] <= relay.v34.ALLOWED, line
    assert set(found) == set(names), set(found)^set(names)
    prev = (ROOT/'relay-axioms.txt').read_text(encoding='utf8').splitlines()
    assert sorted(prev) == sorted(report.splitlines()[:1810])
    rec = ROOT/'prism-axioms.txt'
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
    ap.add_argument('--kernel', action='store_true', help='Replay the 14 added build modules.')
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
    env = relay.v34.environment(True)
    with tempfile.TemporaryDirectory(prefix='prism-') as work:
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
            for n in [EXTERNAL]+NEW:
                subprocess.run(['leanchecker', '-v', n], cwd=td, env=env, check=True)
            print('Kernel replay OK.', 1+len(NEW), 'modules.', flush=True)


if __name__ == '__main__':
    main()
