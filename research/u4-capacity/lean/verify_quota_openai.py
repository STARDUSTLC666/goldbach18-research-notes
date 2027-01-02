"""Reconstruct and check the port of openai/math family 182 and its U4 applications.

The source directory is the lean/ subdirectory at the pinned tree. This script
does not fetch files. It needs Python 3.10+, GNU patch and, for the full check,
the Lean/mathlib environment pinned in verify_quota.py. Do not use python -O.
"""
import argparse
import os
import re
import subprocess
import tempfile
from pathlib import Path

import verify_quota as v

ROOT = v.ROOT
REV = 'a2bbc6fd79ca59f967fa6599169d1e688ca75185'
TARGETS = ['OAI.SquareDifference.nat_power_saving', 'OAI.SquareDifference.power_saving',
           'ShiftOpenAI.input', 'ShiftOpenAI.combined', 'ShiftOpenAI.repeated', 'QuotaOpenAI.improved']


def manifest(kind):
    rows = (ROOT / ('shift-openai-' + kind + '.txt')).read_text().splitlines()
    items = [s.split('  ', 1) for s in rows]
    assert all(re.fullmatch('[0-9a-f]{64}', h) and re.fullmatch(r'\w+\.lean', f)
               for h, f in items)
    assert len({f for _, f in items}) == len(items)
    return {f: h for h, f in items}


def prepare(td, source):
    print('Using openai/math', REV, flush=True)
    src = source / 'OAI' / 'Combinatorics' / 'SquareDifference'
    originals = manifest('sources')
    built = manifest('build')
    texts = {}
    for name, check in originals.items():
        data = (src / name).read_bytes()
        assert v.digest(data) == check, name
        text = data.decode('utf8')
        for m in re.findall(r'^import (\S+)', text, re.M):
            if m != 'Mathlib':
                assert m.startswith('OAI.Combinatorics.SquareDifference.') and \
                    (m.split('.')[-1]+'.lean') in texts, m
        texts[name] = re.sub(r'^import \S+\n', '', text, flags=re.M)
    assert len(texts) == 81 and list(texts)[-1] == 'Main.lean'
    prev = 'Mathlib'
    paths = []
    for i in [0] + list(range(6, len(texts), 7)):
        name = 'Joint' + str(i)
        a = 'import ' + prev + '\n\n'
        for f in list(texts)[i:i+7] if i else list(texts)[:6]:
            a += '\n-- ' + Path(f).stem + '\n' + texts[f]
        path = td / (name + '.lean')
        path.write_text(a, encoding='utf8')
        paths.append(path)
        prev = name
    assert [p.name for p in paths] == list(built)
    subprocess.run(['patch', '--batch', '--fuzz=0', '--quiet', '-p0',
                    '-i', str(ROOT/'shift-openai.patch')], cwd=td, check=True)
    for path in paths:
        assert v.digest(path.read_bytes()) == built[path.name], path
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', path.read_text())
    print(len(texts), 'upstream SHA-256 checks and', len(paths),
          'ported source SHA-256 checks passed.', flush=True)
    return paths


def check_bridge(td, env, cmd):
    for bridge in ['ShiftOpenAI.lean', 'QuotaOpenAI.lean']:
        path = td/bridge
        path.write_bytes((ROOT/path.name).read_bytes())
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', path.read_text())
        subprocess.run(cmd+['-o', str(path.with_suffix('.olean')), str(path)], env=env, check=True)
    probe = td/'External.lean'
    probe.write_text('import QuotaOpenAI\n'+''.join('#print axioms '+s+'\n' for s in TARGETS))
    report = subprocess.check_output(cmd+[str(probe)], env=env, text=True)
    lines = report.splitlines()
    for name, line in zip(TARGETS, lines, strict=True):
        m = re.fullmatch(r"'([^']+)' depends on axioms: \[(.*?)\]", line)
        assert m and m[1] == name and set(m[2].split(', ')) <= v.ALLOWED, line
    assert lines == (ROOT/'quota-openai-axioms.txt').read_text().splitlines()
    print(report, end='', flush=True)


def main():
    if not __debug__:
        raise RuntimeError('Run without -O.')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source', type=Path, default=ROOT/'upstream'/'lean')
    p.add_argument('--sources-only', action='store_true')
    p.add_argument('--use-lean-path', action='store_true')
    p.add_argument('--kernel', action='store_true')
    args = p.parse_args()
    modules, names = v.sources()
    with tempfile.TemporaryDirectory(prefix='quota-') as work:
        td = Path(work).resolve()
        paths = prepare(td, args.source.resolve())
        if args.sources_only:
            return
        env = v.environment(args.use_lean_path)
        env['LEAN_PATH'] = str(td) + os.pathsep + env['LEAN_PATH']
        cmd = v.compile_sources(td, env, modules)
        v.axioms(td, env, cmd, names)
        for path in paths:
            subprocess.run(['lean', '-j2', '-DmaxRecDepth=16000', '-DmaxHeartbeats=1600000',
                            '--tstack=131072', '-o', path.stem+'.olean', path.name],
                           cwd=td, env=env, check=True)
            print('Compiled', path.name, flush=True)
        check_bridge(td, env, cmd)
        if args.kernel:
            todo = ['Goldbach'+s for s in v.NEW] + [p.stem for p in paths] + ['ShiftOpenAI', 'QuotaOpenAI']
            for name in todo:
                subprocess.run(['leanchecker', '-v', name], cwd=td, env=env, check=True)
            print('Replayed', len(todo), 'modules.', flush=True)


if __name__ == '__main__':
    main()
