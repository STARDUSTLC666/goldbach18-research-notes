"""Replay the U4 partial covers, overlap threshold and oriented repair results against the pinned Goldbach Lean project."""

import argparse
import concurrent.futures as jobs
import functools
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
PROJECT = '08448dac710a863aaefa784b2b31b7838b6d70f4'
MATHLIB = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
MANIFEST = '553005d320f77a972229f13dd347c0646f8a45ed97372c6829ac703c34b4ccf9'
PUBLISHED = '5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a'
TARGET = 'L-sieve-parity-u4-beurling-capacity-obstruction'
UPSTREAM = 'Conjectures.Goldbach.JointThetaVariance.CharacterSumsUnderGRH'
SMOOTH = 'Conjectures.Goldbach.GmSmoothedExplicitFormula'
SUFFIXES = 'Certificates Density Free Window Profile Slices Inverse Dual Sparse Pairs Edge Mix Joint Pack Example Psi Narrow Strip Zero Support Frame Marked Fixed Divisor Tag Cover Layers Tune Prescribe Threshold Translate Family ThresholdCheck Local Stock Reserve Accuracy Channel One Lane Criterion Focus Propagate Width Fine Pinpoint NearTwo Dilution NearOne Bump Tail Slabs SmoothPrimes Variance Sample SmoothPair SmoothPool FineRound SmoothBudget SmoothList LowZero AllPositive SmoothLane ExactRoot Endpoint Primorial CrossCover JointCost Overlap Intersection Neighbors Leak Graph Drift Vanishing Contact Price Surplus Visible Bisect Gain Quota Above Boundary Orient Repair Framed Refill Room Buffer NearFull Abundance Half Unique'.split()
COUNTS = [164, 17, 71, 57, 70, 95, 81, 36, 23, 69, 39, 62, 27, 15, 4, 12, 14, 15, 14, 3, 5, 3, 11, 4, 7, 5, 5, 5, 2, 9, 5, 6, 4, 7, 4, 4, 8, 6, 3, 5, 5, 7, 3, 3, 2, 6, 6, 3, 3, 11, 4, 4, 6, 4, 3, 2, 3, 2, 5, 2, 4, 5, 5, 1, 3, 2, 4, 4, 5, 4, 3, 3, 3, 4, 6, 3, 3, 3, 2, 3, 3, 3, 6, 4, 5, 2, 2, 1, 2, 2, 2, 4, 7, 2]
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def modfile(name, ext='.lean'):
    return Path(name.replace('.', '/') + ext)


def environment(use_path):
    env = os.environ.copy()
    if not use_path:
        for key in ('PATH', 'LEAN_PATH'):
            env[key] = subprocess.check_output(['lake', 'env', 'printenv', key], text=True).strip()
    env['LEAN_PATH'] = os.pathsep.join(str(Path(v).resolve()) for v in env['LEAN_PATH'].split(os.pathsep) if v)
    result = subprocess.check_output(['lean', '--version'], env=env, text=True).strip()
    assert 'version 4.36.0' in result, result
    pins = json.loads(Path('lake-manifest.json').read_text(encoding='utf8'))['packages']
    assert [p.get('rev') for p in pins if p['name'] == 'mathlib'] == [MATHLIB]
    print(result, flush=True)
    print('Mathlib', MATHLIB, flush=True)
    return env


def sources(src):
    raw = (ROOT / 'smooth-upstream.json').read_bytes()
    assert digest(raw) == MANIFEST
    data = json.loads(raw)
    assert (data['revision'], data['mathlib'], data['module']) == (PROJECT, MATHLIB, UPSTREAM)
    files = data['files']
    assert len(files) == 317 and data['smooth'] == SMOOTH
    graph = {}
    for n, sha in files.items():
        assert re.fullmatch(r'Conjectures(?:\.[A-Za-z0-9_]+)+', n)
        b = (src / modfile(n)).read_bytes()
        assert digest(b) == sha, n
        imports = re.findall(r'^(?:(?:private|public|meta) +)*import +([a-zA-Z0-9_.]+)', b.decode(), re.M)
        edges = {m for m in imports if m.split('.')[0] != 'Mathlib'}
        assert edges <= set(files), (n, edges-set(files))
        graph[n] = edges
    seen = set()
    def visit(n):
        if n not in seen:
            seen.add(n)
            for v in graph[n]:
                visit(v)
    visit(UPSTREAM)
    visit(SMOOTH)
    assert seen == set(files)
    print('Verified', len(graph), 'Goldbach project modules at', PROJECT, flush=True)
    return graph


def compile_upstream(src, dst, graph, env, workers):
    parents = {n: {k for k in graph if n in graph[k]} for n in graph}
    @functools.cache
    def depth(n):
        return max([depth(k) for k in parents[n]] + [0]) + 1

    def build(n):
        out = dst / modfile(n, '.olean')
        out.parent.mkdir(exist_ok=True, parents=True)
        cmd = ['lean', '-o', str(out), '--tstack=131072', str(modfile(n))]
        p = subprocess.run(cmd, cwd=src, env={**env, 'LEAN_NUM_THREADS': '2'},
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if p.returncode:
            sys.stderr.buffer.write(p.stdout)
            raise RuntimeError(n)

    todo = set(graph)
    done = set()
    running = {}
    with jobs.ThreadPoolExecutor(max_workers=workers) as pool:
        while todo or running:
            ready = sorted((n for n in todo if graph[n] <= done),
                           key=lambda n: (-depth(n), -len(parents[n]), n))
            for n in ready[:workers-len(running)]:
                running[pool.submit(build, n)] = n
                todo.remove(n)
            assert running
            for item in jobs.wait(running, return_when=jobs.FIRST_COMPLETED)[0]:
                item.result()
                done.add(running.pop(item))
                if len(done) % 25 == 0 or not running and not todo:
                    print('Upstream compilation', len(done), '/', len(graph), file=sys.stderr, flush=True)
    assert done == set(graph)


def local_sources():
    names = []
    modules = {}
    for s, count in zip(SUFFIXES, COUNTS, strict=True):
        n = 'Goldbach'+s
        text = (ROOT / modfile(n)).read_text(encoding='utf8')
        deps = re.findall(r'^import (\S+)', text, re.M)
        assert deps and all(d in modules or d in ['Mathlib', UPSTREAM, SMOOTH] for d in deps)
        assert (UPSTREAM in deps) == (s == 'Zero')
        assert (SMOOTH in deps) == (s == 'Bump')
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', text)
        stack = []
        start = len(names)
        for cmd, x in re.findall(r'^(namespace|theorem|end) ([^\s:]+)', text, re.M):
            if cmd == 'namespace':
                stack.append(x)
            elif cmd == 'end':
                assert stack.pop() == x
            else:
                names.append('.'.join(stack+[x]))
        assert not stack and len(names)-start == count, n
        modules[n] = text
    assert len(names) == len(set(names)) == sum(COUNTS)
    frozen = modules['GoldbachCertificates'].split('def Published : Prop :=\n  ')[1].splitlines()[0]
    assert digest(frozen.encode()) == PUBLISHED
    assert {'PsiBlock.sharp', 'NarrowTest.test_or_swap', 'PsiWindow.refute_of',
            'U4Zero.link', 'U4Zero.alternative', 'U4Zero.forced', 'U4Zero.refutation',
            'U4Zero.block_control', 'U4Zero.abundance', 'U4Zero.from_both',
            'PackBridge.exact_packets', 'MixExample.both',
            'SupportRound.supported', 'ShortStock.supply_in_box', 'MarkedSwap.build_marked',
            'FixedCapacity.all_free','FixedCapacity.from_full','FixedCapacity.abundant20',
            'FixedCapacity.missing','FixedCapacity.forces_zero','FixedCapacity.equivalent',
            'TagCover.sharp', 'ListThreshold.alternative', 'ListThreshold.threshold',
            'ListThreshold.overflow', 'ListThreshold.exact_threshold', 'ListThreshold.above',
            'AveragedRow.progression', 'FractionalCover.transfer', 'FractionalCover.estimate',
            'FractionalCover.sharp', 'CoverCost.with_deficit', 'CoverCost.long_lists',
            'CoverCost.half_cover_cost', 'CoverCost.prime_cover_cost',
            'LocalStrip.analytic','NarrowLayers.supply','FineScale.rules','SingleProgression.alternative',
            'LaneBound.price','LaneBound.sharp','LaneBound.threshold','LaneBound.fixed',
            'Focus.closed','Focus.short','Focus.width','FineList.alternative',
            'Pinpoint.obstruction','Pinpoint.abundant','NearTwo.exact_threshold','NearTwo.above',
            'NearTwo.equivalence','Dilution.alternative','Dilution.fixed_zero','Dilution.fixed',
            'SmoothWindow.primitive','SmoothWindow.every','MassRound.pick','SmoothStock.supply',
            'SmallRound.supported','SmoothTransfer.variable_tests','LowZero.obstruction',
            'AllPositive.equivalence','AllPositive.exact_threshold','SmoothLane.threshold',
            'ExactRoot.alternative','ExactRoot.fixed','ExactRoot.primorial','CrossCover.estimate',
            'CrossCover.sharp','CrossCover.pair_bound','TwoLists.exact_threshold','TwoLists.above',
            'NeighborRows.bound','NeighborRows.graph_bound','NeighborRows.closed',
            'MovingExponent.obstruction','MovingExponent.equivalence','MovingExponent.example_iff',
            'PartialCover.fractional','PartialCover.graph','PartialCover.bisect','PartialCover.pair',
            'PartialCover.above','PartialCover.exact_threshold','PartialCover.fixed_iff',
            'PartialCover.moving_iff','PartialCover.fixed_abundance','PartialCover.unique_bound',
            'OrientedRepair.minimum','OrientedRepair.alternative','OrientedRepair.abundance'} <= set(names)
    print(TARGET, PUBLISHED, flush=True)
    return modules, names


def run_local(td, env):
    modules, names = local_sources()
    env = {**env, 'LEAN_PATH': str(td)+os.pathsep+env['LEAN_PATH']}
    cmd = ['lean', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
           '-DwarningAsError=true', '--tstack=131072', '--root='+str(td)]
    for n, text in modules.items():
        path = td / modfile(n)
        path.write_text(text, encoding='utf8')
        subprocess.run(cmd+['-o', str(path.with_suffix('.olean')), str(path)], env=env, check=True)
        print('Compiled', path.name, 'from source.', flush=True)
    q = td/'CheckResults.lean'
    q.write_text('import GoldbachSlices\nimport GoldbachPack\nimport GoldbachExample\nimport GoldbachThreshold\nimport GoldbachFamily\nimport GoldbachThresholdCheck\nimport GoldbachNearOne\nimport GoldbachNearTwo\nimport GoldbachGraph\nimport GoldbachIntersection\nimport GoldbachPrimorial\nimport GoldbachVanishing\nimport GoldbachUnique\n'
                 + '\n'.join('#print axioms '+n for n in names)+'\n', encoding='utf8')
    result = subprocess.run(cmd+[str(q)], env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, encoding='utf8')
    if result.returncode:
        raise RuntimeError(result.stdout)
    found = {}
    for line in result.stdout.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        assert m and m[1] not in found, line
        found[m[1]] = set(m[2].split(', ')) if m[2] else set()
        assert found[m[1]] <= ALLOWED, line
    assert set(found) == set(names)
    record = ROOT/'half-axioms.txt'
    if record.exists():
        assert sorted(record.read_text(encoding='utf8').splitlines()) == sorted(result.stdout.splitlines())
    else:
        record.write_text(result.stdout, encoding='utf8')
    print('Lean OK.',len(names),'theorem declarations. Axioms',', '.join(sorted(set.union(*found.values()))),flush=True)
    print('U4 is open. The zero alternatives are unconditional. The threshold equivalence and representation corollary use PrimitiveLine.',flush=True)
    subprocess.run([sys.executable, '-B', str(ROOT/'audit_half.py')], check=True)
    subprocess.run([sys.executable, '-B', str(ROOT/'audit_smooth.py')], check=True)


def main():
    if not __debug__:
        raise SystemExit('Use Python without -O.')
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--source-dir', type=Path, default=Path.cwd(), help='root containing the pinned Conjectures sources')
    p.add_argument('--use-lean-path', action='store_true', help='use existing PATH and LEAN_PATH')
    p.add_argument('--jobs', type=int, default=2)
    p.add_argument('--reuse-upstream', type=Path, help='trusted precompiled project modules, e.g. .lake/build/lib/lean')
    args = p.parse_args()
    assert args.jobs > 0
    env = environment(args.use_lean_path)
    src = args.source_dir.resolve()
    graph = sources(src)
    with tempfile.TemporaryDirectory() as tmp:
        td = Path(tmp).resolve()
        dest = args.reuse_upstream.resolve() if args.reuse_upstream else td / 'project'
        env['LEAN_PATH'] = str(dest)+os.pathsep+env['LEAN_PATH']
        if not args.reuse_upstream:
            compile_upstream(src, dest, graph, env, args.jobs)
        assert all((dest / modfile(n, '.olean')).is_file() for n in graph)
        run_local(td, env)


if __name__ == '__main__':
    main()
