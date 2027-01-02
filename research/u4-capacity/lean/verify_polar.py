"""Rebuild all U4 rounding, separation and sparse certificate proofs and check their axiom reports."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parent
MATHLIB = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
PUBLISHED = '5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a'
TARGET = 'L-sieve-parity-u4-beurling-capacity-obstruction'
BASE = 'Certificates Density Free Window Profile Slices Divisor Inverse Tag Cover Translate Family CleanRows WideRows Prefix LogBudget EulerCover Tilt RowMoment Outliers SquarePrice FullMoment SquareRows TauPowers TauError PrimeCount TauMoment TauCut TauReduction Empirical Optimize Remaining OffsetRows OffsetEnergy OffsetSieve PatternLaw PatternCost PatternAtoms PatternTransfer PatternEvent PatternScore PatternEntropy PatternKL PatternPredict PatternMix PatternRemaining PeriodAverage PeriodBlocks PeriodEnergy PeriodMax LocalSieve LocalMobius LocalTransfer CommonErrors CommonRows CommonSet CommonAtoms CommonCover CommonProjection LocalChoice ClassUnion ChoiceRemaining CharacterEnergy WholeEnergy RootTransfer LongProfile LongMatching LongPacking PackingEnergy PackingMenu PackingStable PackingSelection RootLengths RootResidues RootOptions RootMenu RootPacking RootCost RootRows RootReduction RootRemaining FreeMoment FreeTarget FreeTransfer FreeRows FreeTail FreeMain FreeSieve RarePowers RareCut TraceReflection TraceConductors TraceRange TraceParseval SignalProject SignalLift SignalBudget SignalMask SignalDecode SignalFree SignalReadout SignalCross SignalPrime SignalEstimate SignalRemaining OrbitGroup OrbitSplit OrbitCount OrbitSum OrbitHigh OrbitEuler OrbitDiscard OrbitFilter OrbitRules OrbitSieve OrbitAverage OrbitUniform OrbitTarget OrbitOdd OrbitPhase OrbitTwist OrbitBand OrbitRemaining OrbitSquare OrbitMultiples OrbitEnergy OrbitCriterion ArcRoots ArcRow ArcLedger ArcRows ArcMatch ArcFiber ArcCount ArcFourier ArcBudget ArcKernel ArcGram ArcMatrix ArcDisk ArcLength ArcUpper ArcBand ArcTriple ArcRecover ArcRemaining ArcFlat ArcSize WaveFourier WaveChord WaveSplit WaveBoundary WaveSector WaveVariance WaveComplex WaveUnits WaveDiagonal WaveBudget WaveMass WaveLocal WavePair WaveSquares WaveTail WavePrune WaveClean WaveExact WaveGram WaveStable WaveRank WaveTarget WaveRemaining TileGraph TileGrow TileSize TileRange TileBlock TileExtract TilePartition TileGreedy TileCommon TileLift TileMinor TileSupply TilePairs TileSpread TileFourth TilePrimes TileVolume TileParts TileAverage TileAggregate TileBudget TileCompare TileCut TileTrim TileSimultaneous TileColumns TileUpper TileFixed TileSample TileMain TileRemaining TileHazard TilePure TileMarks TileFloor TileDensity FanPrime FanMertens FanScale FanRows FanLoad FanTail FanGlobal FanVolume FanTable FanPool FanMeter FanPrune FanBudget FanIncidence FanReduction FanStock FanFactor FanRange FanSupply FanAvoid FanPacking FanWitness FanCommon FanDensity FanSharp FanResidue FanVote FanScreen FanInterior FanFinal ShiftCode ShiftReserve ShiftPlenty ShiftSlice ShiftGeometry ShiftPair ShiftPack ShiftSupply ShiftIndependent ShiftAxis ShiftDecay ShiftLinks ShiftStrong ShiftResult ShiftAnchor ShiftCount ShiftScreen ShiftFinal ShiftPeel ShiftLocal ShiftCohort ShiftLedger ShiftCore ShiftSavings ShiftBound QuotaPrice QuotaWaste QuotaFlow QuotaPair QuotaBudget QuotaTrack QuotaScale QuotaRows QuotaMirror QuotaScore QuotaDirect QuotaCompare QuotaResult QuotaTriangle QuotaWindow QuotaStrip QuotaPrime QuotaGain QuotaUniform QuotaUpperStrip QuotaMatch QuotaFinal'.split()
NEW = 'PolarStep PolarTangent PolarMove PolarPotential PolarDescent PolarFamily PolarRound PolarDomain PolarBridge PolarCoarse PolarFine PolarSpace PolarPrize PolarForm PolarEdge PolarDual PolarReduction PolarMix PolarWalk PolarNormalize PolarApprox PolarLength PolarClip PolarVotes PolarCompress PolarPressure PolarExamples PolarScreen PolarFinal'.split()
COUNTS = [164, 17, 71, 57, 70, 95, 4, 81, 7, 5, 5, 6, 5, 5, 5, 3, 4, 4, 4, 3, 6, 5, 5, 5, 3, 4, 2, 6, 5, 4, 5, 2, 2, 3, 2, 12, 5, 5, 3, 6, 4, 5, 5, 4, 3, 2, 6, 7, 6, 3, 4, 3, 4, 5, 4, 5, 4, 3, 3, 6, 3, 2, 5, 4, 4, 3, 5, 6, 3, 8, 3, 2, 5, 4, 2, 4, 2, 3, 3, 5, 2, 9, 7, 6, 3, 5, 8, 4, 5, 5, 8, 5, 3, 2, 4, 6, 3, 3, 4, 6, 3, 5, 6, 5, 6, 6, 3, 3, 5, 3, 6, 2, 5, 2, 7, 5, 3, 5, 3, 5, 3, 5, 6, 5, 2, 3, 7, 5, 3, 4, 3, 2, 7, 4, 3, 3, 6, 7, 2, 6, 3, 5, 3, 5, 3, 6, 6, 2, 6, 7, 4, 4, 5, 2, 2, 4, 4, 6, 4, 4, 5, 3, 2, 2, 4, 3, 4, 4, 4, 3, 4, 4, 3, 4, 3, 7, 2, 6, 3, 5, 6, 4, 2, 6, 3, 6, 3, 3, 4, 5, 6, 3, 4, 4, 2, 3, 4, 4, 5, 3, 1, 5, 5, 3, 3, 3, 2, 4, 3, 10, 2, 5, 2, 5, 5, 4, 3, 3, 3, 3, 3, 4, 4, 7, 2, 3, 3, 3, 1, 2, 2, 3, 2, 3, 4, 1, 3, 3, 6, 3, 5, 6, 2, 2, 2, 2, 4, 4, 3, 1, 2, 3, 2, 2, 1, 3, 3, 3, 3, 7, 2, 1, 4, 2, 6, 2, 4, 5, 5, 6, 4, 6, 3, 2, 1, 2, 4, 2, 3, 4, 5, 2, 3, 3, 5, 2, 2, 2, 3, 5, 6, 7, 3, 5, 3, 6, 5, 6, 5, 4, 2, 4, 3, 1, 2, 4, 2, 3, 4, 2, 2, 3, 2]
ALLOWED = {'propext', 'Quot.sound', 'Classical.choice'}


def digest(b):
    return hashlib.sha256(b).hexdigest()


def environment(use_path):
    env = os.environ.copy()
    if not use_path:
        for key in ('PATH', 'LEAN_PATH'):
            env[key] = subprocess.check_output(['lake', 'env', 'printenv', key], text=True).strip()
    env['LEAN_PATH'] = os.pathsep.join(str(Path(v).resolve()) for v in env['LEAN_PATH'].split(os.pathsep) if v)
    version = subprocess.check_output(['lean', '--version'], env=env, text=True).strip()
    assert 'version 4.36.0' in version, version
    pins = json.loads(Path('lake-manifest.json').read_text(encoding='utf8'))['packages']
    assert [p.get('rev') for p in pins if p['name'] == 'mathlib'] == [MATHLIB]
    print(version, flush=True)
    print('Mathlib', MATHLIB, flush=True)
    return env


def sources():
    names, modules, deps = [], {}, {}
    for s, count in zip(BASE+NEW, COUNTS, strict=True):
        n = 'Goldbach'+s
        text = (ROOT / (n+'.lean')).read_text(encoding='utf8')
        imports = re.findall(r'^import (\S+)', text, re.M)
        assert imports and all(d in modules or d == 'Mathlib' for d in imports), n
        deps[n] = set(imports) & modules.keys()
        assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe)\b', text), n
        stack = []
        start = len(names)
        for cmd, x in re.findall(r'^(namespace|theorem|end) ([^\s:]+)', text, re.M):
            if cmd == 'namespace':
                stack.append(x)
            elif cmd == 'end':
                assert stack.pop() == x, (n,x)
            else:
                names.append('.'.join(stack+[x]))
        assert not stack and len(names)-start == count, n
        modules[n] = text
    seen = set()
    def visit(n):
        if n not in seen:
            seen.add(n)
            for d in deps[n]:
                visit(d)
    visit('GoldbachPolarFinal')
    assert seen == set(modules)
    assert len(names) == len(set(names)) == sum(COUNTS) == 1759
    assert sum(COUNTS[len(BASE):]) == 103
    frozen = modules['GoldbachCertificates'].split('def Published : Prop :=\n  ')[1].splitlines()[0]
    assert digest(frozen.encode()) == PUBLISHED
    assert {'PolarStep.preserve', 'PolarMove.possible', 'PolarTangent.tangent',
            'PolarDescent.finish', 'PolarRound.realize', 'PolarFamily.count',
            'PolarBridge.simultaneous', 'PolarCoarse.first', 'PolarFine.realize',
            'PolarSpace.compact', 'PolarForm.represent', 'PolarEdge.boundary',
            'PolarDual.alternative', 'PolarReduction.equivalent', 'PolarMix.normalized',
            'PolarWalk.run', 'PolarApprox.votes', 'PolarVotes.sound', 'PolarClip.clamp',
            'PolarCompress.eventual', 'PolarPressure.necessary', 'PolarExamples.density',
            'PolarScreen.signed', 'PolarScreen.cardinality', 'PolarFinal.converse', 'PolarFinal.equivalent'} <= set(names)
    for line in (ROOT/'polar-SHA256SUMS').read_text().splitlines() if (ROOT/'polar-SHA256SUMS').exists() else ():
        expected, name = line.split('  ', 1)
        assert Path(name).name == name and digest((ROOT / name).read_bytes()) == expected, name
    print(TARGET, 'statement SHA256', PUBLISHED, flush=True)
    print(len(modules),'source modules,',len(NEW),'new modules,',sum(COUNTS[len(BASE):]),'new theorems.',flush=True)
    return modules, names


def compile_sources(td, env, modules):
    cmd = ['lean', '-j2', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
           '-DwarningAsError=true', '--tstack=131072', '--root='+str(td)]
    for name, text in modules.items():
        path = td / (name+'.lean')
        path.write_text(text, encoding='utf8')
        subprocess.run(cmd+['-o',str(path.with_suffix('.olean')),str(path)], env=env, check=True)
        print('Compiled',path.name,'from source.',flush=True)
    return cmd


def axioms(td, env, cmd, names):
    entry = 'GoldbachPolarFinal'
    path = td/'CheckResults.lean'
    path.write_text('import '+entry+'\n'+''.join('#print axioms '+n+'\n' for n in names),encoding='utf8')
    r = subprocess.run(cmd+[str(path)], env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding='utf8')
    if r.returncode:
        raise RuntimeError(r.stdout)
    found = {}
    for line in r.stdout.splitlines():
        m = re.fullmatch(r"'([^']+)' (?:depends on axioms: \[(.*?)\]|does not depend on any axioms)", line)
        assert m and m[1] not in found, line
        found[m[1]] = set(m[2].split(', ')) if m[2] else set()
        assert found[m[1]] <= ALLOWED, line
    assert set(found) == set(names)
    record = ROOT/'polar-axioms.txt'
    if record.exists():
        assert sorted(record.read_text(encoding='utf8').splitlines()) == sorted(r.stdout.splitlines())
    else:
        record.write_text(r.stdout, encoding='utf8')
    print('Lean OK.',len(names),'theorem declarations. Axioms',', '.join(sorted(set.union(*found.values()))),flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--use-lean-path',action='store_true',help='Use the configured Lean binary and LEAN_PATH.')
    ap.add_argument('--kernel',action='store_true',help='Replay the new modules using leanchecker.')
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError('Use Python without -O.')
    env = environment(args.use_lean_path)
    modules, names = sources()
    with tempfile.TemporaryDirectory(prefix='polar-') as work:
        td = Path(work).resolve()
        env['LEAN_PATH'] = str(td) + os.pathsep + env['LEAN_PATH']
        cmd = compile_sources(td,env,modules)
        axioms(td,env,cmd,names)
        if args.kernel:
            for s in NEW:
                subprocess.run(['leanchecker','-v','Goldbach'+s],cwd=td,env=env,check=True)
            print('Kernel replay OK.',len(NEW),'new modules.',flush=True)


if __name__ == '__main__':
    main()
