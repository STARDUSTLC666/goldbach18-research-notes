"""Check the U4 distribution estimates and the simultaneous bounds for both paths."""

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parent
MATHLIB = 'fc4f59e577feb1a4956671bc04ac18aaaf8cd842'
PUBLISHED = '5562b549a1c75afabec00031eae710be01666342342b782b96d11072e8c05a5a'
TARGET = 'L-sieve-parity-u4-beurling-capacity-obstruction'
BASE = 'Certificates Density Free Window Profile Slices Inverse Divisor Tag Cover Translate Family Prefix LogBudget EulerCover Tilt CleanRows WideRows RowMoment Outliers FullMoment PrimeCount SquarePrice SquareRows TauPowers TauError TauMoment TauCut TauReduction Empirical Optimize Remaining OffsetRows OffsetEnergy OffsetSieve PatternLaw PatternCost PatternAtoms PatternTransfer PatternEvent PatternScore PatternEntropy PatternKL PatternPredict PatternMix PatternRemaining PeriodAverage PeriodBlocks PeriodEnergy PeriodMax LocalSieve LocalMobius LocalTransfer CommonErrors CommonRows CommonSet CommonAtoms CommonCover CommonProjection LocalChoice ClassUnion ChoiceRemaining CharacterEnergy WholeEnergy RootTransfer LongProfile LongMatching LongPacking PackingEnergy PackingMenu PackingStable PackingSelection RootLengths RootResidues RootOptions RootMenu RootPacking RootCost RootRows RootReduction RootRemaining FreeMoment FreeTarget FreeTransfer FreeRows FreeTail FreeMain FreeSieve FreeCoverage FreeInverse FreeThreshold FreeComplete FreeRich FreeRemaining RowIncidence RowRare RowSquares RowBridge RowSieve RowUniform BranchTable BranchPrice BranchPrune BranchTree SparseMatch SparseFamily SparseRounds SparseBalanced SparseCells BranchPacking MassWindow MassRows MassCells BranchRemaining'.split()
BASE += 'AvoidRows AvoidError AvoidSieve AvoidScale PeelRows PeelStable PeelTail PeelWeighted PeelLocal PeelUniform PeelPrice PeelBranch PeelFans PeelCore MaskSplit MaskBudget MaskError MaskDepth MaskTransfer MaskFull MaskCompare MaskCells MaskJoint MaskStrong PeelLoop PeelFixed PeelLoss PeelReduction PeelRemaining'.split()
BASE += 'ProductMean ProductSeries ProductTransfer ProductBand ProductAtoms ProductWeights ProductSum ProductMoment ProductWindow ProductException ProductTail ProductCosts ProductEstimate ProductCount ProductLimit ProductGlobal ProductHits ProductMove ProductPair ProductProfile ProductLevels ProductJoint ProductScarce ProductThreshold ProductRich ProductPersist ProductGrowth ProductCommon ProductAlternative ProductRemaining'.split()
BASE += 'DeficitMass DeficitDensity DeficitRow DeficitAverage DeficitDual DeficitLower DeficitBudget DeficitClean DeficitFull DeficitMoment DeficitRate DeficitFamily DeficitCertificate DeficitNonunit DeficitUniform DeficitTail DeficitPair DeficitStable DeficitAlternative DeficitMean DeficitFrequency DeficitCoverage DeficitRemaining'.split()
NEW = 'BalanceLocal BalanceVariance BalanceSignal BalanceMask BalanceGate BalancePolynomial BalanceShort BalanceEnvelope BalanceLevels BalanceSieve BalanceWindow BalanceTransfer BalanceTune BalanceTest BalanceRow BalanceClean BalanceFamily BalanceUniform BalanceTail BalanceVariation BalanceRobust BalanceOriginal BalanceScale BalanceChain BalancePath BalanceEvents BalancePair BalanceAlternative BalanceRemaining BalanceFrequency BalanceCoverage'.split()
COUNTS = [164, 17, 71, 57, 70, 95, 81, 4, 7, 5, 5, 6, 5, 3, 4, 4, 5, 5, 4, 3, 5, 4, 6, 5, 5, 3, 2, 6, 5, 4, 5, 2, 2, 3, 2, 12, 5, 5, 3, 6, 4, 5, 5, 4, 3, 2, 6, 7, 6, 3, 4, 3, 4, 5, 4, 5, 4, 3, 3, 6, 3, 2, 5, 4, 4, 3, 5, 6, 3, 8, 3, 2, 5, 4, 2, 4, 2, 3, 3, 5, 2, 9, 7, 6, 3, 5, 8, 4, 4, 4, 7, 5, 5, 2, 5, 3, 2, 4, 4, 4, 7, 6, 4, 4, 3, 2, 5, 4, 3, 3, 2, 3, 4, 2, 3, 3, 4, 5, 4, 2, 3, 1, 1, 2, 4, 6, 3, 4, 3, 4, 1, 2, 2, 4, 5, 2, 1, 3, 4, 6, 2, 5, 1, 5, 3, 2, 1, 5, 6, 5, 2, 4, 3, 2, 2, 1, 4, 4, 1, 4, 2, 3, 5, 3, 2, 3, 3, 4, 3, 3, 3, 1, 1]
COUNTS += [4,3,2,5,4,5,3,2,2,2,5,3,4,3,3,3,5,2,4,4,2,2,1]
COUNTS += [11,5,5,4,5,6,4,5,5,5,4,2,5,5,3,3,2,3,3,5,3,5,4,3,1,4,1,4,1,3,2]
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
        deps[n] = set(imports) - {'Mathlib'}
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
    visit('GoldbachBalanceCoverage')
    assert seen == set(modules)
    assert len(names) == len(set(names)) == sum(COUNTS) == 1386
    assert sum(COUNTS[len(BASE):]) == 121
    frozen = modules['GoldbachCertificates'].split('def Published : Prop :=\n  ')[1].splitlines()[0]
    assert digest(frozen.encode()) == PUBLISHED
    assert {'SwapMoment.full', 'PrimeCount.endpoint', 'SquareRows.quotient_moment',
            'TauMoment.full', 'TauCut.upper', 'TauCut.shape', 'TauReduction.exact_free',
            'TauReduction.exact_window', 'TauReduction.restrictions', 'Empirical.optimal',
            'RemainingCapacity.alternative', 'RemainingCapacity.exact_remaining',
            'OffsetSieve.progression', 'PatternLaw.total', 'PatternAtoms.bound',
            'PatternTransfer.uniform', 'PatternEvent.count', 'PatternEvent.rare',
            'PatternScore.floor_mass', 'PatternEntropy.variational', 'PatternKL.optimal',
            'PatternKL.bound', 'PatternKL.sharp', 'PatternPredict.list_bound',
            'PatternMix.sharp', 'PatternRemaining.exact_remaining',
            'PeriodBlocks.orthogonal', 'PeriodMax.weak', 'LocalSieve.moment',
            'LocalTransfer.transfer', 'CommonRows.progression', 'CommonSet.most',
            'CommonSet.loss', 'CommonAtoms.witness', 'CommonCover.fractional',
            'CommonProjection.projected', 'LocalChoice.entropy', 'LocalChoice.sharp',
            'ClassUnion.bound', 'ChoiceRemaining.exact_remaining',
            'CharacterEnergy.identity', 'CharacterEnergy.units', 'WholeEnergy.squared',
            'RootTransfer.energy', 'RootTransfer.periodic', 'LongProfile.transfer',
            'LongMatching.plentiful', 'LongPacking.all', 'PackingEnergy.choose_two',
            'PackingMenu.Menu.limit', 'PackingMenu.Menu.select', 'RootLengths.tau_bound',
            'RootLengths.margin', 'RootOptions.feasible', 'RootMenu.supply',
            'RootPacking.simultaneous', 'RootPacking.meaning', 'RootCost.fractional',
            'RootRows.loss', 'RootRows.partners', 'RootReduction.discount',
            'RootReduction.sharp', 'RootRemaining.exact_remaining',
            'FreeMoment.point', 'FreeMoment.moment', 'FreeTarget.realise',
            'FreeTarget.energy', 'FreeTransfer.transfer', 'FreeRows.sum_rows',
            'FreeTail.global_moment', 'FreeMain.combined', 'FreeSieve.capacity',
            'FreeSieve.simultaneous', 'FreeCoverage.chosen', 'FreeInverse.inverse_sieve',
            'FreeInverse.global', 'FreeThreshold.sharp', 'FreeComplete.low_cost',
            'FreeRich.prune', 'FreeRich.few', 'FreeRich.many',
            'FreeRemaining.alternative', 'FreeRemaining.exact_remaining',
            'RowIncidence.square', 'RowRare.total', 'RowSquares.sum_sq', 'RowBridge.tail',
            'RowSieve.simultaneous', 'RowUniform.all_rows', 'RowUniform.cumulative',
            'RowUniform.sharp', 'BranchTable.priced', 'BranchPrice.enough',
            'BranchPrune.choose_row', 'BranchTree.nested', 'SparseMatch.exists_matching',
            'SparseFamily.common', 'SparseRounds.simultaneous', 'SparseBalanced.protected_row',
            'SparseCells.plenty', 'BranchPacking.supply', 'BranchPacking.large',
            'MassWindow.cheap', 'MassWindow.trim', 'MassRows.exceptional',
            'MassCells.extend', 'MassCells.most', 'BranchRemaining.alternative', 'BranchRemaining.exact_remaining',
            'AvoidRows.split', 'AvoidSieve.estimate', 'AvoidSieve.upper', 'AvoidScale.small',
            'PeelStable.prune', 'PeelLocal.through', 'PeelUniform.uniform',
            'PeelPrice.weighted', 'PeelPrice.product', 'PeelFans.near', 'PeelFans.far',
            'PeelCore.extract', 'PeelCore.extract_distant', 'MaskSplit.signed',
            'MaskError.transfer', 'MaskDepth.depth_bound', 'MaskTransfer.mask',
            'MaskFull.extract', 'MaskCompare.moves', 'MaskCells.dense', 'MaskJoint.select',
            'MaskStrong.main', 'MaskStrong.large', 'PeelLoop.shelter', 'PeelLoop.persists',
            'PeelFixed.greatest', 'PeelLoss.all_rounds', 'PeelReduction.any_round',
            'PeelReduction.sharp', 'PeelRemaining.exact_remaining',
            'ProductMean.formula', 'ProductSeries.interval', 'ProductBand.core_bound',
            'ProductAtoms.cross', 'ProductWeights.half', 'ProductSum.second',
            'ProductMoment.bound', 'ProductWindow.fourth', 'ProductException.few',
            'ProductTail.tail', 'ProductEstimate.estimate', 'ProductCount.through',
            'ProductLimit.without_mass', 'ProductGlobal.bound', 'ProductHits.dense',
            'ProductMove.unrestricted', 'ProductMove.move', 'ProductPair.survivors',
            'ProductProfile.saving', 'ProductLevels.cost', 'ProductJoint.joint',
            'ProductScarce.assign', 'ProductThreshold.by_set', 'ProductThreshold.sharp',
            'ProductRich.necessary', 'ProductRich.count', 'ProductPersist.exactly',
            'ProductPersist.many', 'ProductGrowth.two', 'ProductGrowth.growing',
            'ProductCommon.witness', 'ProductCommon.distant', 'ProductAlternative.alternative',
            'ProductRemaining.exact_remaining',
            'DeficitMass.expense', 'DeficitDensity.exact_density', 'DeficitRow.row_bound',
            'DeficitAverage.point', 'DeficitAverage.moment', 'DeficitDual.main',
            'DeficitLower.tangent', 'DeficitLower.counting', 'DeficitBudget.trim',
            'DeficitClean.rough', 'DeficitFull.extend', 'DeficitMoment.row',
            'DeficitRate.local_bound', 'DeficitFamily.family', 'DeficitCertificate.cover',
            'DeficitCertificate.sharp', 'DeficitNonunit.total', 'DeficitUniform.partition',
            'DeficitTail.tail', 'DeficitTail.global', 'DeficitPair.witness',
            'DeficitStable.paired', 'DeficitAlternative.alternative', 'DeficitMean.sum',
            'DeficitFrequency.all_prefixes', 'DeficitCoverage.coverage',
            'DeficitRemaining.exact_remaining', 'BalanceGate.estimate',
            'BalancePolynomial.empirical', 'BalanceEnvelope.first', 'BalanceEnvelope.second',
            'BalanceTransfer.estimate', 'BalanceTest.lower', 'BalanceRow.row',
            'BalanceFamily.family', 'BalanceUniform.partition', 'BalanceTail.tail',
            'BalanceRobust.master', 'BalanceOriginal.tail', 'BalanceOriginal.global',
            'BalanceChain.cover', 'BalancePath.trajectory', 'BalanceEvents.bound',
            'BalancePair.simultaneous', 'BalanceAlternative.rounds',
            'BalanceAlternative.alternative', 'BalanceRemaining.exact_remaining',
            'BalanceFrequency.fraction','BalanceCoverage.coverage'} <= set(names)
    return modules, names


def compile_sources(td, env, modules):
    cmd = ['lean', '-DautoImplicit=false', '-DrelaxedAutoImplicit=false',
           '-DwarningAsError=true', '--tstack=131072', '--root='+str(td)]
    for name, text in modules.items():
        path = td / (name+'.lean')
        path.write_text(text, encoding='utf8')
        subprocess.run(cmd+['-o',str(path.with_suffix('.olean')),str(path)], env=env, check=True)
        print('Compiled',path.name,'from source.',flush=True)
    return cmd


def axioms(td, env, cmd, names):
    path = td/'CheckResults.lean'
    path.write_text('import GoldbachBalanceCoverage\n'+''.join('#print axioms '+n+'\n' for n in names),encoding='utf8')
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
    record = ROOT/'balance-axioms.txt'
    if record.exists():
        assert sorted(record.read_text(encoding='utf8').splitlines()) == sorted(r.stdout.splitlines())
    else:
        record.write_text(r.stdout, encoding='utf8')
    print('Lean OK.',len(names),'theorem declarations. Axioms',', '.join(sorted(set.union(*found.values()))),flush=True)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--use-lean-path',action='store_true',help='Use the configured Lean binary and LEAN_PATH.')
    ap.add_argument('--kernel',action='store_true',help='Also run leanchecker on each of the 31 new modules.')
    args = ap.parse_args()
    if not __debug__:
        raise RuntimeError('Enable Python assertions for this check.')
    env = environment(args.use_lean_path)
    modules, names = sources()
    print(TARGET,PUBLISHED,flush=True)
    with tempfile.TemporaryDirectory(prefix='u4-balance-') as td:
        td = Path(td).resolve()
        env['LEAN_PATH'] = str(td)+os.pathsep+env['LEAN_PATH']
        cmd = compile_sources(td,env,modules)
        axioms(td,env,cmd,names)
        if args.kernel:
            for s in NEW:
                subprocess.run(['leanchecker','-v','Goldbach'+s],cwd=td,env=env,check=True)
    subprocess.run([sys.executable,'-B',str(ROOT/'audit_balance.py')],check=True)
    print('The U4 bound remains open for the residual case in BalanceRemaining.Claim.')


if __name__ == '__main__':
    main()
