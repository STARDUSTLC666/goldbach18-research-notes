"""Independent finite SAT check of the 193-, 203-, 204- and 205-move prefixes.

Requires python-sat with Cadical195. This is a finite enumeration.
Prefix203.lean and its companion modules prove statements about the
listed representatives without assuming completeness of this enumeration.
The reference machine is from dukedomlyx and OpenAI Codex,
CGandGameEngineLearner/goldbach-proofs commit 18907f35d5d7f9b31c3ae4941987166c03a012dc.
"""
from collections import defaultdict
from itertools import combinations
from pathlib import Path

from pysat.solvers import Cadical195


def parse(text):
    return {chr(65 + i) + str(j): row[3*j:3*j+3]
            for i, row in enumerate(text.split('_')) for j in (0, 1)}


reference = parse(
    '0RK1RA_0LC1RB_1LF1LG_0RB1LP_0LJ0RP_1RF1LM_0LH0LG_1LI1LH_0RA0RL_'
    '0RJ0RP_0RN0RD_0RF1RL_0RB1LG_1RN1RB_---1RB_1LQ1RP_0LE0LO')


def trace(machine, start, depth):
    ones = set()
    head = 0
    state = start
    for _ in range(depth):
        read = int(head in ones)
        act = machine.get(state + str(read), '---')
        if act == '---':
            break
        yield str(read) + act[:2]
        (ones.add if act[0] == '1' else ones.discard)(head)
        head += 1 if act[1] == 'R' else -1
        state = act[2]


def canonical(start, machine):
    names = [start]
    rows = []
    for name in names:
        row = ''
        for b in '01':
            t = machine.get(name + b, '---')
            if t == '---':
                row += '---'
            else:
                if t[2] not in names:
                    names.append(t[2])
                row += t[:2] + chr(65 + names.index(t[2]))
        rows.append(row)
    return '_'.join(rows)


def clash(word, i, j):
    while max(i, j) < len(word):
        if word[i][0] != word[j][0]:
            return False
        if word[i] != word[j]:
            return True
        i, j = i+1, j+1
    return False


def anchors(word, indices, depth=10):
    if len(indices) <= 1 or depth <= 1:
        return indices[:1]
    groups = defaultdict(list)
    for i in indices:
        groups[word[i][1:]].append(i)
    out = []
    for ids in groups.values():
        options = [[ids[0]]]
        for b in '01':
            later = [i+1 for i in ids if i+1 < len(word) and word[i+1][0] == b]
            options.append([j-1 for j in anchors(word, later, depth-1)])
        out.extend(max(options, key=len))
    return out


def enumerate_prefix(n):
    k = 16
    word = list(trace(reference, 'C', n))
    assert len(word) == n
    choices = [anchors(word, [i for i in range(n) if word[i][0] == b])
               for b in '01']
    fixed = max(choices, key=len)
    assert len(fixed) <= k and all(clash(word, i, j) for i, j in combinations(fixed, 2))

    identifiers = {}

    def var(*key):
        if key not in identifiers:
            identifiers[key] = len(identifiers) + 1
        return identifiers[key]

    with Cadical195() as solver:
        def add(*lits):
            solver.add_clause(lits)

        def mutex(vs):
            for a, b in combinations(vs, 2):
                add(-a, -b)

        # The anchors represent pairwise distinct controls. Remaining names
        # can be introduced in order of first occurrence.
        for c, i in enumerate(fixed):
            add(var(i, c))
        for i in range(n+1):
            labels = [var(i, c) for c in range(k)]
            add(*labels)
            mutex(labels)
            if i == n:
                break
            b = word[i][0]
            for c in range(k):
                add(-var(i, c), var('action', c, b, word[i][1:]))
                for j in range(k):
                    add(-var(i, c), -var(i+1, j), var('next', c, b, j))
                if c > len(fixed):
                    add(-var(i, c), *(var(u, c-1) for u in range(i)))
        for c in range(k):
            for b in '01':
                mutex([var('next', c, b, j) for j in range(k)])
                mutex([var('action', c, b, a) for a in ('0L','0R','1L','1R','--')])
        add(*(var('action', c, b, '--') for c in range(k) for b in '01'))
        answers = set()
        while solver.solve():
            vals = set(solver.get_model())
            colors = [next(j for j in range(k) if var(i,j) in vals) for i in range(n+1)]
            table = {}
            for i, token in enumerate(word):
                slot = chr(65+colors[i]) + token[0]
                action = token[1:] + chr(65+colors[i+1])
                assert table.setdefault(slot, action) == action
            assert len(table) == 31
            start = chr(65+colors[0])
            assert list(trace(table, start, n)) == word
            answers.add(canonical(start, table))
            solver.add_clause([-var(i, c) for i, c in enumerate(colors)])
        return answers


if __name__ == '__main__':
    rows = Path(__file__).with_name('tables203.txt').read_text().splitlines()
    assert len(rows) == 24
    for n, count in ((205, 0), (204, 4), (203, 24), (193, 24)):
        actual = enumerate_prefix(n)
        goal = list(trace(reference, 'C', n))
        supplied = [canonical('G', parse(row)) for row in rows
                    if list(trace(parse(row), 'G', n)) == goal]
        assert len(actual) == len(supplied) == count
        assert set(supplied) == actual
        print(f'{n} moves, {count} tables up to state renaming, supplied list agrees.')
