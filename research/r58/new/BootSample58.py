"""Finite illustration for the R57 approximation. No Lean proof uses it."""
TABLE = """
1RP1LF 0LA1RG 0LP1LC 0LF0RQ 1LB0LJ 1LQ0RO
0RO0RH 0LK1RI 0LJ1RH 1LP1LJ 1RP1LL 1RN1LM
1RN1LK 0RO1RN 0RD1RR 0RO1LC 1LE1RQ ---1RB
""".split()

def pair(p, q, i):
    return set(range(i, i+p+1)) | set(range(i+p+2, i+p+q+3))

def run(p, q, a, b):
    state, x, ones, erased = 'O', 0, pair(p, q, 0), set()
    for t in range(1, 3001):
        j = 3 if x in ones else 0
        bit, d, state = TABLE[ord(state)-65][j:j+3]
        assert state != '-'
        if bit == '1':
            ones.add(x)
        else:
            if x in ones and p+2 <= x <= p+q+2:
                erased.add(x)
            ones.discard(x)
        x += 1 if d == 'R' else -1
        if state == 'O' and ones == pair(a, b, x):
            print(f'({p},{q}) -> ({a},{b}) in {t} steps, second-block erasures {sorted(erased)}')
            return erased
    raise AssertionError("sample horizon exceeded")

if __name__ == '__main__':
    assert run(2, 37, 39, 2) == {7, 40, 41}
    assert run(2, 101, 103, 2) == {7, 104, 105}
    assert run(2, 361, 363, 2) == {7, 364, 365}
