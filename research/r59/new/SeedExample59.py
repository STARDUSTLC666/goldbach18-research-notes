"""Finite test of the collision criterion. The Lean results do not use it."""
TABLE = """
1RP1LF 0LA1RG 0LP1LC 0LF0RQ 1LB0LJ 1LQ0RO
0RO0RH 0LK1RI 0LJ1RH 1LP1LJ 1RP1LL 1RN1LM
1RN1LK 0RO1RN 0RD1RR 0RO1LC 1LE1RQ ---1RB
""".split()

def orbit(table, p, n):
    # L's low bit is the cell immediately on the left. R's low bit
    # is under the head. Negative R has an infinite high tail of ones.
    L, R, state = 0, -1 if p is None else -1-(1 << (p+1)), 'O'
    for t in range(n+1):
        yield state, L, R
        if t == n:
            return
        j = 3*(R & 1)
        bit, direction, state = table[ord(state)-65][j:j+3]
        if bit == '-':
            raise RuntimeError(f"halt on S({p}) after {t} steps")
        if direction == 'R':
            L, R = 2*L + int(bit), R >> 1
        else:
            L, R = L >> 1, 2*((R & ~1) | int(bit)) + (L & 1)

if __name__ == '__main__':
    changed = TABLE.copy()
    changed[1] = '0LA0RH' # B, read 1
    for table in [TABLE, changed]:
        first = list(orbit(table, 2, 200))
        second = list(orbit(table, 3, 200))
        assert len(set(first)) == len(set(second)) == 201
        print(f"B={table[1]}: no internal repetitions through t=200")
        if table == TABLE:
            assert set(first).isdisjoint(second)
        else:
            assert first[0] == second[22] == ('O', 0, -9)
            print("Cross-stream collision S(2) at 0 = S(3) at 22", second[22])
