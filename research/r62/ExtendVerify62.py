"""Independent finite check of the two trajectories in Extend62.lean."""
BASE = """
--- 1RB 0LF 1RG 0LP 1LC 0LF 0RQ 1LH 0LJ 1LQ 0LR
0RO 0RH 0LK 1RI 0LJ 1RH 1LP 1LJ 1RP 1LL 1LF 1LM
0RF 1LK 0RO 1RN 0RD 1RA 0RO 1LC 1LE 1RQ *** 0RJ
""".split()


def check(r, t, limit):
    row = BASE.copy()
    row[34] = r
    ones = {0, 1, 2, 4, 5, 6, 7, 8, 9}
    h, s, now = 0, 'O', 0
    for n in range(limit + 1):
        end = t + 2*n*n + 24*n
        while now < end:
            slot = 2*(ord(s)-ord('A')) + (h in ones)
            assert slot != 34 or now < t
            bit, direction, s = row[slot]
            assert bit in '01' and direction in 'LR'
            (ones.add if bit == '1' else ones.discard)(h)
            h += 1 if direction == 'R' else -1
            now += 1
        bits = '010' + '1'*(2*n+5) + '0' + '111110101'
        assert s == 'O' and h == -8-2*n
        assert ones == {h+i for i, b in enumerate(bits) if b == '1'}
    print('R0=%s n=0..%d last=%d head=%d PASS' % (r, limit, now, h))


if __name__ == '__main__':
    check('1RH', 70, 300)
    check('1LL', 64, 300)
