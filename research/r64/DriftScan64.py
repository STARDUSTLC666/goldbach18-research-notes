"""Propose drift certificates. Each accepted certificate needs the Lean proof.
The scanner uses actual head coordinates and sets of nonblank positions.
"""
from collections import defaultdict, deque
from math import isqrt


def prime(k):
    return k > 1 and all(k % j for j in range(2, isqrt(k)+1))


def find(row, p, q, lim=200, span=48):
    """Return (p,q,n,d,k,j) or None. True means drift towards the right."""
    if p < 1 or q < 2 or (not (p + q) % 2 and
            any(prime(a) and prime(p+q-a) for a in range(2, p+1))):
        return None
    tape = set(range(p+1)) | set(range(p+2, p+q+3))
    s, h = 14, 0
    heads = []
    previous = defaultdict(deque)
    for t in range(lim+1):
        heads.append(h)
        left = frozenset(h-x for x in tape if x < h)
        right = frozenset(x-h for x in tape if h < x)
        for d, front, back in ((True, right, left), (False, left, right)):
            visits = previous[s, h in tape, d, front]
            while visits and visits[0][0] < t-span:
                visits.popleft()
            for n, before in reversed(visits):
                if (h < heads[n] if d else h > heads[n]):
                    continue
                j = heads[n]-min(heads[n:]) if d else max(heads[n:])-heads[n]
                if all(x > j for x in before ^ back):
                    return p, q, n, d, t-n, j
            visits.append((t, back))
        a = row[2*s+(h in tape)]
        if not a:
            return None
        assert 1 <= a <= 72
        w, to_right, s = (a-1) % 2, ((a-1)//2) % 2, (a-1)//4
        (tape.add if w else tape.discard)(h)
        h += 1 if to_right else -1
    return None


def example(triple):
    row = """--- 1RB 0LF 1RG 0LP 1LC 0LF 0RQ 1LH 0LJ 1LQ 0LR
    0RO 0RH 0LK 1RI 0LJ 1RH 1LP 1LJ 1RP 1LL --- 1LM
    --- 1LK 0RO 1RN 0RD 1RA 0RO 1LC 1LE 1RQ --- 0RJ""".split()
    out = [0 if x == '---' else 1+int(x[0])+2*(x[1]=='R')+4*(ord(x[2])-65)
           for x in row]
    out[22], out[24], out[34] = triple
    return out


if __name__ == '__main__':
    triples = [(23, 23, 32), (23, 23, 46), (23, 23, 50), (23, 43, 32),
               (23, 43, 46), (23, 43, 50), (23, 45, 32), (23, 45, 46),
               (47, 23, 32), (47, 23, 46), (47, 23, 48), (47, 23, 50),
               (58, 23, 50)]
    for triple in triples:
        cert = find(example(triple), 5, 2)
        assert cert
        print(triple, *cert)
