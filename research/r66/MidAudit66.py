"""Absolute-position replay of the mid restrictions. No G0 is defined."""
from collections import Counter

def table(k, l, m, r):
    a = dict(O1="1RA", A1="1RB", B1="1RG", G1="0RH", H0="0LK",
             K1="1LL", L1="1LM", M1="1LK", F1="0LR")
    for s, code in zip("KLMR", (k, l, m, r)):
        a[s+"0"] = str((code-1)%2) + "LR"[((code-1)//2)%2] + chr(65+(code-1)//4)
    return a


def step(a, s, h, tape):
    w, d, q = a[s + str(int(h in tape))]
    (tape.add if w == "1" else tape.discard)(h)
    return q, h + (1 if d == "R" else -1)


def orbit(codes, n, time, head, expected):
    a = table(*codes)
    tape = {0, 1, 2, 3, 5, 6, 7}
    s, h, t = "O", 0, 0
    for i in range(n):
        while t < time(i):
            s, h = step(a, s, h, tape)
            t += 1
        assert s == "K" and h == head(i) and tape == expected(i)
    print("orbit", codes, n, "points", "last", t, h, min(tape))


def circuit(codes, stay):
    a = table(*codes)
    hist = Counter()
    for s in stay:
        for i in range(512):
            q, h = s, 0
            tape = {x-4 for x in range(9) if i >> x & 1}
            for t in range(1, 5):
                q, h = step(a, q, h, tape)
                if q in stay:
                    hist[t] += 1
                    break
            else:
                raise ValueError((s, i, h))
    print("circuit", codes, stay, sorted(hist.items()))


def main():
    for k in (43, 47):
        circuit((k, 44, 23, 45), "KL")
    for m in (43, 51):
        circuit((52, 23, m, 41), "KM")
    orbit((52, 41, 23, 43), 151, lambda i: 3*i*i+7*i+18, lambda i: -2-2*i,
          lambda i: {1, 2, 3, 5, 6, 7} | {-2*j for j in range(i+1)})
    for d, r in ((2, 41), (3, 29)):
        orbit((52, 23, 51, r), 15, lambda i: (8+4*d)*2**i+19-d, lambda i: -1-d,
              lambda i: set(range(8)) | {-1-d*(i+1)})


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    main()
