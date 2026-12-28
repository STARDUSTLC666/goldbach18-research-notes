"""Replay the two partial tables with absolute integer head positions."""
def table(wide):
    A = dict(O1="1RA", A1="1RB", B1="1RG", G1="0RH", G0="1RM",
             H0="0LK", K0="0LG", M0="0RM", M1="1LK")
    if wide:
        A.update(K0="0LL", K1="1LL", L0="0LG", L1="1LM")
    return A


def verify(wide):
    A = table(wide)
    tape = {0,1,2,3,5,6,7}
    h,s,t = 0,"O",0
    for i in range(13):
        goal = 12*2**i+13 if wide else 128*2**i-105
        while t < goal:
            w,d,s = A[s+str(int(h in tape))]
            (tape.add if w=="1" else tape.discard)(h)
            h += 1 if d == "R" else -1
            t += 1
        marker = -2 if wide else 5
        exponent = i if wide else i+4
        assert h == (marker-3 if wide else marker-2)
        assert tape == {h-(2 if wide else 1)*exponent,marker,5,6,7} | ({0,1,2} if wide else set())
        assert s=="G"
        print("spaced" if wide else "plain",i,t,h,min(tape))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Use Python with assertions enabled")
    verify(False)
    verify(True)
