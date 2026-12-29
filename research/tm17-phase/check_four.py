"""Absolute-coordinate regression for the four concrete Phase completions."""
from pathlib import Path
import sys
sys.dont_write_bytecode = True
import audit

if not __debug__:
    raise SystemExit("Assertions required")

base = audit.RULE.copy()
representatives = set()
cases = 0
for swap in (False, True):
    for extra in (0, 2):
        c, p = ("P", "C") if swap else ("C", "P")
        m = base.copy()
        m.update({"D1": "1R"+c, c+"0": "1L"+c, c+"1": "0L"+p,
                  p+"0": "0RO" if extra else "0RI", p+"1": "1L"+p})
        row = "_".join(m[k+"0"]+m[k+"1"] for k in "ABCDEFGHIJKLMNOPQ")
        if not swap:
            representatives.add(row)
        audit.RULE.update(m)
        for n in range(3, 48):
            right = set(range(n+3, n+7)) | {-2, n+10}
            src = set(range(1, n+2)) | right
            for a in range(1, n):
                initial = ("D", n+2-a, src)
                if a == 1:
                    target = audit.point(n-1, 4, {-2, n+10})
                    duration = 2*n+6+extra
                else:
                    target = ("B", n-a+3, {1, 2} | set(range(n-a+4, n+2)) | right)
                    duration = 2*(n-a)+9+extra
                assert audit.move(initial, duration) == target
                cases += 1

        x = audit.point(3, 3, set())
        ticks = [0]
        for a in (3, 5, 7):
            t = audit.trial(a, a-1)+9+audit.trial(3, 2)
            t += 14+audit.trial(a+3, 2)+2*(a+3)+6+extra
            x = audit.move(x, t)
            ticks.append(ticks[-1]+t)
            assert x == audit.point(a+2, 3, set())
        start = 3350+11*extra
        x = audit.move(x, start-ticks[-1])
        print("swap", swap, "extra", extra, "rows 6/8/10/12 at", ticks, "runaway at", start)
        for p in range(5, 66, 2):
            s, h, data = audit.accept(p, 2, set())
            assert x == (s, h+8, set(range(8)) | {j+8 for j in data})
            x = audit.move(x, p*p+11*p+36)

log = Path(__file__).parent / "dfs" / "pass3.txt"
assert representatives == {line.split()[1] for line in log.read_text().splitlines()}
print("marker tests", cases, "transitions", audit.STEPS)
