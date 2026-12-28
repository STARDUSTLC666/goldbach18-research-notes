"""Bind both independent absolute-coordinate checks to the Lean table."""
from itertools import product
from pathlib import Path
import re
import Local17 as tm
from LocalCheck import verify


def read_table():
    src = Path(__file__).with_name("src").joinpath("Local70.lean").read_text()
    block = src.split("def table : Machine 17\n")[1].split("\n\n")[0]
    words = []
    option = r"none|some \((?:true|false),(?:true|false),\d+\)"

    def encode(text):
        if text == "none":
            return "---"
        bit, right, state = text[6:-1].split(",")
        assert 0 <= int(state) < 17
        return ("1" if bit == "true" else "0") + ("R" if right == "true" else "L") + chr(65 + int(state))

    for i, line in enumerate(block.splitlines()):
        hit = re.fullmatch(rf"  \| (\d+|_) => \(({option}),({option})\)", line)
        assert hit and hit[1] == ("_" if i == 16 else str(i))
        words.append(encode(hit[2]) + encode(hit[3]))
    assert len(words) == 17
    return "_".join(words)


def locality():
    count = 0
    for p in range(2, 49):
        if tm.gate(p):
            continue
        tail = (-5, -3, -2, p+3, p+4, p+5, p+6)
        for values in product((False, True), repeat=len(tail)):
            exterior = {i for i, bit in zip(tail, values) if bit}
            cells = exterior | set(range(p+1)) | {p+2}
            for n, state, head, tape in tm.run(tm.ENTRY, cells, 2*p+6):
                assert -1 <= head <= p+2
            assert (n, state, head) == (2*p+6, tm.ENTRY, 0)
            assert tape == exterior | set(range(p)) | {p+1, p+2}
            count += 1
    return count


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    assert read_table() == tm.TABLE
    print("All 34 transition slots agree with src/Local70.lean")
    tm.audit()
    for p in range(2, 49):
        for q in range(2, 49):
            verify(p, q)
    print("Verified checkpoints in 2209 ordered pairs")
    print("Left rejections with exterior bits", locality())
    tm.replay(tm.ENTRY, tm.pair(24, 3), 2417, tm.STOP, 3, tm.output(29))
    print("C(24,3) halts at H(29) after 2417 steps")


if __name__ == "__main__":
    main()
