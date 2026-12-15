#!/usr/bin/env python3
"""
verify_all.py — Independent standard-library verifier for all machines and cores
in `goldbach18-research-notes`.

Implements the exact frozen relative-tape semantics of
`Conjectures.Goldbach.TmGoldbach18BehaviorChallenge`:
  - Tape is `Z -> Bool`, head is at relative coordinate 0, unlisted cells are 0.
  - `pair(entry, p, q)`: state `entry`, ones at `[0..p] ∪ [p+2..p+q+2]`.
  - `output(stop, n)`: state `stop`, ones at `{-1} ∪ [1..n]`.
  - Missing transition (`---`) halts (`step = None`).
"""

import json
import math
import pathlib
import sys
import time


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    for d in range(3, math.isqrt(n) + 1, 2):
        if n % d == 0:
            return False
    return True


def parse_op(op: str):
    if op is None or op == "---":
        return None
    w = 1 if op[0] == "1" else 0
    dr = 1 if op[1] == "R" else -1
    ns = op[2:]
    return (w, dr, ns)


def load_machine(path: pathlib.Path):
    d = json.loads(path.read_text(encoding="utf-8"))
    raw = d.get("rows") or d.get("table")
    rows = {}
    for st, val in raw.items():
        if isinstance(val, str):
            a, b = val.split()
        else:
            a, b = val[0], val[1]
        rows[st] = (parse_op(a), parse_op(b))
    entry = d.get("entry") or (d.get("obj") or {}).get("entry") or "O"
    stop = d.get("stop") or (d.get("obj") or {}).get("stop")
    if stop is None:
        for st, (o0, _) in rows.items():
            if o0 is None:
                stop = st
                break
    boots = d.get("boots") or (d.get("obj") or {}).get("boots") or []
    return rows, entry, stop, boots


def pair_bits(p: int, q: int) -> int:
    # Relative coordinates [0..p] and [p+2..p+q+2] shifted by offset 0 (all >= 0)
    return ((1 << (p + 1)) - 1) | (((1 << (q + 1)) - 1) << (p + 2))


def output_bits(n: int) -> int:
    # Relative coordinates {-1} ∪ [1..n], shifted by +1 -> bit 0 is -1, bits 2..n+1 are 1..n
    return 1 | (((1 << n) - 1) << 2)


def run_reaches(rows, start_state, init_ones, target_state, target_ones, max_steps=1_500_000):
    """Exact relative-coordinate simulator using Python int bitmask anchored at head=pos."""
    pos = 0
    # Keep bitmask anchored at min_idx = -shift; simplest & fast: anchor at offset = 1024
    # Auto-shift if head nears 0.
    shift = 2048
    tape = 0
    for i in init_ones:
        tape |= 1 << (i + shift)
    pos = shift

    # Target canonicalized as (min_rel, normalized_mask)
    if not target_ones:
        tgt_min = None
        tgt_mask = 0
    else:
        tgt_min = min(target_ones)
        tgt_mask = 0
        for i in target_ones:
            tgt_mask |= 1 << (i - tgt_min)

    st = start_state
    for step in range(1, max_steps + 1):
        b = (tape >> pos) & 1
        op = rows[st][b]
        if op is None:
            return None
        w, dr, ns = op
        if w:
            tape |= 1 << pos
        else:
            tape &= ~(1 << pos)
        pos += dr
        st = ns
        if pos < 16:
            tape <<= 2048
            pos += 2048
        if st == target_state:
            if tgt_min is None:
                if tape == 0:
                    return step
            else:
                expected_low = pos + tgt_min
                if expected_low >= 0 and tape == (tgt_mask << expected_low):
                    return step
    return None


def verify_full_machine(name: str, path: pathlib.Path, max_pq: int = 25):
    t0 = time.time()
    rows, entry, stop, boots = load_machine(path)
    assert entry != stop, f"{name}: entry == stop"
    assert rows[stop][0] is None, f"{name}: stop reading 0 does not halt"

    # 1. Verify B(1, q) -> output(stop, q+1)
    for q in range(2, max_pq + 1):
        init = list(range(2)) + list(range(3, q + 4))
        tgt = [-1] + list(range(1, q + 2))
        s = run_reaches(rows, entry, init, stop, tgt, max_steps=50_000)
        assert s is not None, f"{name}: B(1, {q}) failed"

    # 2. Verify pairRules on 2 <= p, q <= max_pq + odd composites
    pairs = [(p, q) for p in range(2, max_pq + 1) for q in range(2, max_pq + 1)]
    hard = [(25, 2), (2, 25), (35, 2), (2, 35), (49, 2), (2, 49),
            (25, 35), (49, 25), (77, 2), (91, 2), (121, 2), (2, 121)]
    seen = set(pairs)
    for pq in hard:
        if pq not in seen:
            pairs.append(pq)
            seen.add(pq)

    max_step = 0
    for p, q in pairs:
        init = list(range(p + 1)) + list(range(p + 2, p + q + 3))
        if is_prime(p) and is_prime(q):
            tp, tq = p + q, 2
        else:
            tp, tq = p - 1, q + 1
        tgt = list(range(tp + 1)) + list(range(tp + 2, tp + tq + 3))
        s = run_reaches(rows, entry, init, entry, tgt, max_steps=3_000_000)
        assert s is not None, f"{name}: pair({p}, {q}) -> ({tp}, {tq}) failed"
        if s > max_step:
            max_step = s

    # 3. Verify blank-tape boot if claimed
    boot_info = "none"
    if boots:
        checked = []
        tgt22 = list(range(3)) + list(range(4, 7))
        for start_st, expected_t in boots:
            s = run_reaches(rows, start_st, [], entry, tgt22, max_steps=expected_t + 10)
            assert s == expected_t, f"{name}: boot({start_st}) got {s}, expected {expected_t}"
            checked.append(f"{start_st}@{s}")
        boot_info = ", ".join(checked)

    dt = time.time() - t0
    print(f"[PASS] {name:24s} | {len(rows):2d} states | B(1,2..{max_pq}) + {len(pairs)} pairs (max {max_step:,} steps) | boot: {boot_info} ({dt:.2f}s)")


def verify_f12_pass1():
    """Verify PASS #1 (18-state 100% pairRules machine formalized in F12PairRules18.lean)."""
    raw = {
        "A": "1RA 1RK", "B": "0LM 0RB", "C": "--- 0LE", "D": "1LC 1RD",
        "E": "0LJ 1LE", "F": "0RF 1LM", "G": "0LG 1LH", "H": "0LH 0LI",
        "I": "0RA 1RL", "J": "0RP 1RO", "K": "1RN 1RP", "L": "0RL 1RF",
        "M": "1LG 1RB", "N": "0RN 0RB", "O": "1LD 1RL", "P": "0RO 1LQ",
        "Q": "0LR 1LQ", "R": "0RR 1RD",
    }
    rows = {k: tuple(parse_op(x) for x in v.split()) for k, v in raw.items()}
    assert rows["C"][0] is None
    pairs = [(p, q) for p in range(2, 21) for q in range(2, 21)] + [
        (25, 2), (2, 25), (35, 2), (49, 2), (25, 35), (121, 2)
    ]
    max_step = 0
    for p, q in pairs:
        init = list(range(p + 1)) + list(range(p + 2, p + q + 3))
        tp, tq = (p + q, 2) if (is_prime(p) and is_prime(q)) else (p - 1, q + 1)
        tgt = list(range(tp + 1)) + list(range(tp + 2, tp + tq + 3))
        s = run_reaches(rows, "O", init, "O", tgt, max_steps=1_500_000)
        assert s is not None, f"F12 PASS #1 failed on ({p}, {q})"
        max_step = max(max_step, s)
    # Also verify exact boundary obstruction: pair(1, q) -> pair(q+2, 0) in 2*q+30 steps
    for q in range(2, 26):
        init = list(range(2)) + list(range(3, q + 4))
        tgt = list(range(q + 3)) + [q + 4]
        s = run_reaches(rows, "O", init, "O", tgt, max_steps=2 * q + 35)
        assert s == 2 * q + 30, f"F12 PASS #1 boundary obstruction mismatch at q={q}: got {s}"
    print(f"[PASS] {'F12_PASS1 (18st)':24s} | 18 states | {len(pairs)} pairRules (max {max_step:,} steps) + exact B(1,q) obstruction")


def verify_non_inner9_cores():
    # 1. LF8_DIV (8 states, 14 active cells, single-zero-safe)
    lf8 = {
        "TRa": ("0RTRb", "1RTRa"), "TRb": ("1RBE", "1RTRb"),
        "BE": ("NDIV", "0LTLa"), "TLa": ("0LTLb", "1LTLa"),
        "TLb": ("1RF", "1LTLb"), "F": ("0RF3", "0RTRa"),
        "F3": ("0RBE_D", "1RF3"), "BE_D": ("DIV", "0LTLa"),
    }
    tot = 0
    for d in range(2, 16):
        for p in range(2, 55):
            tape = {-2: 1, -1: 1, d + p + 2: 1, d + p + 3: 1}
            for i in range(1, d):
                tape[i] = 1
            for i in range(d + 1, d + 1 + p):
                tape[i] = 1
            s, pos = "BE_D", d + 1
            res = None
            for _ in range(300_000):
                op = lf8[s][tape.get(pos, 0)]
                if op in ("DIV", "NDIV"):
                    res = op
                    break
                if op[0] == "1":
                    tape[pos] = 1
                else:
                    tape.pop(pos, None)
                pos += 1 if op[1] == "R" else -1
                s = op[2:]
                assert -1 < pos < d + p + 2, "LF8_DIV violated single-zero guard"
            assert res == ("DIV" if p % d == 0 else "NDIV"), f"LF8_DIV fail d={d},p={p}"
            tot += 1
    print(f"[PASS] {'LF8_DIV (8st core)':24s} |  8 states | {tot}/{tot} single-zero-safe divisibility checks (d=2..15, p=2..54)")

    # 2. K12_CYC (12 states, 22 cells, zero-drift, single-zero-safe)
    k12 = {
        "TRa": ("0RTRb", "1RTRa"), "TRb": ("1RBE", "1RTRb"),
        "BE": ("0LLNa", "0LTLa"), "TLa": ("0LTLb", "1LTLa"),
        "TLb": ("1LEN", "1LTLb"), "EN": ("0RR1", "0RTRa"),
        "R1": ("0LEN", "1RR1"), "LNa": ("0LLNb", "1LLNa"),
        "LNb": ("1LX", "1LLNb"), "X": ("COMP", "1RH2"),
        "H2": ("0RH2b", "1RH2"), "H2b": ("PRIME", "0RBE"),
    }
    ps = list(range(2, 101)) + [121, 143, 169]
    for p in ps:
        tape = {-3: 1, -2: 1, p + 1: 1, p + 2: 1, 0: 1}
        for i in range(2, p):
            tape[i] = 1
        s, pos = "H2", 1
        res = None
        for _ in range(3_000_000):
            op = k12[s][tape.get(pos, 0)]
            if op in ("PRIME", "COMP"):
                res = op
                break
            if op[0] == "1":
                tape[pos] = 1
            else:
                tape.pop(pos, None)
            pos += 1 if op[1] == "R" else -1
            s = op[2:]
            assert -2 < pos < p + 1, "K12_CYC violated single-zero guard"
        assert res == ("PRIME" if is_prime(p) else "COMP"), f"K12_CYC fail p={p}"
    print(f"[PASS] {'K12_CYC (12st core)':24s} | 12 states | {len(ps)}/{len(ps)} zero-drift single-zero-safe primality checks (p<=169)")


def verify_div8_16t():
    """Verify DIV8_16T (16-transition lossless primality core formalized in Div8Core16T.lean)."""
    tbl = {
        0: ("1L0", "0L1"),
        1: ("1L2", "1L1"),
        2: ("1R7", "0R3"),
        3: ("1R5", "1R3"),
        4: ("0L0", "1R0"),
        5: ("1L4", "0R5"),
        6: ("0R8", "1R6"),
        7: ("---", "0R6"),
        8: ("---", "0L1"),
    }
    active = sum(1 for row in tbl.values() for op in row if op != "---")
    assert active == 16, f"DIV8_16T expected 16 active transitions, got {active}"

    max_steps = 0
    for n in range(2, 301):
        # Smallest divisor d >= 2
        d = n
        for cand in range(2, math.isqrt(n) + 1):
            if n % cand == 0:
                d = cand
                break
        k = n // d
        # Two-sided wall guards: prefix 1s at -4,-3 (behind 00) and suffix 1s behind 0^{d-1}
        # Note: for prime n (k=1), exit head is at n+d-2, so peekR1 reads cell n+d-1;
        # placing the right guard at n+d checks both wall preservation and peekR1 = 0 <-> prime(n),
        # while the inner check verifies max_pos <= n+d-2 (so even cell n+d-1 is never written!).
        guard_r = n + d
        tape = {-4: 1, -3: 1, guard_r: 1, guard_r + 1: 1}
        for i in range(n):
            tape[i] = 1
        st, pos = 4, 0
        steps = 0
        min_pos, max_pos = 0, 0
        while True:
            b = tape.get(pos, 0)
            op = tbl[st][b]
            if op == "---":
                assert st == 8 and b == 0, f"DIV8_16T hit unexpected halt {st}({b}) at n={n}"
                break
            w = 1 if op[0] == "1" else 0
            dr = 1 if op[1] == "R" else -1
            ns = int(op[2:])
            if w:
                tape[pos] = 1
            else:
                tape.pop(pos, None)
            pos += dr
            st = ns
            steps += 1
            if pos < min_pos:
                min_pos = pos
            if pos > max_pos:
                max_pos = pos
            assert steps <= 300_000, f"DIV8_16T exceeded step limit at n={n}"
        assert min_pos == -2, f"DIV8_16T minL mismatch at n={n}: {min_pos}"
        assert max_pos <= n + d - 2, f"DIV8_16T maxR mismatch at n={n}: {max_pos}"
        assert tape.get(-4, 0) == 1 and tape.get(-3, 0) == 1, f"DIV8_16T left guard damaged at n={n}"
        assert tape.get(guard_r, 0) == 1 and tape.get(guard_r + 1, 0) == 1, f"DIV8_16T right guard damaged at n={n}"
        # Verify exact exit tape 1^{n-k} 0 1^{d-1} 0 [8:0] 1^{k-1}
        exp_pos = n + d - k - 1
        assert pos == exp_pos, f"DIV8_16T head mismatch at n={n}: {pos} vs {exp_pos}"
        exp_ones = (
            {-4, -3, guard_r, guard_r + 1}
            | set(range(-2, n - k - 2))
            | set(range(n - k - 1, n - k + d - 2))
            | set(range(exp_pos + 1, exp_pos + k))
        )
        assert set(tape.keys()) == exp_ones, f"DIV8_16T tape mismatch at n={n}"
        peek_r1 = tape.get(pos + 1, 0)
        assert (peek_r1 == 0) == is_prime(n), f"DIV8_16T peekR1 mismatch at n={n}"
        if steps > max_steps:
            max_steps = steps
    print(f"[PASS] {'DIV8_16T (16-trans core)':24s} |  9 rows   | 299/299 lossless guarded primality checks (n=2..300, max {max_steps:,} steps)")


def main():
    root = pathlib.Path(__file__).resolve().parent
    mdir = root / "machines"
    print("=== Independent Verification of goldbach18-research-notes ===")
    verify_f12_pass1()
    verify_non_inner9_cores()
    verify_div8_16t()
    for fname in [
        "G19J0_RECORD_S21.json",
        "M19J0_RECORD_S21.json",
        "X4_LIN_K14_S21.json",
        "X4_LIN_FC15_S22.json",
        "m19_c13_22_boot21.json",
        "OPN22_0LB_BOOT.json",
        "K12_GB24.json",
        "DIV8_16T_S54_BOOT14.json",
        "DIV8_16T_S57_OC85_BOOT14.json",
    ]:
        verify_full_machine(fname.replace(".json", ""), mdir / fname, max_pq=25)
    print("=== ALL CHECKS PASSED (0 FAILURES) ===")


if __name__ == "__main__":
    main()
