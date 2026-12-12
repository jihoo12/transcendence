"""Finite checks of the schedule in Ordinal.md with decidable toy programs.

Label 0 is the greatest row. Positive labels enumerate pairs (block, offset)
in diagonal order, presenting omega squared below 0. No jump oracle is used.
"""

from dataclasses import dataclass
from math import isqrt


def key(i):
    if i == 0:
        return (1, 0, 0)
    d = (isqrt(8 * (i - 1) + 1) - 1) // 2
    b = i - 1 - d * (d + 1) // 2
    return (0, b, d - b)


def below(i, j):
    return key(i) < key(j)


@dataclass
class Row:
    done: list
    guesses: list


def witness(rows, j, n, stage):
    # Even frames are dummy questions. Odd frames halt after a delay or
    # wait for a particular bit from a lower row. Others loop forever.
    if n % 2 == 0:
        return False
    e = n // 2
    if stage < e + 2 or e % 3 == 2:
        return False
    i = (e + j) % 5 + 1
    if e % 3 == 0 or not below(i, j):
        return True
    return i < len(rows) and len(rows[i].done) > 1 and rows[i].done[1] == 1


def allowed(rows, j, n):
    bound = j + n
    return all(i < len(rows) and len(rows[i].done) >= bound
               for i in range(bound + 1) if below(i, j))


def run(stages, cuts=(), corrupt=None):
    rows = []
    trace = []
    for s in range(stages):
        rows.append(Row([], []))
        actions = []
        bits = []
        for j, row in enumerate(rows):
            n = len(row.done)
            for k, bit in enumerate(row.done):
                if not bit and witness(rows, j, k, s):
                    raise ValueError("refuted no")
            action = None
            bit = 0
            if len(row.guesses) > n:
                if witness(rows, j, n, s):
                    action = "release"
            elif allowed(rows, j, n):
                # Frame 1 always completes in every row of a truthful run.
                bit = int((n % 2 == 1 and (n // 2) % 3 != 2) or (j, n) in cuts)
                action = "ask"
            if corrupt == (s, j):
                bit ^= 1
            if action != "ask" and bit:
                raise ValueError("nonzero padding")
            actions.append((action, bit))
            bits.append(bit)
        for row, (action, bit) in zip(rows, actions):
            if action == "ask":
                row.guesses.append(bit)
                if not bit:
                    row.done.append(0)
            if action == "release":
                row.done.append(1)
        trace.append(tuple(bits))
    return rows, trace


def check():
    stages = 96
    base, trace = run(stages)
    assert len(base[0].done) >= 6
    count = 0
    for i in range(7):
        for m in range(0, min(8, len(base[i].done)), 2):
            rows, altered = run(stages, {(i, m)})
            assert len(rows[i].done) == m
            first = next(k for k in range(stages) if trace[k] != altered[k])
            assert [j for j in range(first + 1)
                    if trace[first][j] != altered[first][j]] == [i]
            for j, row in enumerate(rows):
                if below(j, i):
                    assert row == base[j]
                if below(i, j):
                    assert row.guesses == base[j].guesses[:len(row.guesses)]
                    assert all(max(j, n) <= max(i, m) for n in range(len(row.guesses)))
                assert row.done == base[j].done[:len(row.done)]
            count += 1
    # Repeat the cut in the presence of an existing higher stall.
    for i in (1, 2, 3, 4, 5):
        rows, _ = run(stages, {(0, 4), (i, 6)})
        assert len(rows[i].done) == 6
        assert len(rows[0].done) <= 4
    # Corrupt an unavailable slot and a true halting guess.
    for bad, reason in [((1, 0), "nonzero padding"), ((2, 1), "refuted no")]:
        try:
            run(10, corrupt=bad)
        except ValueError as exc:
            assert str(exc) == reason
        else:
            raise AssertionError(bad)
    print(f"{count} cuts, 5 double cuts and 2 rejection checks passed")
    print("Completed frames at the top row after 96 stages:", len(base[0].done))


if __name__ == "__main__":
    check()
