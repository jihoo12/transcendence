"""Finite-prefix evaluator for the construction in Higher.md.

The input is an abstract binary code for a complete theory. No arithmetic
oracle is simulated. All nonnegative depths m use the same observation space.
"""

from collections import deque
from functools import lru_cache
from itertools import islice, product
from typing import Iterator


def live(word: str, m: int) -> bool:
    """Is this prefix extendible to an interleaved copy of K_m?"""
    return '1' not in word[::2] and word[1::2].count('1') <= m


def holes(m: int) -> Iterator[str]:
    """Yield minimal forbidden prefixes in length-lexicographic order."""
    if m < 0:
        raise ValueError("negative depth")
    queue = deque([''])
    while queue:
        prefix = queue.popleft()
        for bit in '01':
            child = prefix + bit
            if live(child, m):
                queue.append(child)
            else:
                yield child


@lru_cache(maxsize=128)
def first(m: int, n: int) -> tuple[str, ...]:
    return tuple(islice(holes(m), n))


def observe(code: str, m: int, n: int) -> str:
    """Compute n answers, explicitly rejecting insufficient input."""
    if n < 0 or set(code) - set('01'):
        raise ValueError("expected binary input and a nonnegative length")
    candidates = first(m, n)
    j = 0
    out = []
    for _ in range(n):
        hole = candidates[j]
        if code.startswith(hole):
            out.append('1')
            code = code[len(hole):]
            j = 0
        elif hole.startswith(code):
            raise ValueError("need more input bits")
        else:
            out.append('0')
            j += 1
    return ''.join(out)


def encode_prefix(answers: str, m: int) -> str:
    """Realize the requested prefix, then zero answers forever."""
    return ''.join(first(m, len(run)+1)[-1] for run in answers.split('1')[:-1])


def check() -> None:
    cases = 0
    for m in range(5):
        prefixes = first(m, 30)
        for j, h in enumerate(prefixes):
            assert not live(h, m) and live(h[:-1], m)
            assert all(not h.startswith(g) for g in prefixes[:j])
        for bits in product('01', repeat=9):
            answers = ''.join(bits)
            head = encode_prefix(answers, m)
            for i in range(m+1):
                tail = '01' * i + '0' * 40
                assert observe(head + tail, m, 15) == answers + '000000'
                cases += 1
        for bits in product('01', repeat=8):
            code = ''.join(bits) + '000'
            assert observe(code + '0'*32, m, 6) == observe(code + '1'*32, m, 6)
    print(f"{cases} round trips and 1280 prefix checks passed")


if __name__ == '__main__':
    check()
    for m in range(4):
        print(f"m={m}    holes={first(m, 6)}")
