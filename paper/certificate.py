"""Decode and verify the affine Farkas-BSP identities in the 28 Lean proof trees."""

# Standard Library
from pathlib import Path
import re

_HERE = Path(__file__).resolve().parent
ROOT = next(
    (cand for cand in (_HERE.parent, _HERE.parents[1], _HERE)
     if (cand / 'lean' / 'CheeseCutM' / 'SmallNAndDim.lean').is_file()),
    _HERE.parents[3],
)
LEAN = ROOT / 'lean' / 'CheeseCutM' / 'SmallNAndDim.lean'


def fields(word, count, width):
    mask = (1 << width) - 1
    return tuple((word >> (width * i)) & mask for i in range(count))


def triangle_gain(level, count):
    def tent(m):
        return (m + 1) ** 2 // 4 if m > 0 else 0

    return tent(level + 1) - tent(level + 1 - 2 * count)


def row_form(n, pair, level, count):
    """Three times gamma - p S - (L - 1)d, as coefficients of u, w, 1."""
    h, offset = n - 1, 3 * (count - 1)
    if pair == 0:
        a, b = 4 * h - level, 2 * h + level - offset
    elif pair == 1:
        a, b = 2 * level - 2 * h - offset, 2 * h + level - offset
    else:
        a, b = 2 * level - 2 * h - offset, level - 4 * h
    return a, b, h - 3 - level


def prove(context, target, word):
    slots = fields(word, 3, 8)
    multiplier, *weights = fields(word >> 24, 4, 32)
    constant = word >> 152
    total = [0, 0, constant]
    strict = constant > 0
    for slot, weight in zip(slots, weights):
        if weight:
            assert slot < len(context)
            form, is_strict = context[slot]
            total = [a + weight * b for a, b in zip(total, form)]
            strict = strict or is_strict
    assert strict and multiplier > 0
    assert total == [multiplier * term for term in target]


def verify_tree(source, n):
    """Return each leaf with its cuts, after verifying the entire word stream."""
    data = re.search(rf'def bspWords_{n} : List ℕ := \[([^\]]+)\]', source)
    meta = re.search(rf'def bspMeta_{n} : ℕ × ℕ × ℕ := \(([^)]+)\)', source)
    words = [int(t, 16) for t in data[1].split(', ')]
    rp, rq, fuel = map(int, meta[1].split(', '))
    assert 0 < 2 * rp <= rq
    assert (2 * rp == rq if n < 16 else 3 * (n + 6) * rp ** 2 >= 8 * rq ** 2)
    initial = [((-rq, -2 * rq, rp), False), ((0, 1, 0), True),
               ((1, 0, 0), True)]
    leaves = []
    target = 3 * n ** 2 - 3 * n + 1 - (9 * n ** 2 + 4 * n - 17) // 4

    def walk(index, depth, context):
        assert depth < fuel
        tag, payload = words[index] & 3, words[index] >> 2
        if tag < 2:
            if tag == 0:
                ap, an, bp, bn, cp, cn = fields(payload, 6, 16)
                form = ap - an, bp - bn, cp - cn
            else:
                form = 1, -1, 0
            opposite = tuple(-coeff for coeff in form)
            right = walk(index + 1, depth + 1, [(form, True)] + context)
            return walk(right, depth + 1, [(opposite, tag == 1)] + context)
        leaves.append((tag, [entry[0] for entry in context[:-3]]))
        if tag == 2:
            choices = fields(payload, 6, 12)
            gain = 0
            for k, (level, count) in enumerate(zip(choices[::2], choices[1::2])):
                if count:
                    assert count <= level // 2 + 1
                    prove(context, row_form(n, k, level, count),
                          words[index + 1 + k])
                    gain += triangle_gain(level, count)
            assert gain >= target
            return index + 4
        assert n >= 6 and n % 2 == 0
        c = (n - 4) // 2
        prove(context, (-3 * c - 8, 3 * c + 5, 1), words[index + 1])
        prove(context, (-3 * c - 5, -6 * c - 13, 1), words[index + 2])
        return index + 3

    assert walk(0, 0, initial) == len(words)
    return (rp, rq), leaves
