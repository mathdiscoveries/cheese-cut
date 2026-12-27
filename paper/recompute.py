#!/usr/bin/env python3
"""Independent numerical corroboration for cheese-cut draft7 (100% pure-kernel Lean 4).

Every printed (normal, height, count) example is parsed out of the manuscript
and recounted cube by cube, the Section 1 Python box is executed verbatim, all
28 Farkas-BSP trees (1,299 leaves) are decoded and verified from
SmallNAndDim.lean, selected rational constants and the Table 2 / Table 3
subinterval margins of Appendix A (n >= 33) are checked in exact Fraction
arithmetic (the table parameters are inputs), and the 202-declaration Lean axiom log (Verify.lean / axioms.out)
is audited for standard axioms only.
"""

# Standard Library
import argparse
from collections import Counter
from fractions import Fraction
from itertools import product
from pathlib import Path
import re

# First Party
from certificate import LEAN, ROOT, verify_tree

PAPER = Path(__file__).resolve().parent
LEAN_DIR = ROOT / 'lean' / 'CheeseCutM'
TEX = PAPER / 'hughes-cheese-cut-draft7.tex'
STANDARD_AXIOMS = frozenset({'propext', 'Classical.choice', 'Quot.sound'})


def cells(n, weights, height2):
    width = sum(weights)
    return {cell for cell in product(range(n), repeat=len(weights))
            if 0 < height2 - 2 * sum(a * b for a, b in zip(weights, cell)) < 2 * width}


NUM = r'(\d+(?:\.\d+)?|\d+/\d+)'
INT = r'(\d+)'
STATED = [
    ('Sec. 1 witness',
     r'At \$n = ' + INT + r'\$, the integral normal \$\(' + INT + ','
     + INT + ',' + INT + r'\)\$ at half-integer height \$' + NUM
     + r'\$ cuts exactly \$' + INT + r'\$',
     lambda g: [(g[0], g[1:4], g[4], g[5])]),
    ('Fig. 1 caption',
     r'section of \$\[0,' + INT + r'\]\^3\$ by \$' + INT + r'x \+ '
     + INT + r'y \+ ' + INT + r'z = ' + NUM + r'\$.*?all \$' + INT
     + r'\$ polygonal',
     lambda g: [(g[0], g[1:4], g[4], g[5])]),
    ('Sec. 6 4D example',
     r'at \$n = ' + INT + r'\$, the preferred tilt direction reverses'
     r'.*?whereas \$\(' + INT + ',' + INT + ',' + INT + ',' + INT
     + r'\)\\cdot x = ' + NUM + r'\$ cuts \$' + INT + r'\$',
     lambda g: [(g[0], g[1:5], g[5], g[6])]),
    ('Sec. 3 n = 2 (attained, central)',
     r'at \$n = ' + INT + r'\$, \$C\(\d+\) = ' + INT
     + r'\$ is attained by \$x \+ y \+ z = ' + NUM
     + r'\$ \(whereas the unperturbed central plane \$x \+ y \+ z = '
     + NUM + r'\$ passes through \$\(1,1,1\)\$ and meets only \$' + INT
     + r'\$',
     lambda g: [(g[0], ('1', '1', '1'), g[2], g[1]),
                (g[0], ('1', '1', '1'), g[3], g[4])]),
]
OPENING = (r'body diagonal \$\(1,1,1\)\$ cuts \$(\d+)\$ open cubes at '
           r'\$n = (\d+)\$\. Tilting its normal slightly to '
           r'\$\((\d+),(\d+),(\d+)\)\$ preserves all \$(\d+)\$ cubes and '
           r'picks up \$(\d+)\$ additional cubes, reaching \$(\d+)\$')


def stated_cuts(tex):
    """Return every printed (n, normal, height, count, where) cut example."""
    out = []
    for where, pattern, parse in STATED:
        for m in re.finditer(pattern, tex, flags=re.DOTALL):
            for n, normal, height, count in parse(m.groups()):
                out.append((int(n), tuple(map(int, normal)),
                            Fraction(height), int(count), where))
    return out


def check_stated_cuts(tex_path=TEX):
    """Recount the cubes of every printed (normal, height, count) example."""
    tex = Path(tex_path).read_text(encoding='utf-8')
    claims = stated_cuts(tex)
    assert len(claims) >= 5, f'expected >= 5 cut examples, got {len(claims)}'
    wrong = []
    for n, normal, height, count, where in claims:
        got = len(cells(n, normal, 2 * height))
        if got != count:
            wrong.append(f'{where}: n={n} normal={normal} height={height} '
                         f'prints {count}, recount {got}')
    assert not wrong, ('Printed cut examples disagree with a cube-by-cube '
                       'recount:\n  ' + '\n  '.join(wrong))
    n, normal, height, count, _ = claims[0]
    slabs = [cells(n, (1, 1, 1), k) for k in range(1, 6 * n)]
    tilt = cells(n, normal, 2 * height)
    best = max(map(len, slabs))
    inside = [s for s in slabs if len(s) == best and s <= tilt]
    assert inside, 'no best diagonal plane lies inside the tilted plane'
    diag = inside[0]
    m = re.search(OPENING, tex)
    assert m, 'Sec. 1 opening sentence not found'
    d1, nn, a, b, c, d2, gain, total = map(int, m.groups())
    assert (nn, (a, b, c), total) == (n, normal, count)
    assert d1 == d2 == len(diag) and gain == len(tilt - diag)
    print(f'{len(claims)} printed (normal, height, count) examples '
          f'recounted cube by cube; n={n}: best diagonal plane {len(diag)} '
          f'cubes, all inside the ({",".join(map(str, normal))}) plane at '
          f'height {height}, +{gain} = {count}.')


def check_witnesses():
    tex = TEX.read_text(encoding='utf-8')
    matches = re.findall(r'\\begin\{Verbatim\}(?:\[[^\]]*\])?\n(.*?)\\end\{Verbatim\}',
                         tex, flags=re.DOTALL)
    assert len(matches) == 1, f'Expected 1 Verbatim Python box, got {len(matches)}'
    box = matches[0]
    assert 5 <= len(box.splitlines()) <= 10
    exec(compile(box, str(TEX), 'exec'), {})
    print('Section 1 witness ran verbatim: 230 open cubes.')

    for n in range(3, 22):
        h, s = n - 1, (3 * n - 4) // 2
        tilted = cells(n, (h, h, n), 2 * h * (s + 3) + 1)
        diagonal = cells(n, (1, 1, 1), 2 * s + 5)
        extra = {z for z in product(range(n), repeat=3)
                 if (sum(z) == s - 1 and z[-1] == h) or (sum(z) == s + 3 and z[-1] == 0)}
        assert diagonal.isdisjoint(extra) and diagonal | extra == tilted
        assert len(extra) == n - 3
        assert len(tilted) == (9 * n * n + 4 * n - 17) // 4
        if n == 6:
            assert [sum(z[-1] == k for z in tilted) for k in range(6)] == [10, 12, 15, 16, 15, 14]
        if n == 10:
            assert len(diagonal) == 223 and len(tilted) == 230
            assert (9 * n * n + 6 * n - 20) // 4 == 235
    print('Tilt, diagonal, and end strips verified for n=3..21 (n=6: 82, n=10: 223/230/235).')

    assert len(cells(1, (1, 0, 0), 1)) == 1
    assert len(cells(2, (1, 1, 1), 7)) == 7
    assert len(cells(2, (1, 1, 1), 6)) == 6
    for n in range(1, 12):
        assert len(cells(n, (1, 1), 2 * n - 1)) == 2 * n - 1
    for weights, expected in [((1, 1, 1, 1), 61), ((2, 2, 2, 3), 62), ((1, 2, 2, 2), 63)]:
        counts = [len(cells(3, weights, t)) for t in range(1, 6 * sum(weights), 2)]
        assert max(counts) == expected
    assert len(cells(3, (1, 2, 2, 2), 21)) == 63
    print('Boundary cases (m(1)=1, m(2)=7, central=6), 2D 2n-1, and 4D counts 61, 62, 63 verified.')

    rows = [[sum(2 * (s - b) + 3 * b < c for b in range(s + 1)) for s in range(6)]
            for c in (Fraction(19, 2), Fraction(9, 2))]
    assert rows == [[1, 2, 3, 4, 2, 0], [1, 2, 1, 0, 0, 0]]
    assert sum(map(sum, rows)) == 16
    assert sum(min(a + 1, 6 - a) for a in range(6)) == 12
    print('Opposite-row example (S=5): 16 lattice points counted, 12 guaranteed.')


def check_companion_2d(top=40):
    """Recount Section 6(i)'s two lines: the Lean witness and the diagonal."""
    for n in range(1, top + 1):
        diagonal = len(cells(n, (1, 1), 2 * n - 1))
        if n == 1:
            lean = len(cells(1, (1, 0), 1))
        else:
            lean = len(cells(n, (n - 1, n), 2 * (n - 1) * n + 1))
        assert diagonal == lean == 2 * n - 1, (n, diagonal, lean)
    print(f'Sec. 6(i): the diagonal x+y=n-1/2 and the Lean witness line cut '
          f'2n-1 squares for every n = 1..{top}.')


def _min_column(tex, label):
    """Last cell of every data row of the table carrying ``label``."""
    body = tex[tex.index(f'\\label{{{label}}}'):]
    body = body[:body.index('\\hcsbottomrule')]
    body = body[body.index('\\midrule'):]
    out = []
    for line in body.splitlines():
        line = line.strip()
        if line.endswith('\\\\'):
            out.append(line[:-2].rsplit('&', 1)[1].strip())
    return out


def check_maxlean_constants():
    """Exact rational checks of Appendix A constants for n >= 33."""
    n = 33
    r_sq = Fraction(8, 27 * (n + 6))
    r_hi = Fraction(872, 10000)
    assert r_sq < r_hi ** 2
    sr_lo = Fraction(57445, 10000)
    assert sr_lo ** 2 <= n
    assert 9 * n * n * r_sq < (Fraction(1633, 1000) ** 2) * n
    assert Fraction(2, 3) + 2 * r_hi <= Fraction(8411, 10000)
    assert Fraction(2, 3) + r_hi / 2 <= Fraction(7103, 10000)
    assert Fraction(5794, 10000) <= Fraction(2, 3) - r_hi
    assert 3 * r_hi <= Fraction(2616, 10000)
    assert 2 * r_hi <= Fraction(1744, 10000)

    # Case II-1 rho lower bounds
    assert Fraction(27, 8) + Fraction(27, 16) * Fraction(1744, 10000) + Fraction(2915, 1000) * Fraction(1744, 10000) ** 2 <= Fraction(376, 100)
    assert Fraction(376, 100) * Fraction(4, 3) * Fraction(446, 1000) ** 2 <= 1
    assert (Fraction(27, 8) + Fraction(2915, 1000) * Fraction(2616, 10000) ** 2) * Fraction(4, 3) * Fraction(457, 1000) ** 2 <= 1

    # Case II-2 two-step bootstrap: d < 0.1065 -> s1 <= 0.7377 -> d < 0.100
    assert Fraction(2675, 1000) <= Fraction(9, 4) / Fraction(8411, 10000)
    assert Fraction(1, 1) < Fraction(2675, 1000) * n * Fraction(1065, 10000) ** 2
    s1_step1 = Fraction(2, 3) + Fraction(2, 3) * Fraction(1065, 10000)
    assert s1_step1 <= Fraction(7377, 10000)
    assert Fraction(3050, 1000) <= Fraction(9, 4) / Fraction(7377, 10000)
    assert Fraction(1, 1) < Fraction(3050, 1000) * n * Fraction(1, 10) ** 2
    s1_sharp = Fraction(2, 3) + Fraction(2, 3) * Fraction(1, 10)
    s2_sharp = Fraction(2, 3) + Fraction(1, 3) * Fraction(1, 10)
    s3_sharp = Fraction(2, 3) - Fraction(2, 3) * Fraction(1, 10)
    assert s1_sharp <= Fraction(7334, 10000)
    assert s2_sharp <= Fraction(7001, 10000)
    assert Fraction(6, 10) <= s3_sharp
    assert Fraction(3067, 1000) <= Fraction(9, 4) / Fraction(7334, 10000)
    assert Fraction(9, 4) / Fraction(6, 10) <= Fraction(3751, 1000)
    assert Fraction(27, 8) + Fraction(2915, 1000) * Fraction(1, 10) ** 2 <= Fraction(3405, 1000)
    assert Fraction(2777, 1000) <= Fraction(3375, 1000) - Fraction(675, 100) * Fraction(1, 10) + Fraction(771, 100) * Fraction(1, 10) ** 2

    # Case II-2 coefficients: sqrt(H) <= 1.15471 (H <= 4/3) gives 12.707,
    # which the coarser 1.1548 would not.
    assert Fraction(4, 3) <= Fraction(115471, 100000) ** 2
    assert 4 * Fraction(7334, 10000) * Fraction(3751, 1000) * Fraction(115471, 100000) < Fraction(12707, 1000)
    assert 4 * Fraction(7334, 10000) * Fraction(3751, 1000) * Fraction(11548, 10000) > Fraction(12707, 1000)
    assert Fraction(53, 10) * Fraction(3751, 1000) <= Fraction(19881, 1000)

    # Exact rational checks of every Table 2 (Case II-1) and Table 3 (Case
    # II-2) margin at sr >= 5.7445. Each printed "Min" cell is a certified
    # lower bound: it must not exceed the exact value and must be its floor
    # to two decimals, and the cells are read back from the manuscript.
    s0 = sr_lo
    F = Fraction

    def _check_quad(A, B, C):
        assert A >= 0 and B <= 2 * A * s0
        val = A * s0 ** 2 - B * s0 - C
        assert val > 1, f'quad margin failed: {float(val)}'
        return val

    def _check_conv(ta, tb, B1, Bm1, M):
        assert B1 >= 0 and ta > 0
        assert B1 * ta + Bm1 / ta <= M and B1 * tb + Bm1 / tb <= M

    def _check_mono(ts, A0, q, B1, B0, Bm1, C):
        assert B1 <= 2 * q * ts * s0
        return _check_quad(A0 + q * ts ** 2, B1 * ts + B0 + Bm1 / ts, C)

    def _check_sq(ts, A0, q, B1, B0, Bm1, C):
        return _check_quad(A0, B0 + Bm1 / ts, C + B1 ** 2 / (4 * q))

    sums = ('0', 'a', 'b', 'ab')
    t2_rows = []  # (printed min, printed argmin sum, {sum: exact value})
    t3_rows = []  # (printed mins per cell, exact values per cell)

    def _t2(printed, arg, vals):
        t2_rows.append((printed, arg, dict(zip(sums, vals))))

    # phi >= 0, k* = 1
    q_p = F('3.375') / F('3.76')
    vals = [_check_quad(q_p, F('-0.583') * F('0.446'), F('-2'))]
    for A0, B1, Bm1, M, C in [
        (F('0.44'), F('2.537'), F('2.2162'), F('6.101'), F('2.44')),
        (F('2.24'), F('16.745'), F('1.327'), F('11.213'), F('10')),
        (F('2.68'), F('19.865'), F('3.5432'), F('17.118'), F('14.44')),
    ]:
        _check_conv(F('0.446'), F('0.516'), B1, Bm1, M)
        vals.append(_check_quad(A0 + q_p, M, C))
    _t2('5.28', 'ab', vals)
    vals = [_check_mono(F('0.516'), A0, F('3.375'), B1, F('0'), Bm1, C)
            for A0, B1, Bm1, C in [
                (F('0'), F('-0.583'), F('0'), F('-2')),
                (F('0.44'), F('2.537'), F('2.2162'), F('2.44')),
                (F('2.24'), F('16.745'), F('1.327'), F('10')),
                (F('2.68'), F('19.865'), F('3.5432'), F('14.44')),
            ]]
    _t2('5.32', 'ab', vals)

    # phi >= 0, k* = 3
    vals = [_check_quad(q_p, F('1.726') * F('0.516'), F('-2'))]
    for A0, B1, Bm1, M, C in [
        (F('0.5'), F('4.726'), F('2.131'), F('6.886'), F('2.5')),
        (F('2'), F('15.534'), F('1.334'), F('10.601'), F('10')),
        (F('2.5'), F('18.534'), F('3.465'), F('16.28'), F('14.5')),
    ]:
        _check_conv(F('0.446'), F('0.516'), B1, Bm1, M)
        vals.append(_check_quad(A0 + q_p, M, C))
    _t2('4.06', 'a', vals)
    vals = [_check_mono(F('0.516'), A0, F('3.375'), B1, F('0'), Bm1, C)
            for A0, B1, Bm1, C in [
                (F('0'), F('1.726'), F('0'), F('-2')),
                (F('0.5'), F('4.726'), F('2.131'), F('2.5')),
                (F('2'), F('15.534'), F('1.334'), F('10')),
                (F('2.5'), F('18.534'), F('3.465'), F('14.5')),
            ]]
    _t2('4.13', 'ab', vals)

    # phi < 0, k* = 1
    q_m = F('2.805') / F('3.402')
    vals = [_check_quad(q_m, F('1.908') * F('0.543'), F('-2'))]
    for A0, B1, Bm1, M, C in [
        (F('0.44'), F('4.268'), F('2.080'), F('6.503'), F('2.44')),
        (F('2.24'), F('16.928'), F('1.4804'), F('11.920'), F('10')),
        (F('2.68'), F('19.288'), F('3.5604'), F('17.032'), F('14.44')),
    ]:
        _check_conv(F('0.457'), F('0.543'), B1, Bm1, M)
        vals.append(_check_quad(A0 + q_m, M, C))
    _t2('1.93', 'a', vals)
    _t2('1.99', 'ab', [
        _check_mono(F('0.543'), F('0'), F('2.709'), F('1.908'), F('0'), F('0'), F('-2')),
        _check_mono(F('0.543'), F('0.44'), F('2.709'), F('4.268'), F('0'), F('2.080'), F('2.44')),
        _check_sq(F('0.543'), F('2.24'), F('2.709'), F('16.928'), F('0'), F('1.4804'), F('10')),
        _check_sq(F('0.543'), F('2.68'), F('2.709'), F('19.288'), F('0'), F('3.5604'), F('14.44')),
    ])
    _t2('3.32', 'ab', [
        _check_mono(F('0.65'), F('0'), F('2.372'), F('1.908'), F('0'), F('0'), F('-2')),
        _check_mono(F('0.65'), F('0.44'), F('2.372'), F('4.268'), F('0'), F('2.080'), F('2.44')),
        _check_mono(F('0.65'), F('2.24'), F('2.372'), F('16.928'), F('0'), F('1.4804'), F('10')),
        _check_sq(F('0.65'), F('2.68'), F('2.372'), F('19.288'), F('0'), F('3.5604'), F('14.44')),
    ])
    vals = [_check_mono(F('1.089'), A0, F('2.136'), B1, B0, Bm1, C)
            for A0, B1, B0, Bm1, C in [
                (F('0'), F('1.908'), F('0'), F('0'), F('-2')),
                (F('0.44'), F('4.268'), F('0'), F('2.080'), F('2.44')),
                (F('2.24'), F('6.572'), F('11.276'), F('1.4804'), F('10')),
                (F('2.68'), F('8.932'), F('11.276'), F('3.5604'), F('14.44')),
            ]]
    _t2('18.15', 'ab', vals)

    # phi < 0, k* = 3
    vals = [_check_quad(q_m, F('3.919') * F('0.543'), F('-2'))]
    for A0, B1, Bm1, M, C in [
        (F('0.54'), F('6.349'), F('1.947'), F('7.163'), F('2.54')),
        (F('1.84'), F('14.275'), F('1.440'), F('10.405'), F('10')),
        (F('2.38'), F('16.705'), F('3.387'), F('15.310'), F('14.54')),
    ]:
        _check_conv(F('0.457'), F('0.543'), B1, Bm1, M)
        vals.append(_check_quad(A0 + q_m, M, C))
    _t2('1.34', 'a', vals)
    for (ts, q), printed in [((F('0.543'), F('2.709')), ('1.23', 'a')),
                             ((F('0.65'), F('2.372')), ('4.76', 'ab'))]:
        vals = [_check_mono(ts, A0, q, B1, F('0'), Bm1, C)
                for A0, B1, Bm1, C in [
                    (F('0'), F('3.919'), F('0'), F('-2')),
                    (F('0.54'), F('6.349'), F('1.947'), F('2.54')),
                    (F('1.84'), F('14.275'), F('1.440'), F('10')),
                    (F('2.38'), F('16.705'), F('3.387'), F('14.54')),
                ]]
        _t2(*printed, vals)
    vals = [_check_mono(F('1.089'), A0, F('2.136'), B1, B0, Bm1, C)
            for A0, B1, B0, Bm1, C in [
                (F('0'), F('2.520'), F('1.523'), F('0'), F('-2')),
                (F('0.54'), F('4.950'), F('1.523'), F('1.947'), F('2.54')),
                (F('1.84'), F('2.520'), F('12.799'), F('1.440'), F('10')),
                (F('2.38'), F('4.950'), F('12.799'), F('3.387'), F('14.54')),
            ]]
    _t2('25.23', 'ab', vals)

    # Table 3: Case II-2 (3 branches); one row per table line, one cell per
    # printed minimum (Regime A rows print the minimum over subintervals).
    t3_rows.append((('21.63', '8.80'), [[
        _check_quad(F('2'), F('19.881') * F('0.35') ** 3 + F('12.707') * F('0.35'), F('13') + F('7.502') * F('0.35') ** 2)
    ], [
        _check_quad(F('2') + F('2.777') * F('0.35') ** 2, F('19.881') * F('0.5164') ** 3 + F('12.707') * F('0.5164'), F('13') + F('7.502') * F('0.5164') ** 2)
    ]]))
    t3_rows.append((('20.35',), [[
        _check_quad(F('2') + F('2.777') * F('0.5164') ** 2, F('5.3') * F('0.5712') + F('4') * F('0.7334') * F('1.1548') / F('0.5164'), F('15'))
    ]]))
    _check_conv(F('0.447'), F('0.517'), F('15.168'), F('2.8004'), F('13.260'))
    b1 = _check_quad(F('2') + F('3.375') / F('3.751'), F('13.260'), F('15'))
    t3_rows.append((('4.51',), [[b1]]))
    t3_rows.append((('4.60',), [[
        _check_mono(F('0.517'), F('2'), F('3.375'), F('15.168'), F('0'), F('2.8004'), F('15'))
    ]]))
    t3_rows.append((('2.50',), [[
        _check_quad(F('2') + F('3.375') * ta ** 2, F('40.016') * tb ** 3 + F('15.005') * tb, F('13') + F('7.502') * tb ** 2)
        for ta, tb in [(F('0'), F('0.25')), (F('0.25'), F('0.36')), (F('0.36'), F('0.43')),
                       (F('0.43'), F('0.48')), (F('0.48'), F('0.50')), (F('0.50'), F('0.517'))]
    ]]))
    reg_a43 = [
        _check_quad(F('2') + F('4.5') * ta ** 2, F('53.355') * tb ** 3 + F('18.507') * tb, F('13') + F('10.003') * tb ** 2)
        for ta, tb in [(F('0'), F('0.22')), (F('0.22'), F('0.31')), (F('0.31'), F('0.37')),
                       (F('0.37'), F('0.415')), (F('0.415'), F('0.448'))]
    ]
    assert min(reg_a43) == reg_a43[-1]  # printed as attained on [.415,.448]
    t3_rows.append((('1.37',), [reg_a43]))
    t3_rows.append((('4.51',), [[b1]]))  # H_top: same as Regime B1

    c3 = F('5.001') * F('3.405')
    c1 = F('6') + F(8, 3) * F('3.405') * F('1.1548')
    t3_rows.append((('21.33', '8.33', '2.65'), [[
        _check_quad(F('2') + F('2.777') * sa ** 2, c3 * sb ** 3 + c1 * sb, F('13') + F('6.81') * sb ** 2)
    ] for sa, sb in [(F('0'), F('0.30')), (F('0.30'), F('0.45')), (F('0.45'), F('0.542'))]]))
    t3_rows.append((('9.18',), [[
        _check_quad(F('2') + F('2.777') * F('0.542') ** 2, F('11.001') * F('0.5712') + F(8, 3) * F('1.1548') / F('0.542'), F('15'))
    ]]))

    def _bind(printed, exact, where):
        # Printed lower bounds are floors: printed <= exact < printed + 0.01.
        low = F(printed)
        assert low <= exact < low + F(1, 100), (
            f'{where}: printed {printed} but exact {float(exact):.9f}')

    for i, (printed, arg, vals) in enumerate(t2_rows, 1):
        exact = min(vals.values())
        assert vals[arg] == exact, f'Table 2 row {i}: argmin is not S_{arg}'
        _bind(printed, exact, f'Table 2 row {i}')
    for i, (printed, cells_) in enumerate(t3_rows, 1):
        assert len(printed) == len(cells_)
        for p, cell in zip(printed, cells_):
            _bind(p, min(cell), f'Table 3 row {i}')

    # Prose margins quoted beside the tables (Appendix A).
    t2_margin = min(min(v.values()) for _, _, v in t2_rows) - 1
    t3_floor = min(min(min(c) for c in cells_) for _, cells_ in t3_rows)
    _bind('0.23', t2_margin, 'Table 2 prose margin')
    _bind('1.37', t3_floor, 'Table 3 prose floor')

    # The manuscript's Min columns must be exactly the cells bound above.
    tex = TEX.read_text(encoding='utf-8')
    names = {'0': '$S_0$', 'a': '$S_a$', 'b': '$S_b$', 'ab': '$S_{ab}$'}
    want_t2 = [f'${p}$ ({names[a]})' for p, a, _ in t2_rows]
    want_t3 = [r',\; '.join(p) for p, _ in t3_rows]
    got_t2 = _min_column(tex, 'tab:II1')
    got_t3 = _min_column(tex, 'tab:II2')
    assert got_t2 == want_t2, f'Table 2 Min column drift: {got_t2}'
    got_t3 = [re.sub(r' \(\$\[[^]]*\]\$\)$', '', c).strip('$') for c in got_t3]
    assert got_t3 == want_t3, f'Table 3 Min column drift: {got_t3}'
    assert 'with margin at least $0.23$' in tex
    assert r'(all $\ge 1.37 > 1$)' in tex

    print('Selected Appendix A rational constants and all Table 2 / Table 3 margins verified for n >= 33 (r < 0.0872, d < 0.100 bootstrap); '
          f'{len(t2_rows)} + {sum(len(p) for p, _ in t3_rows)} printed minima bound as two-decimal floors of the exact values.')


def check_farkas_and_lean():
    source = LEAN.read_text(encoding='utf-8')
    totals = Counter()
    for n in range(5, 33):
        _, leaves = verify_tree(source, n)
        totals['small' if n < 16 else 'large'] += len(leaves)
        if n == 10:
            assert Counter(tag for tag, _ in leaves) == {2: 20, 3: 1}
    assert totals == {'small': 235, 'large': 1064}
    print('28 Farkas-BSP trees verified: 1,299 leaves (235 for n=5..15 + 1,064 for n=16..32; n=10 uses 20+1).')

    verify_file = next(
        (p for p in (LEAN_DIR / 'Verify.lean', LEAN_DIR / 'VerifyDraft6.lean')
         if p.is_file()),
        LEAN_DIR / 'Verify.lean',
    )
    axioms_file = next(
        (p for p in (LEAN_DIR / 'axioms.out', LEAN_DIR / 'axioms-draft6.out')
         if p.is_file()),
        LEAN_DIR / 'axioms.out',
    )
    assert verify_file.is_file(), f'missing {verify_file}'
    assert axioms_file.is_file(), f'missing {axioms_file}'
    requested = re.findall(r'^#print axioms (\S+)', verify_file.read_text(encoding='utf-8'), re.M)
    assert len(requested) == 202, f'expected 202 decls in {verify_file.name}, got {len(requested)}'
    raw = axioms_file.read_text(encoding='utf-8')
    joined = re.sub(r'\n[ \t]+', ' ', raw)
    found = {}
    for line in joined.splitlines():
        m = re.match(r"^'([^']+)' depends on axioms: \[([^\]]*)\]", line)
        if m:
            ax = {a.strip() for a in m.group(2).split(',') if a.strip()}
            assert ax <= STANDARD_AXIOMS, f'non-standard axiom in {m.group(1)}: {ax - STANDARD_AXIOMS}'
            found[m.group(1)] = ax
        elif 'does not depend on any axioms' in line:
            m2 = re.match(r"^'([^']+)' does not depend on any axioms", line)
            if m2:
                found[m2.group(1)] = set()
    assert set(found) == set(requested), (
        f'axiom log mismatch: missing={set(requested)-set(found)}, extra={set(found)-set(requested)}'
    )
    print(f'202-declaration pure-kernel Lean 4 axiom audit ({verify_file.name} / {axioms_file.name}) passed (standard axioms only).')


if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('Run with Python assertions enabled.')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('-t', '--tex', type=Path, default=None,
                        help='only recount the printed cut examples of this .tex, then exit')
    args = parser.parse_args()
    if args.tex:
        check_stated_cuts(args.tex)
        raise SystemExit(0)
    check_stated_cuts()
    check_witnesses()
    check_companion_2d()
    check_maxlean_constants()
    check_farkas_and_lean()
