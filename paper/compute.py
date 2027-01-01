"""Exact checks and table entries for the paper on slowest word automata.

Except for the finite computation in Proposition prop:three (the first example),
the written proofs do not use this script. The formal Lean proof does not use
it at all: it checks Z_5 = 0 by a computation of its own, proves T_W(5,3) > 4
with powers of one matrix, and does not state the degrees of Z_0 to Z_4.
The script computes the first example, writes the entries of the table to
numbers.json, and tests the statements on finite samples:
1. the values tau_p(r,n) and the bounds on the growth constant;
2. the degree of the noncommutative polynomial of a word after t steps, for
   random words, against the universal bound and the criterion;
3. all configurations in small matrix groups, for a list of words;
4. the inequalities between powers of the growth constant.
"""

# Standard Library
import contextlib
import io
import itertools
import math
import random

# First Party
from ouropen_emit import Emitter


# --- box begin ---
def tau(p, n, r):
    e = 1 if p == 2 else 0
    m, D = n + e, [1] * (n + e)
    while D[-1] <= r:
        u = len(D)
        D.append(min(D[u - i] + D[u - m + i]
                     for i in range(1, m // 2 + 1)))
    return len(D) - 1 - e


def full(p, W):  # W lists pairs (index, sign)
    s = sum(e for i, e in W)
    c = sum(e * i for i, e in W)
    A = sum(e * f * (j - i) for k, (i, e) in enumerate(W)
            for j, f in W[k + 1:])
    if p == 2:
        return s % 4 == 2 and c % 2 == 1
    return s % p == 0 and c * A % p != 0


def box():
    print([tau(2, 2, r) for r in range(1, 9)], tau(3, 3, 5))
    print(full(2, [(0, 1), (1, 1)]), full(2, [(0, -1), (1, 1)]))
# --- box end ---


def sums(W):
    s = sum(e for _, e in W)
    c = sum(i * e for i, e in W)
    a = sum(W[g][1] * W[h][1] * (W[h][0] - W[g][0])
            for g in range(len(W)) for h in range(g + 1, len(W)))
    return s, c, a


def power(a, b):
    """The word y_0^a y_1^b."""
    return ([(0, 1 if a > 0 else -1)] * abs(a)
            + [(1, 1 if b > 0 else -1)] * abs(b))


def recurrence(m, size):
    d = [1] * m
    for u in range(m, size):
        d.append(min(d[u - i] + d[u - m + i] for i in range(1, m // 2 + 1)))
    return d


def growth_root(m):
    lo, hi = 1.0, 2.0
    for _ in range(200):
        x = (lo + hi) / 2
        if x**((m + 1) // 2) < x + 1:
            lo = x
        else:
            hi = x
    return lo


class Algebra:
    """Noncommutative polynomials in n letters over F_p up to degree top.

    A polynomial is a list of its homogeneous parts. The part of degree d is
    the list of the coefficients of the n**d words, or None if it is zero.
    """

    def __init__(self, p, n, top):
        self.p, self.n, self.top = p, n, top
        self.moves = {}

    def one(self):
        return [[1]] + [None] * self.top

    def clean(self, part):
        part = [x % self.p for x in part]
        return part if any(part) else None

    def mul(self, a, b):
        out = []
        for d in range(self.top + 1):
            total = None
            for i in range(d + 1):
                x, y = a[i], b[d - i]
                if x is None or y is None:
                    continue
                size = len(y)
                total = total or [0] * self.n**d
                for u, v in enumerate(x):
                    if v:
                        at = u * size
                        total[at:at + size] = [
                            g + v * w for g, w in zip(total[at:at + size], y)]
            out.append(self.clean(total) if total else None)
        return out

    def inverse(self, a):
        z = [None] + [x and [-c % self.p for c in x] for x in a[1:]]
        r = self.one()
        for _ in range(self.top):
            r = self.mul(r, z)
            r[0] = [1]
        return r

    def shift(self, a, j):
        """Add j to the index of every letter."""
        j %= self.n
        out = [a[0]]
        for d in range(1, self.top + 1):
            if (d, j) not in self.moves:
                old = [0]
                for _ in range(d):
                    old = [u * self.n + (x - j) % self.n
                           for u in old for x in range(self.n)]
                self.moves[d, j] = old
            out.append(a[d] and [a[d][u] for u in self.moves[d, j]])
        return out

    def step(self, g, W):
        back = self.inverse(g) if any(e < 0 for _, e in W) else None
        r = self.one()
        for i, e in W:
            r = self.mul(r, self.shift(g if e > 0 else back, i))
        return r

    def degree(self, g):
        """Least degree of a term of g - 1, or top + 1 if there is none."""
        return next((d for d in range(1, self.top + 1) if g[d]),
                    self.top + 1)


def degrees(p, n, top, W):
    """Degrees of the polynomials of W after 0, 1, 2, ... steps."""
    alg = Algebra(p, n, top)
    g = alg.one()
    g[1] = [1] + [0] * (n - 1)
    out = [alg.degree(g)]
    while out[-1] <= top:
        g = alg.step(g, W)
        out.append(alg.degree(g))
    return out


def time_of(degs, r):
    return next(t for t, d in enumerate(degs) if d > r)


def check_words(e):
    """Bound, criterion and characteristic-two bounds for sampled words."""
    rng = random.Random(20261230)
    grid = [(2, 2, 8, 60), (2, 4, 5, 60), (2, 8, 3, 30), (3, 3, 6, 60),
            (3, 9, 3, 12), (5, 5, 4, 40), (7, 7, 3, 20)]
    hits = {True: 0, False: 0}
    good = True
    for p, n, top, count in grid:
        r0 = 3 if p == 2 else 2
        for _ in range(count):
            while True:
                W = [(rng.randrange(5), rng.choice((1, -1)))
                     for _ in range(rng.randrange(0, 9))]
                if sums(W)[0] % p == 0:
                    break
            s, c, _ = sums(W)
            degs = degrees(p, n, top, W)
            times = [time_of(degs, r) for r in range(1, top + 1)]
            bound = [tau(p, n, r) for r in range(1, top + 1)]
            good &= all(a <= b for a, b in zip(times, bound))
            if p == n == 3 and s % 9:
                continue
            f = full(p, W)
            good &= (times == bound) == f
            good &= (times[r0 - 1] == bound[r0 - 1]) == f
            if p == 2 and s % 4 == 0:
                for r, t in enumerate(times, 1):
                    good &= t <= n + n / 2 * math.log2(r) + 1e-9
                    if c % 2:
                        good &= t >= n // 2 * r.bit_length()
            hits[f] += 1
    e.check('word_sample', good, f'{hits[True]} full, {hits[False]} not full')
    e.emit('sample_full', hits[True], note='sampled full words')
    e.emit('sample_other', hits[False], note='sampled words not full')


def group(p, d):
    """Multiplication table and inverses of the group of d-by-d matrices."""
    def mul(x, y):
        return tuple(sum(x[i * d + k] * y[k * d + j] for k in range(d)) % p
                     for i in range(d) for j in range(d))
    one = tuple(int(i == j) for i in range(d) for j in range(d))
    gens = []
    for a in range(d - 1):
        g = list(one)
        g[a * d + a + 1] = 1
        gens.append(tuple(g))
    elems, index = [one], {one: 0}
    for x in elems:
        for g in gens:
            y = mul(x, g)
            if y not in index:
                index[y] = len(elems)
                elems.append(y)
    table = [[index[mul(x, y)] for y in elems] for x in elems]
    return table, [row.index(0) for row in table]


def all_starts(table, inv, n, W, limit=40):
    """Return the first erasure time below limit, or None if none is found."""
    alive = set(itertools.product(range(len(table)), repeat=n))
    for t in range(limit):
        if alive == {(0,) * n}:
            return t
        images = set()
        for x in alive:
            back = [inv[a] for a in x]
            y = [0] * n
            for i, e in W:
                z = x if e > 0 else back
                y = [table[y[j]][z[(j + i) % n]] for j in range(n)]
            images.add(tuple(y))
        if images == alive:
            return None
        alive = images
    return None


def check_groups(e):
    """Whole matrix groups against the polynomial degrees."""
    words = [power(1, 1), power(-1, 1), power(1, 2), power(2, 1),
             power(1, 3), power(2, -2), power(2, 3),
             [(0, -1), (0, -1), (1, 1), (0, 1)], []]
    cases, good = 0, True
    for p, d, n in [(2, 2, 2), (2, 3, 2), (2, 4, 2), (2, 2, 4), (2, 3, 4),
                    (2, 2, 8), (3, 2, 3), (3, 3, 3), (5, 2, 5)]:
        table, inv = group(p, d)
        for W in words:
            t = all_starts(table, inv, n, W)
            if sums(W)[0] % p:
                good &= t is None
            else:
                good &= t == time_of(degrees(p, n, d - 1, W), d - 1)
                good &= t <= tau(p, n, d - 1)
            cases += 1
    e.check('whole_groups', good, f'{cases} cases')
    e.emit('group_cases', cases, note='pairs of a group with ring and a word')


def check_powers(e):
    """The inequalities between powers of the growth constant."""
    lists, good = 0, True
    for p, n in [(2, 2), (2, 4), (2, 8), (3, 3), (5, 5), (7, 7), (3, 9)]:
        lam = growth_root(n + (p == 2))
        for size in range(2, 6):
            for a in itertools.combinations_with_replacement(range(n), size):
                total, value = sum(a), sum(lam**x for x in a)
                for j in range(n):
                    if p == 2:
                        used = total >= j and (size >= 3 or j <= n - 2)
                    elif size == 2:
                        used = total > j and (j, total) != (n - 1, n)
                    else:
                        used = total >= j + (size == 3 and n < 5)
                    if used:
                        good &= value > lam**(j + 1) * (1 + 1e-9)
                        lists += 1
    for n in range(3, 400, 2):
        lam = growth_root(n)
        good &= lam**n < 3**1.5 and (n < 5 or lam**(2 * n + 1) < 27)
    for m in range(3, 400, 2):
        half = (m - 1) // 2
        good &= half < math.log(2) / math.log(growth_root(m)) < half + 1
    e.check('power_inequalities', good, f'{lists} lists')


def table(e):
    """Hitting times of the recurrence and growth constants."""
    rows, good = [], True
    for p, n in [(2, 2), (2, 4), (2, 8), (3, 3), (3, 9), (5, 5), (7, 7)]:
        m = n + (p == 2)
        lam = growth_root(m)
        vals = [tau(p, n, r) for r in (1, 2, 3, 10, 100, 1000)]
        seq = recurrence(m, 14 * m + 200)
        shift = m - n
        for r in range(1, 60):
            t = tau(p, n, r)
            good &= seq[t + shift] > r and (t == 0 or seq[t - 1 + shift] <= r)
        good &= vals[0] == n
        good &= p == 2 or 2 * vals[1] + 1 == 3 * n
        good &= p != 2 or vals[2] == (4 if n == 2 else 7 * n // 4)
        cells = ' & '.join(str(v) for v in vals)
        rows.append(f'{p} & {n} & {cells} & {lam:.4f} & '
                    f'{1 / math.log(lam):.3f} \\\\')
    factor = math.log(2) / math.log(growth_root(3))
    e.emit('factor_two', factor, fmt='.3f', note='rate factor for two sites')
    e.check('rate_factor', all(
        abs(growth_root(q + 1)**(q // 2) - 1 - 1 / growth_root(q + 1)) < 1e-9
        for q in (2, 4, 8, 16, 32)), 'growth constant to the power n/2')
    e.check('tau_values', good, 'values for r = 1, 2, 3 and definition')
    e.emit_table('tau_table', '\n'.join(rows))


def main():
    e = Emitter()
    out = io.StringIO()
    with contextlib.redirect_stdout(out):
        box()
    e.check('box_output', out.getvalue().split('\n')[:2]
            == ['[2, 3, 4, 4, 5, 5, 5, 6] 6', 'True False'], out.getvalue())
    table(e)
    first = degrees(3, 3, 5, power(1, 2))
    e.check('first_example', first == [1, 1, 1, 2, 3, 6]
            and tau(3, 3, 5) == 6 and sums(power(1, 2)) == (3, 2, 2),
            str(first))
    e.emit('coefficients', sum(3**d for d in range(1, 6)),
           note='words of length 1 to 5 in three letters')
    full_rule = time_of(degrees(2, 8, 3, power(1, 1)), 3)
    e.check('opening_example', full_rule == tau(2, 8, 3) == 14,
            'x_i x_(i+1), eight sites, 4-by-4 matrices')
    e.emit('ex_full', full_rule, note='steps of x_i x_(i+1)')
    e.emit('ex_other', time_of(degrees(2, 8, 3, power(-1, 1)), 3),
           note='steps of x_i^-1 x_(i+1)')
    second = degrees(2, 2, 3, power(-1, 1))
    e.check('second_example', time_of(second, 2) == time_of(second, 3) == 3
            and tau(2, 2, 2) == 3 and tau(2, 2, 3) == 4, str(second))
    check_words(e)
    check_groups(e)
    check_powers(e)
    e.save()


if __name__ == '__main__':
    main()
