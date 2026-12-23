"""Finite checks for the adaptive cutoffs in Erdős problem 468(i).

Run with Python 3.9 or later. Each match counts a target (B, r, P, j)
and an earlier integer m. All arithmetic is exact. The small test grid
exercises the identities and cannot certify asymptotic bounds.
The CRT test checks p away from BhkS directly. The window of width
64 tests the integer endpoints of the grouping step.
"""

from collections import Counter, defaultdict
from fractions import Fraction
from itertools import product
from math import floor, gcd, isqrt, lcm, prod


def check(condition, *witness):
    if not condition:
        raise AssertionError(witness)


def divisors(n):
    low = [i for i in range(1, isqrt(n) + 1) if n % i == 0]
    return low + [n // i for i in reversed(low) if i * i != n]


def reciprocal_sum(ds):
    return sum((Fraction(1, i) for i in ds), Fraction(0))


def targets(count):
    # Compute each prefix directly in the original convention, excluding 1.
    cuts = defaultdict(list)
    for B, r, P in product((12, 72, 144), (11, 17, 19), (29, 31, 41, 43)):
        n = B * r * P
        base, full = divisors(B), divisors(n)
        S = sum(base)
        for j in base:
            if j + 1 >= r or j + 1 not in base:
                continue
            raw = sum(i for i in full if 1 < i <= n // (j + 1))
            J = sum(B // i for i in base if i <= j)
            alpha = (S - J) * r + S
            check(raw + 1 == S * (r + 1) + alpha * P, B, r, P, j)
            harmonic = reciprocal_sum(range(1, j + 1))
            if harmonic != Fraction(J, B):
                check(raw + 1 != sum(full) - n * harmonic, n, j)
                count["reject full harmonic sum"] += 1
            cuts[raw].append((B, r, P, j, S, J, alpha))
            count["targets"] += 1
    return cuts


def audit_match(t, raw, m, last, count):
    B, r, P, j, S, J, alpha = t
    ds = divisors(m)
    primes = [p for p in ds if len(divisors(p)) == 2]
    q = primes[-1]
    b = m // q
    removed = [i for i in ds if i * last < m]
    a = removed[-1] if removed else 1
    Q = 1 << a.bit_length()
    w = reciprocal_sum(removed)
    check(Q // 2 <= a < Q and raw + 1 == sum(ds) - m * w, t, m)
    sigma = sum(divisors(b))
    if b % q == 0:
        check(raw + 1 != sigma * (q + 1) - m * w, t, m)
        count["reject repeated largest prime"] += 1
        return
    if Q >= q:
        count["excluded by Q >= q"] += 1
        count["nonintegral bw outside cutoff"] += (b * w).denominator != 1
        return

    bw = b * w
    E = lcm(*range(1, Q + 1))
    check(bw.denominator == (w * E).denominator == 1, t, m)
    if removed and a != len(removed):
        check(w != reciprocal_sum(range(1, a + 1)), t, m)
        count["reject full competitor harmonic sum"] += 1
    bw = int(bw)
    beta, delta = sigma - bw, sigma - S * (r + 1)
    g = gcd(alpha, beta)
    check(beta > 0 and alpha * P == beta * q + delta and delta % g == 0, t, m)
    check((bw - J * r) % g == 0 and gcd(g, r) == 1, t, m)
    h, k = alpha // g, (bw - J * r) // g
    A = S - J
    lam = Fraction(J, A)
    offset = k + lam * h
    c = h * J + k * A
    check(h * bw == c * r + k * S, t, m)
    check(0 < offset == (bw + lam * S) / g, t, m)
    count["gcd and offset identities"] += 1
    count["empty removal"] += (not removed)
    count["nontrivial gcd"] += g > 1
    if not removed:
        return

    # A finite analogue of grouping k by a bounded offset from -lambda h.
    start = floor(-lam * h)
    check((offset <= 64) == (start < k <= start + 64), t, m)
    count["offset at most 64 for nonempty cuts"] += offset <= 64
    count["competitor lcm fails to clear target"] += E * J % B != 0
    count["negative k with -k >= h"] += -k >= h
    count["positive k"] += k > 0
    if not k:
        return

    # Test auxiliary primes outside B, where divisibility of gk can fail.
    outside = [p for p in primes if Q < p < q and (B * h * k * S) % p != 0]
    if not outside:
        return
    f = prod(outside)
    check(bw % f == 0 and gcd(c, f) == 1 and (c * r + k * S) % f == 0, t, m)
    period = (h // gcd(A, h)) * f
    # Compare one full joint period with direct enumeration.
    hits = [x for x in range(period) if (A * x + S) % h == (c * x + k * S) % f == 0]
    check(hits == [r % period], t, m, hits)
    x = r + h // gcd(A, h)
    check((A * x + S) % h == 0 and (c * x + k * S) % f != 0, t, m)
    count["extra CRT conditions"] += 1
    count["counterexamples to f dividing gk"] += (g * k) % f != 0
    count["composite CRT factor"] += len(outside) > 1
    count["shortened CRT period"] += gcd(A, h) > 1


def main():
    count = Counter()
    cuts = targets(count)
    grid = {t for row in cuts.values() for t in row}
    old = set()
    limit = max(B * r * P for B, r, P, *_ in grid)
    # Sieve by the last included divisor, independently of the shifted formula.
    prefix = [0] * (limit + 1)
    for last in range(2, limit + 1):
        for m in range(last, limit + 1, last):
            prefix[m] += last
            for t in cuts.get(prefix[m], ()):
                B, r, P, j = t[:4]
                if m == B * r * P:
                    check(last * (j + 1) == m, t)
                    count["sieve confirmations"] += 1
                elif m < B * r * P:
                    old.add(t)
                    count["earlier matches"] += 1
                    audit_match(t, prefix[m], m, last, count)
    count["new targets"] = len(grid - old)
    check(count["sieve confirmations"] == len(grid) == count["targets"], count)
    excluded = count["reject repeated largest prime"] + count["excluded by Q >= q"]
    check(count["earlier matches"] == excluded + count["gcd and offset identities"], count)
    for branch in ("nonintegral bw outside cutoff", "shortened CRT period",
                   "composite CRT factor", "counterexamples to f dividing gk",
                   "reject full harmonic sum", "reject full competitor harmonic sum"):
        check(count[branch] > 0, branch)
    for name in sorted(count):
        print(f"{count[name]:6}  {name}")


if __name__ == "__main__":
    main()
