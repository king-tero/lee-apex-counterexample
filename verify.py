"""Independent exact arithmetic checks for the loose-triangle construction."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, prod


def check(test, *context):
    if not test:
        raise ArithmeticError(context)


def falling(x, k):
    return prod(max(0, x - i) for i in range(k))


def base(n, edges):
    d = [[0] * n for _ in range(n)]
    for e in edges:
        for x, y in combinations(e, 2):
            d[x][y] += 2
            d[y][x] += 2
    return 6 * sum(d[x][y] * d[y][z] * d[z][x]
                   for x, y, z in combinations(range(n), 3))


def base_checks():
    check(Fraction(5) - Fraction(2, 7) - Fraction(14, 3) == Fraction(1, 21))
    check(base(4, [range(4)]) == 192)
    check(Fraction(192, 4**9) == Fraction(8, 9) * Fraction(24, 4**4)**3)
    tests = 0
    for n in range(4, 7):
        edges = list(combinations(range(n), 4))
        for k in range(len(edges) + 1):
            for host in combinations(edges, k):
                count = base(n, host)
                check(count**2 * n**10 >= (24*k)**7, n, host)
                tests += 1
    print("Base exponent and single-edge witness OK,", tests, "hosts")


def hom_checks():
    n = 6
    edges = list(map(frozenset, combinations(range(n), 5)))
    tests = 0
    for k in range(len(edges) + 1):
        for host in combinations(edges, k):
            links = [{e - {a} for e in host if a in e} for a in range(n)]
            for t in (2, 3):
                hom = sum(base(n, set.intersection(*rows))
                          for rows in product(links, repeat=t))
                check(hom * n**(14*t - 9) >= (120*k)**(3*t), host, t)
                tests += 1
    print("Apex homomorphisms via common links OK,", tests, "host-size pairs")


def injected_checks():
    tests = 0
    for n in (94, 96, 100, 128, 256, 1024, 10000, 10**6):
        p = Fraction(falling(n, 5), n**5)
        s = n * max(0, p - Fraction(84, n))**3
        check(s > 0, n)
        check(falling(n, 9)**2 * (n - 9)**3 >= n**18 * s**3, n)
        for t in (2, 3, 6, 12, 50, 128):
            check(falling(n, 9 + t) >= n**9 * falling(s, t), n, t)
            tests += 1
    print("Injected moment and labelled copies in complete hosts OK,", tests, "pairs")


def grid_checks():
    tests = 0
    for k, m in ((1, 3), (2, 4), (3, 3)):
        vectors = list(product(range(m), repeat=k))
        for norm in sorted({sum(c*c for c in d) for d in vectors}):
            slopes = [d for d in vectors if sum(c*c for c in d) == norm]
            for i, j, l in combinations(range(4), 3):
                for x, y, z in product(slopes, repeat=3):
                    aligned = all((j-i)*a + (l-j)*b == (l-i)*c
                                  for a, b, c in zip(x, y, z))
                    check(aligned == (x == y == z), i, j, l, x, y, z)
                    tests += 1
    print("Sphere rigidity OK,", tests, "slope triples with part choices")


def deletion_checks():
    check(3 * 15**3 == 10125 and 10125 * 1000 <= 27**5)
    check(150 * (3376-4)**5 >= 120 * 3376**5)
    check(Fraction(1, 150) - Fraction(1, 1000) >= Fraction(1, 200))
    check(200 * 8 * 30 == 48000)
    for h in range(1, 10001):
        for t in (3375*h**3 + 1, 3375*(h+1)**3):
            check(3375*h**3 < t <= (30*h)**3, h, t)
    print("Deletion constants and 20000 palette endpoints OK")


if __name__ == "__main__":
    base_checks()
    hom_checks()
    injected_checks()
    grid_checks()
    deletion_checks()

