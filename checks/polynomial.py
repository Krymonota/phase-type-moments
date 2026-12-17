"""The two polynomial certificates in Section 4, over the integers.

Keys are exponents of a, x, d, w, q in that order. The extra variable
q represents 1/(1+x) until the denominators are cleared.
"""

from collections import defaultdict
from math import comb, prod


class Polynomial(dict):
    """Sparse integer polynomial. Omit zero coefficients after each operation."""

    def __init__(self, terms):
        if isinstance(terms, int):
            terms = {(0, 0, 0, 0, 0): terms}
        super().__init__((key, value) for key, value in terms.items() if value)

    def __add__(self, other):
        result = defaultdict(int, self)
        for key, value in Polynomial(other).items():
            result[key] += value
        return Polynomial(result)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1) * Polynomial(other)

    def __rsub__(self, other):
        return Polynomial(other) - self

    def __mul__(self, other):
        result = defaultdict(int)
        other = Polynomial(other)
        for left, u in self.items():
            for right, v in other.items():
                key = tuple(i + j for i, j in zip(left, right, strict=True))
                result[key] += u * v
        return Polynomial(result)

    __rmul__ = __mul__

    def __pow__(self, exponent):
        assert isinstance(exponent, int) and exponent >= 0
        return prod([self] * exponent, start=Polynomial(1))


def variable(position):
    key = tuple(int(i == position) for i in range(5))
    return Polynomial({key: 1})


a, x, d, w, q = map(variable, range(5))
s = w + 2
D = s**4 * (s + 1) ** 2 * (s + 2) ** 2 * (s + 3)


def moments(branch):
    """Differentiate (1-A)F' = s A' F up to the required order."""
    p = [0, a]
    for j in range(2, 7):
        rising = prod(s + i for i in range(j - 1))
        p.append(a * rising * q * (1 + d) ** max(0, j - branch))

    m = [Polynomial(1)]
    for j in range(1, 7):
        m.append(
            sum(
                (s * comb(j - 1, i - 1) + comb(j - 1, i)) * p[i] * m[j - i]
                for i in range(1, j + 1)
            )
        )
    return m


def clear_denominators(bracket):
    """Multiply by (1+x)^5 and replace each q^r by its contribution."""
    result = defaultdict(int)
    for (i, j, k, t, r), coefficient in bracket.items():
        assert j == 0 and 0 <= r <= 5
        for power in range(6 - r):
            result[i, power, k, t, 0] += coefficient * comb(5 - r, power)
    return Polynomial(result)


def common_part():
    return (
        x**3 * (1 - s * a) ** 2
        + s**2 * a * x**2 * (3 - 3 * a * x + (a * x) ** 2)
        + 4 * s**2 * a**2 * x**2 * (1 - a * x) ** 2
    )


def correction(branch):
    base = common_part()
    if branch == 3:
        return (
            base
            + 3 * x**3 * (d + d**2 + d**3) * (1 - s * a) ** 2
            + s**2 * a**2 * d * (1 - d) ** 2
        )
    assert branch == 4
    return base + a * (
        w**2 * (6 * (1 - d) ** 2 + d**2)
        + 12 * (w + 1) * (1 - 2 * d) ** 2
        + 6 * s**2 * x * (1 - 3 * d + 3 * d**2)
        + w**2 * x**2 * (1 - d) ** 2
    )


def check_certificate(branch):
    m = moments(branch)
    p = clear_denominators((s + 4) * m[4] * m[6] - (s + 5) * m[5] ** 2)

    # Check the explanation of the negative terms as well as the final identity.
    degree_two = {key: c for key, c in p.items() if key[0] == 2}
    assert degree_two == a**2 * D * (1 + x) ** 3 * (1 + d) ** (2 * (5 - branch))
    negative = [key for key, c in p.items() if c < 0]
    assert {(i, j) for i, j, k, _, _ in negative if k == 0} == {(3, 3), (4, 3), (5, 3)}
    assert p[3, 3, 0, 10, 0] == -2
    assert 4 * (3 - 3 * a * x + (a * x) ** 2) == (2 * a * x - 3) ** 2 + 3
    assert 4 * (1 - 3 * d + 3 * d**2) == 3 * (1 - 2 * d) ** 2 + 1

    remainder = p - D * a**2 * common_part()
    patterns = {key[:3] for key, c in remainder.items() if c < 0}
    if branch == 3:
        assert patterns == {(3, 3, 1), (3, 3, 2), (3, 3, 3), (4, 0, 2)}
    else:
        assert patterns == {(3, 0, 1), (3, 1, 1), (3, 2, 1)}

    residual = p - D * a**2 * correction(branch)
    counts = len(p), len(negative), len(residual)
    assert counts == {3: (1237, 37, 1225), 4: (885, 40, 870)}[branch]
    assert residual[9, 0, 0, 0, 0] == 69120
    assert min((residual - 69120 * a**9).values()) > 0
    print(
        f"L = {branch}: {len(negative)} negative coefficients before subtraction, "
        f"none in the {len(residual)} remaining terms."
    )
