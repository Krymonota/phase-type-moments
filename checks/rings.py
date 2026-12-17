"""One exit on a directed ring. All comparisons use exact rational numbers."""

from fractions import Fraction as Q
from math import comb


def gap(s, k, x, q):
    """Return H_k minus the Erlang bound. The exit state has mean hold x."""
    d = [Q(1)]
    for j in range(1, k + 2):
        excursions = sum(comb(s - 2 + i, i) * d[j - i] for i in range(1, j + 1))
        d.append((x * d[j - 1] + q * excursions) / (1 - q))

    # A separate check by multiplying the series by its denominator.
    # F(z) = (1-q)(1-z)^(s-1) / ((1-xz)(1-z)^(s-1)-q).
    def term(i):
        return (-1) ** i * comb(s - 1, i) if i >= 0 else 0

    for j in range(1, k + 2):
        lhs = sum((term(i) - x * term(i - 1)) * d[j - i] for i in range(j + 1))
        assert lhs - q * d[j] == (1 - q) * term(j)

    ratio = Q(k + 1, k) * d[k - 1] * d[k + 1] / d[k] ** 2
    return ratio - Q(s + k, s + k - 1)


def check_small_rings():
    # The decimal inputs in the table are exact. Only the printed gaps are rounded.
    rows = (
        (6, 67, "0.886", "1.4e-8", "-3.40e-7"),
        (7, 30, "0.77", "3e-7", "-2.00e-6"),
        (8, 22, "0.71", "7e-7", "-2.19e-5"),
        (9, 18, "0.66", "1.2e-6", "-3.58e-5"),
    )
    for s, k, mean, probability, bound in rows:
        difference = gap(s, k, Q(mean), Q(probability))
        assert difference < Q(bound) < 0
        print(f"s = {s}, k = {k}: gap {float(difference):.8e}.")


def check_large_rings():
    x = Q("0.4516")
    q = Q("1.886e-9")
    difference = gap(1818, 6, x, q)
    assert Q("-3.13e-12") < difference < Q("-3.12e-12")
    print(f"s = 1818, k = 6: gap {float(difference):.8e}.")

    # For k = 67 and s >= 10, check the base case and the monotonicity polynomial.
    t = Q(9, 2000)
    assert Q(comb(86, 66), comb(76, 66) ** 2) < t**2
    assert 110 * t * (1 + (1 + t) / (1 - t) ** 3) == Q(143356367439, 143499732200) < 1

    # Both sides have degree at most three. Four values determine them.
    for z in range(4):
        s = 10 + z
        margin = s * (s + 67) * (2 * s + 1) - (s + 2) * (s + 1) * (2 * s + 67)
        assert margin == 62 * z**2 + 1102 * z + 4686
    print("s >= 10, k = 67: the initial estimate and polynomial identity hold.")
