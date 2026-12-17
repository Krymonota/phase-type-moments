"""Finite-sample bounds with a known mean limit and with a free center."""

from fractions import Fraction as Q
from math import factorial

tilt = Q("4.7")
center = Q("1.01")


def quadratic(x):
    return x**2 - 2 * center * x + center**2 * Q(24, 25)


def stationary(x):
    """After removing the positive factor exp(4.7(1-x)) x^3 from f'."""
    return (4 - tilt * x) * quadratic(x) + 2 * x * (x - center)


def exp_bounds(x):
    """Enclose exp(x) using positive terms and a geometric tail bound."""
    if x < 0:
        lo, hi = exp_bounds(-x)
        return 1 / hi, 1 / lo
    assert x < 18
    lower = sum(x**j / factorial(j) for j in range(17))
    tail = x**17 / factorial(17) / (1 - x / 18)
    return lower, lower + tail


def check_mean_bound():
    # q(y) = y(1-y/4)^2 has one interior maximum on [0.9, 11/6].
    def q(y):
        return y * (1 - y / 4) ** 2

    lo, hi = Q("0.9"), Q(11, 6)
    assert Q("1.1") / Q("0.6") == hi
    assert 0 < lo < Q(4, 3) < hi < 4
    minimum = min(q(lo), q(hi))
    assert minimum > Q(15, 28)
    # E[q(T/b)] / (mu/b), from the first three moments.
    factor = 1 - Q(2, 2) + Q(6, 16)
    assert factor == Q(3, 8)
    bound = max(Q("0.6") / lo, factor / minimum)
    assert bound < Q("0.7") and Q("0.7") ** 9 < Q("0.041")
    power = (1 - Q(1, 10000) / Q("0.1") ** 2) ** 9
    assert power > Q("0.91")
    print("Known mean bound: size below 0.041, power above 0.91 for Erlang(10000).")


def check_range():
    regions = [
        (Q("0.4528"), Q("0.4529")),
        (Q("0.996"), Q("0.997")),
        (Q("1.847"), Q("1.848")),
    ]
    # A cubic changing sign in three disjoint intervals has no other roots.
    for j, (lo, hi) in enumerate(regions):
        direction = (-1) ** j
        assert direction * stationary(lo) > 0 > direction * stationary(hi)

    outside = Q("0.149")
    inside = Q("-0.0298")
    for lo, hi in regions[::2]:
        _, exp_hi = exp_bounds(tilt * (1 - lo))
        upper = max(quadratic(lo), quadratic(hi))
        assert upper > 0 and exp_hi * hi**4 * upper < outside
    for x in (Q("0.9"), Q("1.1")):
        # The quadratic is negative, so a lower bound for exp gives an upper bound.
        exp_lo, _ = exp_bounds(tilt * (1 - x))
        assert exp_lo * x**4 * quadratic(x) < inside

    mass = outside / (outside - inside)
    assert mass == Q(5, 6)
    probability = mass**26 * (27 - 26 * mass)
    assert probability < Q("0.047")
    assert Q("0.9815") < 1 - Q(9, 11) ** 20 < Q("0.9825")
    print(
        f"Range of 27 waits: the rejection probability under the null is "
        f"at most {float(probability):.9f} (rounded)."
    )
