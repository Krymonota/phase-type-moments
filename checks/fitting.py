"""Reproduce the moment fits in Section 7 and the appendix.

Throughout this file d[j] means E[T^j]/j!, including d[0] = 1.
"""

from fractions import Fraction as Q
from math import comb, factorial, prod


def state_bound(d, k):
    ratio = Q(k + 1, k) * d[k - 1] * d[k + 1] / d[k] ** 2
    return 1 / (ratio - 1) - (k - 1)


def erlang_mixture(weights, rate):
    """The keys count stages remaining on entry to a common chain."""
    assert min(weights.values()) > 0 and sum(weights.values()) == 1
    return [
        sum(weight * comb(length + j - 1, j) for length, weight in weights.items())
        / rate**j
        for j in range(7)
    ]


def check_service():
    x = erlang_mixture({2: Q(2, 20), 19: Q(1, 20), 26: Q(17, 20)}, Q(1))
    assert [20 * v for v in x] == [20, 465, 6163, 57030, 411092, 2456263, 12651387]
    assert state_bound(x, 4) == Q(301367968037, 12208432297)
    assert state_bound(x, 5) == Q(26009482498729, 1039164281779)
    assert 24 < state_bound(x, 4) < 25 < state_bound(x, 5) < 26

    numerators = {
        1: 107959955038452825,
        3: 25724564696673540,
        5: 40952541008700090,
        7: 19430347449597700,
        24: 23170208239632960,
        25: 1562178713293094309,
    }
    weights = {k: Q(v, 1779416329726151424) for k, v in numerators.items()}
    y = erlang_mixture(weights, Q(65, 67))
    assert x[:6] == y[:6]
    assert [round(w, 4) for w in weights.values()] == list(
        map(Q, ("0.0607", "0.0145", "0.0230", "0.0109", "0.0130", "0.8779"))
    )
    ratio = Q(6, 5) * x[4] * x[6] / x[5] ** 2
    necessary = Q(30, 29) / ratio - 1
    increase = y[6] / x[6] - 1
    assert necessary == Q(5062575709, 150825635553516)
    assert Q("0.00335") < 100 * necessary < 100 * increase < Q("0.017")
    error = Q(8, 1_000_000)
    assert ((1 + error) / (1 - error)) ** 2 < 1 + necessary
    assert round(increase * 100, 5) == Q("0.01637")
    print(
        "Service times: moments 1 to 5 agree. The 25-stage fit increases "
        f"moment 6 by {float(100 * increase):.8f}%."
    )


def cubic(t):
    return t**3 - 9 * t**2 + 18 * t - 6


def check_fixed_moments():
    # Integrate P(t)t^j and P(t)^2 under the exponential law.
    p = [-6, 18, -9, 1]
    integrals = [sum(a * factorial(i + j) for i, a in enumerate(p)) for j in range(4)]
    assert integrals == [0, 0, 0, 36]
    assert factorial(6) - sum(a * v for a, v in zip(p, integrals, strict=True)) == 684
    assert cubic(0) < 0 < cubic(1)
    assert cubic(Q("2.29")) > 0 > cubic(Q("2.295"))
    assert cubic(Q("6.289")) < 0 < cubic(Q("6.290"))
    assert 36 * (Q("6.289") - Q("2.295")) ** 2 / Q("6.290") > 91
    for r in range(5):  # degree at most four
        lhs = (3 * r**2 - 18 * r + 18) * (r**2 - 7 * r + 6) - 36
        assert lhs == (3 * r - 12) * cubic(r)
    assert state_bound([Q(1)] * 6 + [Q(685, 720)], 5) == Q(52, 17)

    # For D=(q+2)(q+3)(q+4), test (q)_(j+3) E[D A(V) V^j].
    # Each term has degree at most three in q once the factors cancel.
    for q in range(2, 6):
        denom = (q + 2) * (q + 3) * (q + 4)
        coefficients = [-6, 18 * (q + 2), -9 * (q + 2) * (q + 3), denom]
        for j in range(4):
            value = sum(
                a * factorial(i + j) * prod(range(q + i + j, q + j + 3))
                for i, a in enumerate(coefficients)
            )
            assert value == (0 if j < 3 else 36 * (q - 1) * q * (q + 1))
        assert 36 * denom - value == 36 * (9 * q * q + 27 * q + 24)
        assert 324 * denom - q * (36 * denom - value) == 36 * (
            54 * q * q + 210 * q + 216
        )

    for delta, lower, q, upper in (
        (Q(6), 11, 48, 145),
        (Q(1), 87, 318, 955),
        (Q(1, 10), 906, 3234, 9703),
    ):
        error = 36 * Q(9 * q * q + 27 * q + 24, (q + 2) * (q + 3) * (q + 4))
        weight = (delta - error) / (36 - error)
        assert 0 < weight < 1 and (1 - weight) * error + 36 * weight == delta
        assert 91 // delta - 4 == lower and 3 * q + 1 == upper
        print(
            f"Sixth moment {float(684 + delta):g}: at least {lower} states, "
            f"an explicit fit with {upper}."
        )


def positive_hankel(values):
    """Sylvester's criterion for the 3 by 3 Hankel matrix."""
    a, b, c, d, e = values[:5]
    determinant = a * c * e + 2 * b * c * d - c**3 - a * d * d - b * b * e
    return a > 0 and a * c > b * b and determinant > 0


def check_separated_scales():
    n = 25
    epsilon, eta, g = Q("1e-12"), Q("1e-42"), Q(1, 84100)
    assert eta**2 == epsilon**7
    d = []
    for j in range(7):
        short = epsilon**j * (1 + Q(1, 2) ** j) / 2
        long = Q(comb(n + j - 1, j), n**j)
        d.append((short + eta * long) / (1 + eta))
    assert positive_hankel(d) and positive_hankel(d[1:])
    first = d[1] - d[4] / g**3
    third = d[3] - d[4] / g
    fifth = d[5] - 10 * g * d[4]
    assert min(first, third, fifth) > 0
    assert first * third / d[2] ** 2 > Q("1.07")
    assert 6 * d[4] * d[6] / (5 * fifth**2) < Q("1.03556") < Q(n + 4, n + 3)
    assert Q("24.99") < state_bound(d, 5) < 25
    print("Separated scales: both Hankel tests and the 27-state bound hold.")
