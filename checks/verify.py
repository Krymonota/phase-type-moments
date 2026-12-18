"""Reproduce the finite calculations in the paper with Python alone."""

from fitting import check_fixed_moments, check_separated_scales, check_service
from polynomial import check_certificate, check_lower_orders
from rings import check_large_rings, check_small_rings
from sampling import check_mean_bound, check_range


def main():
    if not __debug__:
        raise SystemExit("Run without -O or PYTHONOPTIMIZE. The checks use assertions.")

    check_lower_orders()
    for branch in (3, 4):
        check_certificate(branch)
    check_small_rings()
    check_large_rings()
    check_service()
    check_fixed_moments()
    check_mean_bound()
    check_range()
    check_separated_scales()


if __name__ == "__main__":
    main()
