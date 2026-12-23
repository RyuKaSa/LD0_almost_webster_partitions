#!/usr/bin/env python3
"""Spread k products (or parties) evenly over one period.

Usage:  python3 partition.py 7 3 10 --exact 1
        python3 partition.py 5 4 3 2 2

The numbers are the units of each product in one period. The period is their sum.
--exact i : product i (1, 2, ...) keeps its ideal positions. Leave it out to let all products move.
"""
import argparse


def ideal_positions(units, period):
    """Webster sequence: ceil((n - 1/2) * period / units) for n = 1..units."""
    return [((2 * n - 1) * period + 2 * units - 1) // (2 * units) for n in range(1, units + 1)]


def spread(units, exact=None):
    """Put the K-th unit (in the order of the ideal positions) in the K-th free slot."""
    period = sum(units)
    ideal = [ideal_positions(u, period) for u in units]
    used = set(ideal[exact]) if exact is not None else set()
    free = [m for m in range(1, period + 1) if m not in used]
    jobs = sorted((pos, i) for i, seq in enumerate(ideal) if i != exact for pos in seq)
    result = [[] for _ in units]
    if exact is not None:
        result[exact] = list(ideal[exact])
    for slot, (_, i) in zip(free, jobs):
        result[i].append(slot)
    return period, ideal, result


def guaranteed_error(units, exact=None):
    """The error that the theorems guarantee."""
    k, period = len(units), sum(units)
    if exact is None:
        return k // 2
    if k == 1:
        return 0
    error = 0
    while 2 * error * (period - units[exact]) <= (k - 2) * period:   # condition 2E(1 - d) > k - 2
        error += 1
    return error


if __name__ == "__main__":
    ap = argparse.ArgumentParser()
    ap.add_argument("units", type=int, nargs="+", help="units of each product in one period")
    ap.add_argument("--exact", type=int, help="number of the product that keeps its ideal positions (1, 2, ...)")
    a = ap.parse_args()
    if min(a.units) < 1 or (a.exact is not None and not 1 <= a.exact <= len(a.units)):
        ap.error("units must be 1 or more, and --exact must be the number of a product")
    x = None if a.exact is None else a.exact - 1
    period, ideal, result = spread(a.units, x)
    line = [0] * (period + 1)
    for i, seq in enumerate(result):
        for m in seq:
            line[m] = i + 1
    assert sorted(m for seq in result for m in seq) == list(range(1, period + 1))
    largest = max(abs(p - q) for s, t in zip(ideal, result) for p, q in zip(s, t))
    for i in range(len(a.units)):
        print(f"product {i + 1}: ideal {ideal[i]}")
        print(f"           final {result[i]}{'  (exact)' if i == x else ''}")
    print("order in one period:", *line[1:])
    print(f"largest error: {largest}   guaranteed: {guaranteed_error(a.units, x)}")
