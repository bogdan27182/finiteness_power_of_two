"""Verify the explicit constants in Section 6 from two integer transcripts."""

import argparse
from fractions import Fraction as Q
from pathlib import Path
import re

DEFAULTS = Path(__file__).resolve().parents[1] / "results" / "certificates"


def log_bounds(x, terms=100):
    """Enclose log(x) for rational x >= 1 by the series in the appendix."""
    if x < 1:
        raise ValueError("the logarithm bound requires x >= 1")
    z = (x - 1) / (x + 1)
    power = z
    total = Q(0)
    for i in range(terms):
        total += 2 * power / (2 * i + 1)
        power *= z * z
    return total, total + 2 * power / ((2 * terms + 1) * (1 - z * z))


def row(path, pattern):
    hits = re.findall(pattern, path.read_text(encoding="utf-8"), re.MULTILINE)
    if len(hits) != 1:
        raise ValueError(f"{path} must contain exactly one matching row for {pattern}")
    return tuple(map(int, hits[0]))


def check_rate(rate, variation, low, high):
    lo, hi = log_bounds(rate)
    lo5, hi5 = log_bounds(Q(5))
    if not Q(low) < lo / hi5 <= hi / lo5 < Q(high):
        raise ArithmeticError("logarithmic rate outside the stated interval")
    upper = Q("1.714895")
    if not 1 <= variation < upper or upper * rate**2 >= Q("10.72"):
        raise ArithmeticError("unweighted bound failed")
    if 3 * upper / rate >= log_bounds(Q("7.83"))[0] or upper * Q("7.83") * rate**2 >= 84:
        raise ArithmeticError("weighted bound failed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--words", type=Path, default=DEFAULTS / "word_counts.txt")
    parser.add_argument("--vector", type=Path, default=DEFAULTS / "weighted_bounds.txt")
    args = parser.parse_args()
    pattern = r"^t= *{} fmax=(\d+) fmin=(\d+) .*?delta=(\d+)/(\d+)="
    if row(args.words, pattern.format(19))[2:] != (677, 29883391):
        raise ArithmeticError("unexpected imbalance at depth 19")
    words = row(args.words, pattern.format(27))
    if words != (71945684638, 41953421029, 8303, 42040092251):
        raise ArithmeticError("unexpected counts or imbalance at depth 27")
    maximum, minimum, num, den = words
    check_rate((5 + Q(num, den)) / 2, Q(maximum, minimum),
               "0.56932346646957", "0.56932346646959")
    print("0.56932346646957 < log_5(lambda) < 0.56932346646959")
    print("C < 1.714895, C_upper * lambda^2 < 10.72")
    print("exp(3 C_upper / lambda) < 7.83, C_upper * 7.83 * lambda^2 < 84")

    vector = row(args.vector, r"^t=30 steps=16 lambda=(\d+)/(\d+) .* C=(\d+)/(\d+)$")
    if vector != (577622413095564, 231048964824564, 364807976076022, 212729121707205):
        raise ArithmeticError("unexpected transfer ratio or extrema at depth 30")
    if "all 2147483648 lifted inequalities verified directly" not in args.vector.read_text().splitlines():
        raise ValueError("the final verification line is missing")
    num, den, maximum, minimum = vector
    check_rate(Q(num, den), Q(maximum, minimum), "0.56932344303902", "0.56932344303903")
    print("0.56932344303902 < log_5(Lyapunov rate) < 0.56932344303903; C < 1.714895")


if __name__ == "__main__":
    main()
