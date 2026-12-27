#!/usr/bin/env python3
"""Integer and rational checks for the two-block argument and Table 3.

Run with Python 3.9+ and no packages. The default checks both rates.
Use --small for just the short certificate. All witnesses are generated here.
"""

import argparse
from fractions import Fraction as Q
from math import ceil, factorial, isqrt, lcm

GRID = 4000
SCALE = 10**10
P = {1: 1115, 3: -364, 5: 204, 7: -150, 9: 180, 10: 131, 20: -127, 40: 24}
MASS = Q(3295, 1000)
GAIN = Q(2007, 1000)
LAMBDA = Q(5, 2) + Q(12, 10**6)
LOWER = 5 - LAMBDA
SUP = Q(1001, 1000)


def check(test, name):
    if not test:
        raise ArithmeticError(name)


def cosine_table():
    # Bound pi via Machin's identity and adjacent alternating partial sums.
    def atan_bounds(x):
        lo = sum((-1)**i * x**(2*i+1) / (2*i+1) for i in range(12))
        return lo, lo + x**25 / 25

    a, b = atan_bounds(Q(1, 5))
    c, d = atan_bounds(Q(1, 239))
    pi = Q(314159265359, 10**11)
    check(pi - Q(1, 10**11) < 16*a - 4*d < 16*b - 4*c < pi, "pi bounds")
    # Fold to [0,pi]. The angular error plus the Taylor remainder is < 1 unit.
    check(SCALE * (Q(1, 10**11) + pi**26 / factorial(26)) < 1, "cosine error")
    cos = []
    for j in range(GRID // 2 + 1):
        x2 = (2 * j * pi / GRID)**2
        y = Q(1)
        for k in range(12, 0, -1):
            y = 1 - x2 * y / ((2*k) * (2*k-1))
        cos.append(y * SCALE // 1)  # less than two units of total error
    return cos + cos[-2:0:-1]


def polynomial(cos):
    check(all(0 < k < 50 and k % 25 for k in P), "frequency valuations")
    mass = sum(map(abs, P.values()))
    check(1 + Q(mass, 1000) == MASS, "Fourier mass")
    values = [1000*SCALE + sum(v*cos[k*j % GRID] for k, v in P.items())
              for j in range(GRID)]
    # Center at 89/400. The three-digit condition gives five closed intervals.
    check(GRID % 400 == 0, "arc endpoints")
    arc_min = min(values[j % GRID] for digit in range(5)
                  for j in range((40*digit-89)*(GRID//400),
                                 (40*digit-71)*(GRID//400) + 1))
    # |p''| <= 40 * sum |a_k| k^2 / 1000. Linear interpolation costs
    # at most sup|p''|/(8 GRID^2). Node errors cost 2 units per coefficient.
    cost = 2*mass + Q(5*SCALE * sum(abs(v)*k*k for k, v in P.items()), GRID**2)
    lo = (min(values) - cost)/(1000*SCALE)
    good = (arc_min - cost)/(1000*SCALE)
    check(lo > 0 and good > GAIN, "polynomial lower bounds")
    print(f"Polynomial bounds on the circle and arcs: {lo}, {good}. Mass {MASS}.")


def suffix():
    # f_{j+1}(u) = sum f_j(5^(-1) (u-a)/2) over a of the correct parity.
    f = [1]
    for j in range(20):
        size = 1 << j
        inv = pow(5, -1, size)
        lifted = [sum(f[((u-a)//2 * inv) % size] for a in range(u % 2, 5, 2))
                  for u in range(2*size)]
        if j == 19:
            check(min(f) > 0, "positive suffix vector")
            num, den = 0, 1
            for u, count in enumerate(lifted):
                value = f[u % size]
                diff = abs(2*count - 5*value)
                if diff*den > value*num:
                    num, den = diff, value
            check(Q(num, den) < LAMBDA - LOWER, "suffix transfer bound")
            print(f"Maximum |2 f_20/f_19 - 5| = {Q(num, den)} < {LAMBDA - LOWER}.")
        f = lifted


def weights(cos, cells):
    # For each possible next digit, the new translate lies in a cell of
    # width 1/(10*cells). Bound |Phi| by its endpoints and curvature.
    check(GRID % (10*cells) == 0, "translate grid")
    step = GRID // (10*cells)
    nodes = [(SCALE + 2*cos[j % GRID] + 2*cos[(2*j) % GRID])
             for j in range(0, GRID+1, step)]
    curvature = ceil(Q(10*SCALE, (10*cells)**2))
    return [min(SCALE, (max(abs(a), abs(b)) + 8 + 4)//5 + curvature)
            for a, b in zip(nodes, nodes[1:])]


def transfer(cos, depth, cells, iterations, bound, supremum=False):
    # Cells i describe incoming real translates, states a are residues mod 5^depth.
    size = 5**depth
    stride = size//5
    inv = pow(2, -1, size)
    indices = [((c + stride*b)*inv % size,
                (c + stride*b - 1)*inv % size)
               for c in range(stride) for b in range(5)]
    pairs = [indices[5*c:5*c+5] for c in range(stride)]
    w = weights(cos, cells)
    seed = 10**12 if supremum else 10**7
    V = [[seed]*size for _ in range(cells)]
    for iteration in range(iterations+1):
        final = iteration == iterations
        worst_n, worst_d = 0, 1
        new = [[0]*size for _ in range(cells)]
        for i in range(cells):
            for r in range(5):
                x = i + r*cells
                y = x + 5*cells
                L, R = V[x//10], V[y//10]
                f, g = w[x], w[y]
                for c, row in enumerate(pairs):
                    if supremum:
                        total = max(f*L[a] + g*R[b] for a, b in row)
                    else:
                        total = 0
                        for a, b in row:
                            total += (f*L[a] + g*R[b])**4
                    u = 5*c+r
                    if final:
                        denom = (V[i][u]*SCALE)**(1 if supremum else 4)
                        if total*worst_d > worst_n*denom:
                            worst_n, worst_d = total, denom
                            worst = (i, u)
                    else:
                        # Generate a candidate. Only the final comparison matters.
                        root = total if supremum else isqrt(isqrt(total))
                        new[i][u] = root // SCALE
        if not final:
            V = new
    check(min(map(min, V)) > 0, "positive transfer vector")
    ratio = Q(worst_n, worst_d)
    check(ratio < bound, "transfer bound")
    norm = "supremum" if supremum else "fourth moment"
    print(f"{norm}: d={depth}, M={cells}, {size*cells} states, {iterations} iterations.")
    print(f"Maximum ratio at (i,a)={worst} is {ratio} < {bound}.")


def below_one(label, *factors):
    """Prove product(base**exponent) < 1 by clearing rational exponents."""
    n = lcm(*(power.denominator for _, power in factors))
    result = Q(1)
    for base, power in factors:
        result *= Q(base)**int(n*power)
    check(result < 1, label)


def rates(rho, eta, target):
    # Raise each inequality to a common denominator to avoid logarithms.
    check(2*eta < 1, "quadratic conductor")
    check(Q(6, 5)**8 * LAMBDA < MASS**4 * rho, "geometric series")
    below_one("relative error", (LAMBDA/LOWER, 1), (MASS, eta), (rho/LAMBDA, Q(1,8)))
    below_one("counting exponent", (LAMBDA, 1), (GAIN, -eta/2), (5, -target))
    print(f"Rate inequalities passed for eta={eta}, exponent < {target} "
          f"({float(target):.5f}).")


def extra_rates(rho):
    below_one("trailing block", (5, Q(".56932")), (LOWER, -1))
    below_one("second block", (5, Q(".01298")), (GAIN, -Q(3, 100)))
    for t, saving in [(Q(".014"), 0), (Q(1, 3), Q(".01440")), (Q(1), Q(".04447"))]:
        below_one("normalized quadratic estimate", (LAMBDA/LOWER, 1),
                  (SUP, 1-t), (rho/LAMBDA, t/8), (5, saving))
    print("Suffix, conditional saving and quadratic endpoint checks passed.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--small", action="store_true", help="check only the small certificate")
    args = parser.parse_args()
    cos = cosine_table()
    polynomial(cos)
    suffix()
    transfer(cos, 3, 40, 16, Q(154, 100))
    rates(Q(154, 100), Q(1, 20), Q("0.55851"))
    if not args.small:
        transfer(cos, 6, 100, 24, Q(141, 100))
        rates(Q(141, 100), Q(3, 50), Q("0.55635"))
        transfer(cos, 7, 10, 20, SUP, supremum=True)
        extra_rates(Q(141, 100))
    print("All requested checks passed.")


if __name__ == "__main__":
    main()
