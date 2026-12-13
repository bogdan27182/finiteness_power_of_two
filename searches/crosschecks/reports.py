"""Compare the saved search results. No tree traversal is performed."""

from pathlib import Path
import re

RESULTS = Path(__file__).resolve().parents[2] / "results"
BOUNDED = RESULTS / "bounded"
SPARSE = RESULTS / "sparse"


def check(ok, message):
    if not ok:
        raise ValueError(message)


def levels(file, power):
    text = (BOUNDED / file).read_text()
    check(text.split()[2] == str(10**power), f"{file} has the wrong cutoff")
    pairs = re.findall(r"^\s*depth\s+(\d+): (\d+)", text, re.M)
    check([int(j) for j, _ in pairs] == list(range(len(pairs))), f"missing level in {file}")
    counts = [int(n) for _, n in pairs]
    check(counts and counts[0] == 1, f"missing root in {file}")
    check(re.search(r"^unresolved .*: 0$", text, re.M), f"unresolved level in {file}")
    solutions = next(line.rsplit(":", 1)[1] for line in text.splitlines()
                     if line.startswith("solutions"))
    check({0, *map(int, solutions.split())} == {0, 1, 2, 5, 10}, f"solutions in {file}")
    if "total nodes" in text:
        total = int(re.search(r"total nodes (\d+)", text)[1])
        check(sum(counts) == total, f"node total in {file}")
    return counts


def sparse():
    def read(name):
        return (SPARSE / name).read_text().splitlines()

    primary = read("sparse_12.txt")
    check(primary == read("sparse_independent_12.txt"), "weight-12 runs disagree")
    check(len(primary) == 14 and primary[-1] == "solutions: 0 1 2 5 10", "weight-12 list")
    short = primary[:8] + primary[-1:]
    check(short == read("sparse_7.txt") == read("sparse_reference_7.txt"), "weight-7 runs disagree")
    print("Table 1   weight   partial exponents   zero tests   last index")
    for h, row in enumerate(primary[:-1]):
        weight, nodes, tests, last, _ = map(int, re.findall(r"=(\d+)", row))
        check(weight == h, f"missing weight {h}")
        print(f"          {h:6}   {nodes:17,}   {tests:10,}   {last:10}")


def initial_counts():
    """Enumerate the admissible words divisible by 2^j and coprime to 5."""
    words = [2, 4]
    counts = [1, len(words)]
    for j in range(1, 12):
        # The parity of the new digit is forced by divisibility by 2^(j+1).
        words = [w + digit * 10**j for w in words for digit in range((w >> j) % 2, 5, 2)]
        counts.append(len(words))
    return counts


def bounded():
    first = initial_counts()
    check(levels("affine_1e6.txt", 6) == levels("direct_1e6.txt", 6), "direct scan at 10^6")
    print("\nTable 2   cutoff               nodes   depth   witness                 next digit")
    for power, digit in [(15, 8), (18, 9), (20, 7), (21, 9)]:
        file = f"bounded_1e{power}.txt"
        counts = levels(file, power)
        check(counts[:13] == first, f"first 12 levels in {file}")
        report = (BOUNDED / file).read_text()
        depth, m = map(int, re.search(r"deepest node: depth (\d+) at r = (\d+)", report).groups())
        check(depth == len(counts) - 1 < 80 and depth <= m <= 10**power, file)
        next_digit, suffix = divmod(pow(2, m, 10**(depth + 1)), 10**depth)
        check(set(str(suffix)) <= set("01234") and next_digit == digit, f"witness in {file}")
        if power in (15, 18):
            check(counts == levels(f"affine_1e{power}.txt", power), f"affine counts at 10^{power}")
        if power == 15:
            check(counts == levels("modular_1e15.txt", 15), "modular counts at 10^15")
        if power == 18:
            scaled = {j: counts[j] * 2**j for j in range(26, 49)}
            check(max(scaled, key=scaled.get) == 43 and min(scaled, key=scaled.get) == 44,
                  "normalized counts in Section 8")
        print(f"          10^{power}    {sum(counts):17,}   {depth:5}   {m:21}   {digit:10}")


if __name__ == "__main__":
    sparse()
    bounded()
