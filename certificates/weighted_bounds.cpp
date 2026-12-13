// g++ -O3 -std=c++17 -fopenmp weighted_bounds.cpp -o weighted_bounds
// Usage: weighted_bounds t iterations. The vector is regenerated from exact integers.
#include <omp.h>
#include <algorithm>
#include <cstdint>
#include <iomanip>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>
using Word = std::uint64_t;
using Vec = std::vector<Word>;
constexpr Word seed = Word{1} << 48;

struct Ratio {
    Word num = 0, den = 1;
    void include(Word a, Word b) {
        if (static_cast<__uint128_t>(a) * den > static_cast<__uint128_t>(num) * b) {
            num = a;
            den = b;
        }
    }
    long double value() const { return static_cast<long double>(num) / den; }
};

Word inverse5() {
    Word v = 1;
    for (unsigned i = 0; i < 6; ++i)
        v *= 2 - 5 * v;
    return v;
}

// A starting vector with the right coarse shape. Rounding only selects a
// candidate; all later supersolution inequalities use its exact integer values.
Vec start(unsigned t) {
    Vec v(1, seed);
    for (unsigned i = 0; i < t; ++i) {
        Word mask = v.size() - 1, inv = inverse5();
        Vec w(2 * v.size());
#pragma omp parallel for schedule(static)
        for (Word p = 0; p < v.size(); ++p) {
            Word x = v[p] + v[(p - inv) & mask];
            Word r = 2 * ((5 * p) & mask);
            w[r + 1] = 2 * x / 5;
            w[r] = 2 * (x + v[(p - 2 * inv) & mask]) / 5;
        }
        v.swap(w);
    }
    return v;
}

// One application of the larger of the two transfer sums for each cylinder.
Ratio improve(const Vec &v, Vec &w, bool measure) {
    Word mask = v.size() - 1, half = v.size() / 2, inv = inverse5();
    Ratio result;
#pragma omp parallel
    {
        Ratio local;
#pragma omp for schedule(static)
        for (Word p = 0; p < half; ++p) {
            Word q = (p - inv) & mask, s = (p - 2 * inv) & mask;
            Word odd0 = v[p] + v[q], odd1 = v[p + half] + v[q ^ half];
            Word odd = std::max(odd0, odd1);
            Word even = std::max(odd0 + v[s], odd1 + v[s ^ half]);
            Word r = 2 * ((5 * p) & (half - 1));
            w[r] = 2 * even / 5;
            w[r + 1] = 2 * odd / 5;
            if (measure) {
                local.include(even, v[r]);
                local.include(odd, v[r + 1]);
            }
        }
#pragma omp critical
        result.include(local.num, local.den);
    }
    return result;
}

// Independent final pass in u-order over both lifts and individual digits.
Ratio verify(const Vec &v) {
    const Word n = v.size(), inv = inverse5();
    Ratio result;
#pragma omp parallel
    {
        Ratio local;
#pragma omp for schedule(static)
        for (Word u = 0; u < 2 * n; ++u) {
            Word sum = 0;
            for (Word a = u % 2; a <= 4; a += 2) {
                Word p = ((u + 4 * n - a) / 2 * inv) & (n - 1);
                sum += v[p];
            }
            local.include(sum, v[u & (n - 1)]);
        }
#pragma omp critical
        result.include(local.num, local.den);
    }
    return result;
}

int main(int argc, char **argv) {
    if (argc != 3)
        return 2;
    for (int i = 1; i < argc; ++i) {
        const std::string input = argv[i];
        if (input.empty() || input.size() > 2 ||
            input.find_first_not_of("0123456789") != std::string::npos) {
            std::cerr << "Expected a decimal integer within range.\n";
            return 2;
        }
    }
    unsigned t = std::stoul(argv[1]), iterations = std::stoul(argv[2]);
    if (t < 1 || t > 31 || iterations > 64)
        return 2;
    Vec v = start(t), w(v.size());
    for (unsigned i = 0; i <= iterations; ++i) {
        const auto bounds = std::minmax_element(v.begin(), v.end());
        if (*bounds.first == 0 || *bounds.second > std::numeric_limits<Word>::max() / 6)
            throw std::overflow_error("vector outside safe range");
        bool measure = i == 0 || i == 1 || i == 2 || i % 4 == 0 || i == iterations;
        Ratio rate = improve(v, w, measure);
        if (measure)
            std::cout << "t=" << t << " steps=" << i << " lambda=" << rate.num << '/' << rate.den
                      << " approx=" << std::setprecision(17) << rate.value()
                      << " C=" << *bounds.second << '/' << *bounds.first << std::endl;
        if (i == iterations) {
            Ratio check = verify(v);
            if (static_cast<__uint128_t>(rate.num) * check.den !=
                static_cast<__uint128_t>(check.num) * rate.den)
                throw std::runtime_error("direct verifier disagrees");
            std::cout << "all " << 2 * v.size() << " lifted inequalities verified directly\n";
        }
        v.swap(w);
    }
}
