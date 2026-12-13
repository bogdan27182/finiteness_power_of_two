// Build with c++ -O3 -std=c++17. All histograms include leading zeroes.
#include <cstdint>
#include <cstdlib>
#include <algorithm>
#include <cmath>
#include <iomanip>
#include <iostream>
#include <numeric>
#include <stdexcept>
#include <string>
#include <vector>

using Count = std::uint64_t;
using Histogram = std::vector<Count>;

// Walk the full decimal tree. Each leaf contributes once, including 00...0.
void visit(unsigned left, Count value, Histogram &bins) {
    if (left == 0) {
        ++bins[value & (bins.size() - 1)];
        return;
    }
    for (unsigned a = 0; a <= 4; ++a)
        visit(left - 1, 10 * value + a, bins);
}

Histogram enumerate(unsigned k) {
    Histogram bins(std::size_t{2} << k);
    visit(k, 0, bins);
    return bins;
}

Count f(const Histogram &bins, std::size_t u) {
    const auto half = bins.size() / 2;
    const auto v = u & (half - 1);
    return bins[v] + bins[v + half];
}

std::int64_t imbalance(const Histogram &bins, std::size_t u) {
    const auto v = u & (bins.size() - 1);
    return static_cast<std::int64_t>(bins[v]) -
           static_cast<std::int64_t>(bins[v ^ (bins.size() / 2)]);
}

void check_identities() {
    auto old = enumerate(0);
    for (unsigned k = 0; k <= 10; ++k) {
        auto next = enumerate(k + 1);
        std::size_t inverse = 1;
        while ((5 * inverse) % old.size() != 1)
            ++inverse;
        // Representatives mod 2^(k+2) cover both identities in Section 6.
        for (std::size_t u = 0; u < next.size(); ++u) {
            auto rhs = 5 * static_cast<std::int64_t>(f(old, u)) + imbalance(old, u);
            if (rhs != 2 * static_cast<std::int64_t>(f(next, u)))
                throw std::runtime_error("upper-digit recursion failed");
            std::int64_t sum = 0;
            for (std::size_t a = u % 2; a <= 4; a += 2) {
                const auto half = (u + 2 * next.size() - a) / 2;
                sum += imbalance(old, half * inverse);
            }
            if (sum != imbalance(next, u))
                throw std::runtime_error("imbalance transfer failed");
        }
        std::cout << "k=" << k << " residues=" << next.size()
                  << " both recurrence identities passed\n";
        old = std::move(next);
    }
}

// If b[v] counts old words with 5X = v mod n, the new low digit gives
// H[2v]=b[v]+b[v-1]+b[v-2], H[2v+1]=b[v]+b[v-1].
Histogram add_units_digit(const Histogram &old) {
    const auto mask = old.size() - 1;
    std::size_t inverse = 1;
    for (unsigned bits = 1; bits < 8 * sizeof(inverse); bits *= 2)
        inverse *= 2 - 5 * inverse;
    Count prev = old[-inverse & mask], prev2 = old[(-2 * inverse) & mask];
    Histogram next(2 * old.size());
    std::size_t pos = 0;
    for (std::size_t v = 0; v < old.size(); ++v) {
        const Count current = old[pos];
        next[2 * v + 1] = current + prev;
        next[2 * v] = next[2 * v + 1] + prev2;
        prev2 = prev;
        prev = current;
        pos = (pos + inverse) & mask;
    }
    return next;
}

void certificate(unsigned limit) {
    auto bins = enumerate(0);
    Count words = 1;
    for (unsigned t = 1; t <= limit; ++t) {
        bins = add_units_digit(bins);
        words *= 5;
        if (std::accumulate(bins.begin(), bins.end(), Count{0}) != words)
            throw std::runtime_error("incorrect total number of words");
        if (t <= 9 && enumerate(t) != bins)
            throw std::runtime_error("histogram disagrees with decimal enumeration");
        Count smallest = words, largest = 0, num = 0, den = 1;
        for (std::size_t u = 0; u < bins.size() / 2; ++u) {
            const auto count = f(bins, u);
            const Count diff = std::llabs(imbalance(bins, u));
            smallest = std::min(smallest, count);
            largest = std::max(largest, count);
            if (static_cast<__uint128_t>(diff) * den > static_cast<__uint128_t>(num) * count) {
                num = diff;
                den = count;
            }
        }
        const long double delta = static_cast<long double>(num) / den;
        const long double lambda = (5 + delta) / 2;
        std::cout << "t=" << std::setw(2) << t << " fmax=" << largest << " fmin=" << smallest
                  << " C=fmax/fmin=" << std::fixed << std::setprecision(6)
                  << static_cast<long double>(largest) / smallest << " delta=" << num << "/" << den
                  << "=" << std::scientific << delta << " lambda=" << std::fixed
                  << std::setprecision(10) << lambda
                  << " theta=log5(lambda)=" << std::log(lambda) / std::log(5.L) << std::endl;
    }
}

int main(int argc, char **argv) {
    if (argc == 2 && std::string(argv[1]) == "--check-identities") {
        check_identities();
        return 0;
    }
    if (argc != 2 || !*argv[1] ||
        std::string(argv[1]).find_first_not_of("0123456789") != std::string::npos ||
        std::string(argv[1]).size() > 2) {
        std::cerr << "usage: word_counts 1..27 or --check-identities\n";
        return 2;
    }
    const unsigned limit = std::stoul(argv[1]);
    if (limit < 1 || limit > 27) {
        std::cerr << "usage: word_counts [1..27 | --check-identities]\n";
        return 2;
    }
    certificate(limit);
}
