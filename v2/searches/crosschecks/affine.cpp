// Build: g++ -O3 -std=c++17 -fopenmp affine.cpp -lgmpxx -lgmp -o affine
#include <gmpxx.h>
#include <omp.h>
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <limits>
#include <stdexcept>
#include <string>
#include <vector>

using Word = unsigned long;
static_assert(sizeof(Word) == 8);
constexpr unsigned cap = 80;
constexpr unsigned split = 8;
constexpr auto no_rep = std::numeric_limits<Word>::max();
unsigned frontier_depth = 0;

mpz_class power5(unsigned n) {
    mpz_class result;
    mpz_ui_pow_ui(result.get_mpz_t(), 5, n);
    return result;
}

mpz_class power2mod(Word r, const mpz_class &modulus) {
    mpz_class result;
    mpz_class two = 2;
    mpz_powm_ui(result.get_mpz_t(), two.get_mpz_t(), r, modulus.get_mpz_t());
    return result;
}

struct Counts {
    std::array<Word, cap + 1> n{}, first{};
    std::vector<Word> frontier;
    Counts() { first.fill(no_rep); }
    void add(unsigned j, Word r) {
        ++n[j];
        first[j] = std::min(first[j], r);
        if (frontier_depth && j == frontier_depth)
            frontier.push_back(r);
    }
    void merge(const Counts &other) {
        frontier.insert(frontier.end(), other.frontier.begin(), other.frontier.end());
        for (unsigned j = 0; j <= cap; ++j) {
            n[j] += other.n[j];
            first[j] = std::min(first[j], other.first[j]);
        }
    }
};

struct Block {
    unsigned start, end;
    mpz_class five_start, five_end;
    Word five_span, slope_unit = 0;
    std::vector<mpz_class> small_powers;

    Block(unsigned s, unsigned e, Word period, Word limit)
        : start(s), end(e), five_start(power5(s)), five_end(power5(e)),
          five_span(power5(e - s).get_ui()), small_powers(e) {
        if (e > 2 * s || e - s > 18)
            throw std::logic_error("invalid linear block");
        if (period <= limit) {
            mpz_class diff = power2mod(period, five_end) - 1;
            if (diff % five_start != 0)
                throw std::logic_error("invalid period");
            slope_unit = mpz_class(diff / five_start).get_ui();
        }
        // 2^(r-end) modulo 5^end also exists at r < end.
        for (unsigned r = 0; r < e; ++r) {
            mpz_class denom = mpz_class(1) << (e - r);
            mpz_invert(small_powers[r].get_mpz_t(), denom.get_mpz_t(), five_end.get_mpz_t());
        }
    }
};

struct Search {
    Word limit;
    std::array<Word, cap + 1> period{};
    std::vector<Block> blocks;

    explicit Search(Word n) : limit(n) {
        period[1] = 4;
        for (unsigned j = 2; j <= cap; ++j)
            period[j] = period[j - 1] <= limit / 5 ? 5 * period[j - 1] : limit + 1;
        constexpr unsigned cuts[] = {1, 2, 4, 8, 16, 19, 37, 55, 73, cap};
        for (unsigned i = 1; i < std::size(cuts); ++i)
            blocks.emplace_back(cuts[i - 1], cuts[i], period[cuts[i - 1]], limit);
    }

    // The node at depth j has already been counted. Its remaining digits are
    // the low end of x. Adding period[j] to r adds slope to x in this block.
    void walk(unsigned b, unsigned j, Word r, Word x, Word slope, Counts &counts,
              std::vector<Word> *seeds) const {
        if (frontier_depth && j == frontier_depth)
            return;
        const unsigned end =
            frontier_depth ? std::min(frontier_depth, blocks[b].end) : blocks[b].end;
        if (j == end) {
            if (end == split && seeds)
                seeds->push_back(r);
            else if (end < cap)
                begin(b + 1, r, counts, seeds);
            return;
        }
        if (period[j] > limit - r) {
            while (j < end && x % 10 <= 4) {
                x /= 10;
                counts.add(++j, r);
            }
            if (j == end)
                walk(b, j, r, x, 0, counts, seeds);
            return;
        }
        for (unsigned i = 0; i < 5; ++i) {
            if (x % 10 <= 4) {
                counts.add(j + 1, r);
                walk(b, j + 1, r, x / 10, slope / 2, counts, seeds);
            }
            if (period[j] > limit - r)
                break;
            r += period[j];
            x += slope;
        }
    }

    void begin(unsigned b, Word r, Counts &counts, std::vector<Word> *seeds) const {
        const Block &block = blocks[b];
        const unsigned span = block.end - block.start;
        mpz_class h =
            r < block.end ? block.small_powers[r] : power2mod(r - block.end, block.five_end);
        // W = 2^end * h is the ordinary integer CRT ending at r.
        const Word x = mpz_class((h << span) / block.five_start).get_ui();
        Word slope = 0;
        if (period[block.start] <= limit - r) {
            Word h_low = mpz_fdiv_ui(h.get_mpz_t(), block.five_span);
            auto product = static_cast<__uint128_t>(h_low) * block.slope_unit;
            slope = static_cast<Word>(product % block.five_span) << span;
        }
        walk(b, block.start, r, x, slope, counts, seeds);
    }

    Counts run() const {
        Counts total;
        total.add(0, 0);
        std::vector<Word> seeds;
        for (Word r : {1UL, 2UL})
            if (r <= limit) {
                total.add(1, r);
                begin(0, r, total, &seeds);
            }
        unsigned b = 0;
        while (blocks[b].start != split)
            ++b;
#pragma omp parallel
        {
            Counts local;
#pragma omp for schedule(dynamic, 1)
            for (std::size_t i = 0; i < seeds.size(); ++i)
                begin(b, seeds[i], local, nullptr);
#pragma omp critical
            total.merge(local);
        }
        return total;
    }
};

int main(int argc, char **argv) {
    if (argc != 2 && !(argc == 4 && std::string(argv[2]) == "--frontier")) {
        std::cerr << "usage: affine N [--frontier depth]\n";
        return 2;
    }
    for (int i = 1; i < argc; ++i) {
        if (i == 2)
            continue;
        const std::string input = argv[i];
        if (input.empty() || input.size() > 19 ||
            input.find_first_not_of("0123456789") != std::string::npos) {
            std::cerr << "Expected a decimal integer within range.\n";
            return 2;
        }
    }
    if (argc == 4) {
        frontier_depth = std::stoul(argv[3]);
        if (frontier_depth < 1 || frontier_depth > cap)
            return 2;
    }
    Word limit = std::stoul(argv[1]);
    if (limit > 1000000000000000000UL)
        throw std::invalid_argument("supported N <= 10^18");
    auto counts = Search(limit).run();
    if (frontier_depth) {
        std::sort(counts.frontier.begin(), counts.frontier.end());
        for (auto r : counts.frontier)
            std::cout << r << '\n';
        return 0;
    }
    std::cout << "N = " << limit << "\nsolutions m:";
    // Any exponent >= 4*cap has more than cap decimal digits. A discarded
    // ending excludes it. The program fails explicitly if the cap is reached.
    mpz_class real_power = 1;
    for (Word m = 0; m <= limit && m < 4 * cap; ++m, real_power *= 2) {
        if (real_power.get_str().find_first_of("56789") == std::string::npos)
            std::cout << ' ' << m;
    }
    std::cout << "\nunresolved at " << cap << ": " << counts.n[cap] << '\n';
    for (unsigned j = 0; j <= cap; ++j)
        if (counts.n[j])
            std::cout << "depth " << j << ": " << counts.n[j] << " least " << counts.first[j]
                      << '\n';
    return counts.n[cap] ? 1 : 0;
}
