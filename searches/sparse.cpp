// g++ -O3 -std=c++17 -fopenmp sparse.cpp -lgmpxx -lgmp -o sparse
// All exponents with at most H nonzero period-coordinate digits are covered.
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
constexpr unsigned cap = 192, block = 8;
struct Row {
    Word nodes = 0, evaluations = 0;
    unsigned last = 0;
    mpz_class largest = 0;
};
struct Result {
    std::vector<Row> rows;
    std::vector<mpz_class> solutions;
    explicit Result(unsigned h) : rows(h + 1) {}
    void merge(const Result &other) {
        solutions.insert(solutions.end(), other.solutions.begin(), other.solutions.end());
        for (std::size_t i = 0; i < rows.size(); ++i) {
            auto &a = rows[i];
            const auto &b = other.rows[i];
            a.nodes += b.nodes;
            a.evaluations += b.evaluations;
            a.last = std::max(a.last, b.last);
            a.largest = std::max(a.largest, b.largest);
        }
    }
};
struct Seed {
    mpz_class exponent;
    unsigned j;
};
struct Search {
    unsigned H;
    std::array<mpz_class, cap + 1> five, period;
    explicit Search(unsigned h) : H(h) {
        five[0] = 1;
        for (unsigned j = 1; j <= cap; ++j) {
            period[j] = 4 * five[j - 1];
            five[j] = 5 * five[j - 1];
        }
    }
    // The block-sized quotient of the canonical CRT ending is an ordinary
    // integer in [0,10^block). Negative exponents use inverses modulo 5^end.
    Word upper(const mpz_class &e, unsigned j) const {
        const unsigned end = j + block;
        if (end > cap)
            throw std::runtime_error("unresolved node at implementation cap");
        mpz_class h, power = e - end;
        const mpz_class two = 2;
        mpz_powm(h.get_mpz_t(), two.get_mpz_t(), power.get_mpz_t(), five[end].get_mpz_t());
        return mpz_class((h << block) / five[j]).get_ui();
    }
    void visit(const mpz_class &e, unsigned j, unsigned h, Result &res,
               std::vector<Seed> *seeds) const {
        if (seeds && h == 4) {
            seeds->push_back({e, j});
            return;
        }
        auto &row = res.rows[h];
        ++row.nodes;
        row.largest = std::max(row.largest, e);
        unsigned root = mpz_fdiv_ui(e.get_mpz_t(), 4);
        constexpr unsigned slopes[] = {8, 6, 2, 4};
        for (;;) {
            Word x = upper(e, j);
            for (unsigned i = 0; i < block; ++i, ++j, x /= 10) {
                ++row.evaluations;
                row.last = std::max(row.last, j);
                unsigned digit = x % 10;
                if (h < H) {
                    unsigned step = slopes[(root - j) & 3];
                    for (unsigned q = 1; q <= 4; ++q)
                        if ((digit + q * step) % 10 <= 4)
                            visit(e + q * period[j], j + 1, h + 1, res, seeds);
                }
                if (digit >= 5) {
                    if (e == j)
                        res.solutions.push_back(e);
                    return;
                }
                if (e <= j)
                    throw std::logic_error("integer did not exit at its forced digit 5");
            }
        }
    }
    Result run() const {
        Result total(H);
        std::vector<Seed> seeds;
        for (unsigned e : {1U, 2U})
            visit(mpz_class(e), 1, 0, total, &seeds);
#pragma omp parallel
        {
            Result local(H);
#pragma omp for schedule(dynamic, 1)
            for (std::size_t i = 0; i < seeds.size(); ++i)
                visit(seeds[i].exponent, seeds[i].j, 4, local, nullptr);
#pragma omp critical
            total.merge(local);
        }
        total.solutions.push_back(0);
        std::sort(total.solutions.begin(), total.solutions.end());
        return total;
    }
};
int main(int argc, char **argv) {
    if (argc != 2) {
        std::cerr << "usage: sparse H\n";
        return 2;
    }
    for (int i = 1; i < argc; ++i) {
        const std::string input = argv[i];
        if (input.empty() || input.size() > 2 ||
            input.find_first_not_of("0123456789") != std::string::npos) {
            std::cerr << "Expected a decimal integer within range.\n";
            return 2;
        }
    }
    auto H = std::stoul(argv[1]);
    if (H > 16) {
        std::cerr << "supported H=0..16\n";
        return 2;
    }
    auto result = Search(H).run();
    for (unsigned h = 0; h <= H; ++h) {
        const auto &row = result.rows[h];
        std::cout << "h=" << h << " nodes=" << row.nodes << " evaluations=" << row.evaluations
                  << " last_position=" << row.last << " max_partial_exponent=" << row.largest
                  << '\n';
    }
    std::cout << "solutions:";
    for (const auto &e : result.solutions)
        std::cout << ' ' << e;
    std::cout << '\n';
}
