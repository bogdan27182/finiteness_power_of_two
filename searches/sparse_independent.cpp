// Independent verifier with ordinary residues modulo 10^80. No 5-adic digit slopes.
// g++ -O3 -std=c++17 -fopenmp sparse_independent.cpp -lgmpxx -lgmp -o sparse_independent
#include <gmpxx.h>
#include <omp.h>
#include <algorithm>
#include <array>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using Word = unsigned long;
constexpr unsigned cap = 80, split = 7;
struct Node {
    mpz_class e, w;
    unsigned j, h;
    bool fresh;
};
struct Row {
    Word nodes = 0, steps = 0;
    unsigned last = 0;
    mpz_class max_e = 0;
};
struct Search {
    unsigned H;
    std::array<mpz_class, cap + 1> ten, period;
    std::array<std::array<mpz_class, 5>, cap> jump;
    explicit Search(unsigned limit) : H(limit) {
        ten[0] = 1;
        period[1] = 4;
        for (unsigned j = 1; j <= cap; ++j) {
            ten[j] = 10 * ten[j - 1];
            if (j > 1)
                period[j] = 5 * period[j - 1];
        }
        mpz_class multiplier = 16;
        for (unsigned j = 1; j < cap; ++j) {
            jump[j][0] = 1;
            for (unsigned q = 1; q <= 4; ++q)
                jump[j][q] = (jump[j][q - 1] * multiplier) % ten[cap];
            multiplier = (jump[j][4] * multiplier) % ten[cap];
        }
    }
    void visit(const Node &n, std::vector<Row> &rows, std::vector<Node> *seeds) const {
        if (n.j >= cap)
            throw std::runtime_error("unresolved at 80 places");
        if (n.j == split && seeds) {
            seeds->push_back(n);
            return;
        }
        auto &row = rows[n.h];
        if (n.fresh) {
            ++row.nodes;
            row.max_e = std::max(row.max_e, n.e);
        }
        ++row.steps;
        row.last = std::max(row.last, n.j);
        mpz_class quotient;
        mpz_fdiv_q(quotient.get_mpz_t(), n.w.get_mpz_t(), ten[n.j].get_mpz_t());
        if (mpz_fdiv_ui(quotient.get_mpz_t(), 10) <= 4)
            visit({n.e, n.w, n.j + 1, n.h, false}, rows, seeds);
        if (n.h == H)
            return;
        for (unsigned q = 1; q <= 4; ++q) {
            mpz_class w = (n.w * jump[n.j][q]) % ten[cap];
            mpz_fdiv_q(quotient.get_mpz_t(), w.get_mpz_t(), ten[n.j].get_mpz_t());
            if (mpz_fdiv_ui(quotient.get_mpz_t(), 10) <= 4)
                visit({n.e + q * period[n.j], w, n.j + 1, n.h + 1, true}, rows, seeds);
        }
    }
    void run() const {
        std::vector<Node> seeds;
        std::vector<Row> total(H + 1);
        for (unsigned r : {1U, 2U}) {
            mpz_class w, exponent = period[cap] + r, two = 2;
            mpz_powm(w.get_mpz_t(), two.get_mpz_t(), exponent.get_mpz_t(), ten[cap].get_mpz_t());
            visit({r, w, 1, 0, true}, total, &seeds);
        }
#pragma omp parallel
        {
            std::vector<Row> rows(H + 1);
#pragma omp for schedule(dynamic, 1)
            for (std::size_t i = 0; i < seeds.size(); ++i)
                visit(seeds[i], rows, nullptr);
#pragma omp critical
            for (unsigned h = 0; h <= H; ++h) {
                total[h].nodes += rows[h].nodes;
                total[h].steps += rows[h].steps;
                total[h].last = std::max(total[h].last, rows[h].last);
                total[h].max_e = std::max(total[h].max_e, rows[h].max_e);
            }
        }
        for (unsigned h = 0; h <= H; ++h)
            std::cout << "h=" << h << " nodes=" << total[h].nodes
                      << " evaluations=" << total[h].steps << " last_position=" << total[h].last
                      << " max_partial_exponent=" << total[h].max_e << '\n';
        // Every m>=320 has more than 80 digits. All its possible prefixes were exhausted.
        std::cout << "solutions:";
        mpz_class real = 1;
        for (unsigned m = 0; m < 4 * cap; ++m, real *= 2) {
            unsigned weight = 0;
            for (unsigned n = m / 4; n; n /= 5)
                if (n % 5)
                    ++weight;
            if (weight <= H && real.get_str().find_first_of("56789") == std::string::npos)
                std::cout << ' ' << m;
        }
        std::cout << '\n';
    }
};
int main(int argc, char **argv) {
    if (argc != 2)
        return 2;
    for (int i = 1; i < argc; ++i) {
        const std::string input = argv[i];
        if (input.empty() || input.size() > 2 ||
            input.find_first_not_of("0123456789") != std::string::npos) {
            std::cerr << "Expected a decimal integer within range.\n";
            return 2;
        }
    }
    unsigned h = std::stoul(argv[1]);
    if (h > 16)
        return 2;
    Search(h).run();
}
