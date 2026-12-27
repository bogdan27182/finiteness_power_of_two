#!/usr/bin/env bash
# Execute from verification. Keep published results unchanged.
set -euo pipefail
export LC_ALL=C
export OMP_NUM_THREADS=${OMP_NUM_THREADS:-20}
mkdir -p rerun
run_test() {
    local output=$1
    shift
    printf 'Running %s\n' "$*"
    "$@" > "rerun/$output.partial"
    mv "rerun/$output.partial" "rerun/$output"
}
run_moments() {
    run_test fine.out build/cert_disc
    run_test phi_zero.out build/certify_phi_zero 25
    run_test pair.out build/pair 12 135
    run_test phi_ten.out build/condition 10 54 7 6
    run_test abs35.out build/abs_moment m6_mean.poly 15625 10 350
    run_test spline5.log build/spline 5 18 400 3125 16 3
    run_test digit_cert.out build/digit_cert 1 11
    run_test mu_corr.out build/mu_corr 10 8
    run_test phi_corr.out build/phi_corr 10 54
    build/check_results rerun moments
}
uniform_digits() {
    build/check_last_cone sweep 4.66999 6
    local i=0 r
    for r in 6 6 6 9 7; do
        build/check_last_cone "$r" 7 "$((103192+390625*i))" 16 4.66999
        i=$((i+1))
    done
}
digit_refinements() {
    local lam iterations row
    while read -r lam iterations; do
        row=$(build/check_last_cone 7 6 "$lam" "$iterations" | tail -1)
        printf 'q=6 lam=%s: %s\n' "$lam" "$row"
    done <refinements.txt
}
weighted_one_more() {
    build/weighted_one m6_mean.poly 4 3 58192
    build/weighted_one m6_mean.poly 3 2 25063 36937 46358 15108 53188
}
run_slopes() {
    run_test check_last_cone.out uniform_digits
    run_test sweep430.out build/check_last_cone sweep 4.430 5
    run_test refinements.out digit_refinements
    run_test exact.out build/weighted_all m6_mean.poly 5.316 3
    run_test weighted_zero.out build/weighted_zero m6_mean.poly \
        303 4633 367 3367 3303 1897 2758 7353 947 2053 2083 2822 \
        4228 5178 5208 5242 5542 6428 6492 7022 7258 7417
    run_test cert_q1_25067.log build/weighted_one m6_mean.poly 4 3 25067
    run_test cert_q1_6cones.log weighted_one_more
    run_test cert_q1_warm9.log build/weighted_fine m6_mean.poly 1 4 3 3 \
        11317 56317 68187 56313 26942 8808 71942 31937 76942
    run_test cert_q1_extra.log build/weighted_fine m6_mean.poly 1 4 3 3 43817 30063 68183 8812
    run_test cert_q2_A.log build/weighted_fine m6_mean.poly 2 4 3 3 103192 214442 25063
    run_test cert_q2_B.log build/weighted_fine m6_mean.poly 2 4 3 3 136317 25067 103188 193187
    run_test cert_q2_C.log build/weighted_fine m6_mean.poly 2 8 3 3 103192 214442
    run_test cert_q2_D.log build/weighted_fine m6_mean.poly 2 4 3 3 124483 327608
    run_test cert_q2_E.log build/weighted_fine m6_mean.poly 2 8 5 5 103192
    build/check_results rerun slopes
    build/verify_cover rerun
    build/check_five
}
case "${1:-}" in
    moments) run_moments ;;
    slopes) run_slopes ;;
    *) echo 'Use make moments or make slopes from the verification directory.' >&2; exit 2 ;;
esac
