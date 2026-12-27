/* Interval arithmetic for the most-steps exponent. */
#define main subsqrt_main
#include "check_subsqrt.c"
#undef main
static const I one={1,1},five={5,5};
int main(void) {
    mpfr_init2(z,160);
    I sigma=dec(3.84476),r=dec(2.500001),p=dec(3.3126);
    assert(mul(r,dec(1.5379)).hi<sigma.lo);
    I balance=times(5,power(ratio(sigma,square(r)),p));
    I eta=power(balance,ratio(exact(80),exact(59)));
    I expnt=ratio(sub(times(2,mul(p,ln(r))),ln(five)),mul(sub(times(2,p),one),ln(five)));
    show("exception base",eta);
    show("exponent",expnt);
    assert(eta.hi<dec(.999921).lo && expnt.hi<dec(.492761736).lo);
    mpfr_clear(z);mpfr_free_cache();return 0;
}
