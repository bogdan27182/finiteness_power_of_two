/* Carry comparison and mean of the lifted digit product. */
#include <assert.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <mpfr.h>

typedef struct { double lo, hi; } I;
static double down(double x) { return nextafter(x, -INFINITY); }
static double up(double x) { return nextafter(x, INFINITY); }
static inline I exact(double x) { return (I){x,x}; }
static inline I dec(double x) { return (I){down(x),up(x)}; }
static inline I add(I a, I b) { return (I){down(a.lo+b.lo),up(a.hi+b.hi)}; }
static inline I sub(I a, I b) { return (I){down(a.lo-b.hi),up(a.hi-b.lo)}; }
static inline I mul(I a, I b) {
    double x=a.lo*b.lo, y=a.lo*b.hi, z=a.hi*b.lo, w=a.hi*b.hi;
    return (I){down(fmin(fmin(x,y),fmin(z,w))),up(fmax(fmax(x,y),fmax(z,w)))};
}
static inline I ratio(I a, I b) {
    assert(b.lo>0);
    return mul(a,(I){down(1/b.hi),up(1/b.lo)});
}
static inline I times(double n, I a) { return mul(exact(n),a); }
static inline I square(I a) { return mul(a,a); }
static mpfr_t z;
typedef int (*unary)(mpfr_ptr, mpfr_srcptr, mpfr_rnd_t);
static inline I increasing(I a, unary fn) {
    mpfr_set_d(z,a.lo,MPFR_RNDN);
    fn(z,z,MPFR_RNDD);
    double l=mpfr_get_d(z,MPFR_RNDD);
    mpfr_set_d(z,a.hi,MPFR_RNDN);
    fn(z,z,MPFR_RNDU);
    return (I){l,mpfr_get_d(z,MPFR_RNDU)};
}
static inline I ln(I a) { assert(a.lo>0); return increasing(a,mpfr_log); }
static inline I power(I a, I b) { return increasing(mul(b,ln(a)),mpfr_exp); }
static void show(const char *s, I a) {
    assert(isfinite(a.lo) && isfinite(a.hi) && a.hi>=a.lo);
    printf("%-23s [%.15g, %.15g]\n",s,down(a.lo-1e-12),up(a.hi+1e-12));
}
/* Exact positive-vector test for the number of words in each carry.
   The ratio comparison uses integers, including after any rescaling. */
static void check_carries(void) {
    const unsigned R=1u<<22, mask=R-1;
    unsigned inv=(R+1)/5;
    assert((5*inv&mask)==1);
    uint64_t *v=malloc(R*sizeof(*v)), *u=malloc(R*sizeof(*u));
    assert(v && u);
    for(unsigned b=0;b<R;b++) v[b]=1;
    unsigned it;
    for(it=1;it<=80;it++) {
        unsigned long long largest=0;
        int fail=0;
        for(unsigned b=0;b<R;b++) {
            uint64_t best=0;
            for(unsigned beta=0;beta<2;beta++) {
                uint64_t s=0;
                for(unsigned d=b%2;d<=4;d+=2) {
                    unsigned next=(((b+beta*R+2*R-d)/2)*inv)&mask;
                    s+=v[next];
                }
                if(s>best) best=s;
            }
            u[b]=best;
            if(best>largest) largest=best;
            if((__uint128_t)best*1000000>(__uint128_t)v[b]*2500001) fail=1;
        }
        if(!fail) break;
        if(largest>((uint64_t)1<<58))
            for(unsigned b=0;b<R;b++) u[b]=(u[b]+15)/16;
        uint64_t *tmp=v; v=u; u=tmp;
    }
    assert(it<=80);
    printf("Carry test  R=%u  step=%u  all ratios <= 2500001/1000000\n",R,it);
    free(u); free(v);
}

/* Bound the cosine at the exact rational argument. The 160-bit division
   rounds a number below 5. The error after cos(pi*x) is below 2^-150. */
static inline I cosine(unsigned n, unsigned d) {
    mpfr_set_ui(z,n,MPFR_RNDN);
    mpfr_div_ui(z,z,d,MPFR_RNDN);
    mpfr_cospi(z,z,MPFR_RNDN);
    return (I){down(mpfr_get_d(z,MPFR_RNDD)-0x1p-140),
               up(mpfr_get_d(z,MPFR_RNDU)+0x1p-140)};
}
static inline I f(I x) {
    I w=mul(x,sub(exact(1),x));
    return add(exact(1),mul(w,add(dec(.63435),mul(dec(.0886),w))));
}
static void check_transfer(void) {
    const unsigned N=8192;
    double lo=2,hi=0;
    for(unsigned i=0;i<=N;i++) {
        I t=exact(0);
        for(unsigned j=0;j<10;j++) {
            unsigned m=j*N+i;
            I g=add(exact(1),times(2,add(cosine(2*m,10*N),cosine(4*m,10*N))));
            I absolute={fmax(0,fmax(g.lo,-g.hi)),fmax(-g.lo,g.hi)};
            t=add(t,mul(absolute,f(ratio(exact(m),exact(10*N)))));
        }
        t=ratio(t,exact(10));
        if(i==0 || i==N/4 || i==N/2)
            show(i==0?"Tf(0)":(i==N/4?"Tf(1/4)":"Tf(1/2)"),t);
        I r=ratio(t,f(exact((double)i/N)));
        lo=fmin(lo,r.lo);
        hi=fmax(hi,r.hi);
    }
    /* On each branch |g| has fixed sign before taking absolute values.
       For x -> |g((j+x)/10)| the derivative bounds are 3.78 and 3.95.
       For f((j+x)/10) use 1.17, .068 and .015. Thus |D^2(Tf)| < 5.22.
       For 0<=c<=2, |D^2(Tf-c f)| < 9. Linear interpolation and f>=1
       extend the two endpoint inequalities with loss 9/(8*N^2). */
    assert(0<lo && hi<2);
    I enclosure={down(lo-9.0/(8*N*N)),up(hi+9.0/(8*N*N))};
    show("Tf/f on [0,1]",enclosure);
    assert(enclosure.lo>dec(1.582138).hi && enclosure.hi<dec(1.582161).lo);
}
int main(void) {
    mpfr_init2(z,160);
    check_carries();
    check_transfer();
    mpfr_clear(z);
    mpfr_free_cache();
    return 0;
}
