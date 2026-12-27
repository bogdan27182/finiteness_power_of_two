/* Fourier mass in each binary carry of the exact absolute digit product.
   Needs IEEE binary64, MPFR 4.2, round-to-nearest and no fast math. */
#include <assert.h>
#include <fenv.h>
#include <math.h>
#include <mpfr.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>

enum { CUT=1600 };

static void make_digit(double *g) {
    mpfr_t z,pi,sum,d;
    mpfr_inits2(160,z,pi,sum,d,(mpfr_ptr)0);
    mpfr_const_pi(pi,MPFR_RNDN);
    for(int k=0;k<=CUT;k++){
        mpfr_set_ui(sum,k<=2,MPFR_RNDN);
        for(int r=k-2;r<=k+2;r++){
            if(!r){
                mpfr_set_ui(d,4,MPFR_RNDN);
                mpfr_div_ui(d,d,5,MPFR_RNDN);
            }else{
                mpfr_set_si(z,4*r,MPFR_RNDN);
                mpfr_div_ui(z,z,5,MPFR_RNDN);
                mpfr_sinpi(d,z,MPFR_RNDN);
                mpfr_div_ui(z,z,2,MPFR_RNDN);
                mpfr_sinpi(z,z,MPFR_RNDN);
                mpfr_sub(d,d,z,MPFR_RNDN);
                mpfr_mul_ui(d,d,2,MPFR_RNDN);
                mpfr_div_si(d,d,r,MPFR_RNDN);
                mpfr_div(d,d,pi,MPFR_RNDN);
            }
            mpfr_sub(sum,sum,d,MPFR_RNDN);
        }
        g[k]=mpfr_get_d(sum,MPFR_RNDN);
        assert(fabs(g[k])<2);
    }
    mpfr_clears(z,pi,sum,d,(mpfr_ptr)0);
}
static double max_carry(const double *p,int n,int mod){
    double bins[10]={p[0]};
    assert(p[0]>0 && mod<=10);
    for(int k=1;k<=n;k++){
        bins[k%mod]+=fabs(p[k]);
        bins[(mod-k%mod)%mod]+=fabs(p[k]);
    }
    double v=bins[0];for(int c=1;c<mod;c++)v=fmax(v,bins[c]);
    return v;
}

int main(void){
    assert(fegetround()==FE_TONEAREST);
    double g[CUT+1];
    make_digit(g);
    double eps=8.0/(CUT-1)+1e-9;
    double W1=max_carry(g,CUT,2)+1e-9;
    double Z=max_carry(g,CUT,10)+eps+1e-9;
    printf("cut=%d W1<=%.8f ten<=%.8f\n",CUT,W1+eps,Z);
    assert(W1+eps<3.32 && Z<1.81);
    return 0;
}
