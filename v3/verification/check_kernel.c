/* Independent check of the two-place kernel pads. Only MPFR and C11 needed.
   For a fixed branch the product times a hat has second derivative < 8.
   Compare the original 16-subinterval rule to a 128-subinterval enclosure. */
#include <assert.h>
#include <fenv.h>
#include <math.h>
#include <mpfr.h>
#include <stdio.h>
enum { M=15, N=128, DEN=100*M*N };
static mpfr_t z;
static double cosine(unsigned n) {
    mpfr_set_ui(z,n,MPFR_RNDN);
    mpfr_div_ui(z,z,DEN,MPFR_RNDN);
    mpfr_cospi(z,z,MPFR_RNDN);
    return mpfr_get_d(z,MPFR_RNDN);
}
static double g(unsigned n) {
    return fabs(1+2*(cosine(2*n)+cosine(4*n)));
}
static int hat(int k, int s, int j) {
    int t=(M*k-100*j)*N+s;
    return 100*N-(t<0?-t:t);
}
int main(void) {
    assert(fegetround()==FE_TONEAREST);
    mpfr_init2(z,160);
    double margin=1;
    int count=0;
    for (int k=0;k<100;k++) for (int i=0;i<M;i++) {
        double h[N+1];
        for (int s=0;s<=N;s++) {
            int n=(k*M+i)*N+s;
            h[s]=.25*g(n)*g(10*n);
        }
        for (int j=0;j<=M;j++) {
            if (hat(k,i*N,j)<=0 && hat(k,(i+1)*N,j)<=0) continue;
            double f[N+1];
            for (int s=0;s<=N;s++)
                f[s]=h[s]*fmax(0.,(double)hat(k,i*N+s,j)/(100*N));
            double coarse=0, fine=0;
            for (int s=1;s<N;s++) {
                double d=f[s]-((N-s)*f[0]+s*f[N])/N;
                fine=fmax(fine,d);
                if (s%(N/16)==0) coarse=fmax(coarse,d);
            }
            double reserve=coarse+.5/(240.*240.)-fine-1./(1920.*1920.);
            assert(reserve>7.6e-6);
            margin=fmin(margin,reserve);
            count++;
        }
    }
    mpfr_clear(z);
    printf("%d active intervals, minimum reserve %.12g\n",count,margin);
    assert(count==3000);
    return 0;
}
