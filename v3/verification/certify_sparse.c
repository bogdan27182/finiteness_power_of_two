/* gcc -O3 -march=native -ffp-contract=off -fopenmp certify_sparse.c -lmpfr -lgmp -lm -o certify_sparse
   ./certify_sparse coeffs.txt grid_bits renewal_depth [certificate.txt]
   The checker first repairs local deficits, then rechecks the resulting
   coefficients independently. The final uniform correction is positive.
   The floating point guards for this checker are explained in Appendix C. */
#include <assert.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <fenv.h>
#include <float.h>
#include <mpfr.h>
#include <omp.h>
typedef struct { double r,i; } Pair;
static Pair product(Pair p,Pair q) {
    return (Pair){p.r*q.r-p.i*q.i,p.r*q.i+p.i*q.r};
}
static Pair unit(unsigned j,unsigned n,mpfr_t t) {
    mpfr_set_ui(t,2*j,MPFR_RNDN);
    mpfr_div_ui(t,t,n,MPFR_RNDN);
    mpfr_cospi(t,t,MPFR_RNDN);
    double r=mpfr_get_d(t,MPFR_RNDN);
    mpfr_set_ui(t,2*j,MPFR_RNDN);
    mpfr_div_ui(t,t,n,MPFR_RNDN);
    mpfr_sinpi(t,t,MPFR_RNDN);
    return (Pair){r,mpfr_get_d(t,MPFR_RNDN)};
}
static unsigned reverse(unsigned x,int bits) {
    unsigned v=0;
    for(int k=0;k<bits;k++) {v=2*v+(x&1); x>>=1;}
    return v;
}
static void fft(Pair *a,unsigned n) {
    Pair *w=malloc((n/2)*sizeof(Pair));
    Pair *lo=malloc(4096*sizeof(Pair)),*hi=malloc((n/4096+1)*sizeof(Pair));
    assert(w && lo && hi);
    mpfr_t z;
    mpfr_init2(z,160);
    for(unsigned j=0;j<4096;j++) lo[j]=unit(j,n,z);
    for(unsigned j=0;j<=n/4096;j++) hi[j]=unit(4096*j,n,z);
    mpfr_clear(z);
    for(unsigned h=1;h<n;h*=2) {
        unsigned s=n/(2*h);
        #pragma omp parallel for schedule(static)
        for(unsigned j=0;j<h;j++) {
            unsigned k=j*s;
            w[j]=product(lo[k&4095],hi[k>>12]);
        }
        #pragma omp parallel for schedule(static)
        for (unsigned block=0;block<n/2;block+=4096) {
            unsigned end=block+4096;
            for(unsigned k=block;k<end;k++) {
                unsigned j=k&(h-1),i=2*k-j;
                Pair b=product(w[j],a[i+h]),p=a[i];
                a[i]=(Pair){p.r+b.r,p.i+b.i};
                a[i+h]=(Pair){p.r-b.r,p.i-b.i};
            }
        }
    }
    free(w); free(lo); free(hi);
}
static double cover(double *c,int K,int m,int bits,double W,int repair) {
    unsigned n=1u<<bits;
    assert(2u*K<n);
    unsigned sub=1,shift=0;
    while (sub<2u*K) {sub*=2; shift++;}
    assert(n%sub==0 && sub>=8192 && n>=2*sub);
    double *deficit=repair?calloc(sub,sizeof(double)):NULL;
    double err=1e-10*(W+1+pow(5,m));
    double D=6.284*K/n, bound=5.0/192*(W+pow(5,m)+1)*D*D*D*D;
    Pair *a=calloc(n,sizeof(Pair)); assert(a);
    a[0].r=c[0];
    for(int j=1;j<K;j++) a[reverse(j,bits)].r=a[reverse(n-j,bits)].r=c[j];
    int total=1;
    for(int j=0;j<m;j++) total*=5;
    for(int j=0;j<total;j++) {
        int f=0,u=j;
        for(int k=0;k<m;k++){ f=10*f+u%5-2; u/=5; }
        unsigned p=reverse((n+f)&(n-1),bits);
        assert(a[p].i==0);
        a[p].i=1;
    }
    fft(a,n);
    double worst=1e100;
    #pragma omp parallel for reduction(min:worst) schedule(static)
    for(unsigned center=0;center<sub;center++) {
      double local=1e100;
      unsigned half=n/(2*sub);
      for(unsigned e=0;e<2*half;e++) {
        unsigned j=(2*half*center+e-half)&(n-1);
        Pair u=a[(j-1)&(n-1)],v=a[j],w=a[(j+1)&(n-1)],z=a[(j+2)&(n-1)];
        for(int sign=-1;sign<=1;sign+=2) {
            double x0=u.r+sign*u.i,x1=v.r+sign*v.i,x2=w.r+sign*w.i,x3=z.r+sign*z.i;
            double peak=fmax(0,fmax(x0-2*x1+x2,x1-2*x2+x3));
            double margin=fmin(x1,x2)-peak/8;
            if(margin<local) local=margin;
        }
      }
      if(local<worst) worst=local;
      if(repair) deficit[center]=1.25*fmax(0,bound+err-local);
    }
    free(a);
    double bump=fmax(0,bound+err-worst)+1e-8;
    printf("m=%d bits=%d grid_lower=%.10g curvature=%.10g guard=%.10g bump=%.10g\n",
           m,bits,worst,bound,err,bump);
    if(repair) {
        Pair *p=calloc(sub,sizeof(Pair)); assert(p);
        for(unsigned j=0;j<sub;j++)
            p[reverse(j,shift)].r=fmax(deficit[j],deficit[(sub-j)&(sub-1)]);
        fft(p,sub);
        for(int j=0;j<K;j++) c[j]+=p[j].r*(1.0-(double)j/K)/K;
        free(p);free(deficit);
    }
    return bump;
}
static double renewal(const double *c,int K,int m,int d,double W) {
    int bits=m*d; unsigned n=1u<<bits;
    assert(2u*K<n);
    Pair *a=calloc(n,sizeof(Pair)); assert(a);
    a[0].r=c[0];
    for(int j=1;j<K;j++) {
        a[reverse(j,bits)].r=a[reverse(n-j,bits)].r=fabs(c[j]);
    }
    fft(a,n);
    double *v=malloc(n*sizeof(double)); assert(v);
    #pragma omp parallel for schedule(static)
    for(unsigned j=0;j<n;j++) v[j]=fmin(1.0,(fabs(a[j].r)/W)+1e-10);
    free(a);
    double sum=0;
    unsigned mask=(1u<<m)-1;
    #pragma omp parallel for reduction(+:sum) schedule(static)
    for(unsigned j=1;j<n;j++) {
        if((j&mask)==0) continue;
        unsigned k=j;
        double p=1;
        for (int l=0;l<d;l++) {p*=v[k]; k=(k*K)&(n-1);}
        sum+=p;
    }
    free(v);
    return sum*(1+1e-6)+1e-12;
}
int main(int argc,char **argv) {
    assert(argc>=4 && fegetround()==FE_TONEAREST && LDBL_MANT_DIG>=64);
    double t0=omp_get_wtime();
    int bits=atoi(argv[2]),d=atoi(argv[3]),m,count,K=1;
    FILE *f=fopen(argv[1],"r"); assert(f);
    assert(fscanf(f,"%d%d",&m,&count)==2 && 2<=m && m<=6);
    assert(bits>=14 && bits<=29 && 14<=m*d && m*d<=29);
    for(int i=0;i<m;i++) K*=10;
    double *c=calloc(K,sizeof(double)); assert(c);
    long double mass=0;
    int prev=-1;
    for(int i=0;i<count;i++) {
        int j; double x;
        assert(fscanf(f,"%d%lf",&j,&x)==2 && j>prev && j<K && isfinite(x));
        c[j]=x; mass+=(j?2:1)*fabsl(x); prev=j;
    }
    fclose(f);
    assert(c[0]>0 && mass>1 && mass<1e6);
    cover(c,K,m,bits,(double)mass,1);
    mass=c[0]; count=1;
    for(int k=1;k<K;k++) {
        if(c[k]!=0) count++;
        mass+=2*fabsl(c[k]);
    }
    double bump=cover(c,K,m,bits,(double)mass,0);
    fflush(stdout);
    mass-=c[0]; c[0]+=bump; mass+=c[0];
    double W=(double)mass;
    double eps=renewal(c,K,m,d,W);
    printf("c0=%.15g W=%.15g d=%d eps<=%.11g\n",c[0],W,d,eps);
    printf("c0root=%.11f Wroot=%.11f rhoroot=%.11f elapsed=%.2f\n",
           pow(c[0],1.0/m),pow(W,1.0/m),.5*pow(W*(1+eps),1.0/m),omp_get_wtime()-t0);
    if(argc>4) {
        FILE *out=fopen(argv[4],"w"); assert(out);
        fprintf(out,"%d %d\n",m,count);
        for(int j=0;j<K;j++) if(c[j]!=0) fprintf(out,"%d %.17g\n",j,c[j]);
        fclose(out);
    }
    free(c);
    return 0;
}
