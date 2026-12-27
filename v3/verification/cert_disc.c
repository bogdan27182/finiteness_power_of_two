/* Outward upper bound for the interpolation rates in Appendix A.
   C11 with -O3 -march=native -ffp-contract=off -fopenmp and no fast math. */
#include <assert.h>
#include <fenv.h>
#include <math.h>
#include <mpfr.h>
#include <omp.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#ifndef ANG
#define ANG 6400
#endif
#ifndef GRID
#define GRID 600
#endif
#ifndef K
#define K 16
#endif
enum {N=1<<K, M=ANG, B=GRID, A=19*(M/40)};
_Static_assert(M%40==0 && M>=400 && K>=5 && K<=22 && B>=100 && B<=5000,"mesh");
typedef struct {double r,i;} P;
static const double u[8][2]={
{.06994,.24970},{-.00240,-.06588},{-.02587,-.07310},{.00022,.03780},
{.01733,.04206},{-.00044,-.02786},{-.01344,-.02810},{.00376,.02750}};
static P coeff[M+1][5];
static double sq[M+1][5],F[10*B+1][5],C[N],bound[M],errors[M];
static double angular;

static double trig(int p,int q,int mode){
    mpfr_t z;
    mpfr_init2(z,160);
    mpfr_set_si(z,p,MPFR_RNDN);
    mpfr_div_ui(z,z,q,MPFR_RNDN);
    if(mode==0)mpfr_cospi(z,z,MPFR_RNDN);else mpfr_sinpi(z,z,MPFR_RNDN);
    double r=mpfr_get_d(z,MPFR_RNDN);mpfr_clear(z);return r;
}
static void setup(void){
    angular=130./((double)M*M)+1.e-9;
    #pragma omp parallel for schedule(static)
    for(int h=0;h<=M;h++){
        P *b=coeff[h];
        for(int k=0;k<8;k++){
            double x=trig(h*(k+1),M,0),y=trig(h*(k+1),M,1);
            for(int j=0;j<2;j++){
                b[4-j].r+=u[k][j]*x;b[4-j].i+=u[k][j]*y;
            }
        }
        b[0]=(P){1,0};
        for(int j=1;j<=2;j++)b[j]=(P){1-b[5-j].r,-b[5-j].i};
        for(int j=0;j<=4;j++)sq[h][j]=(j?2.:1.)*(b[j].r*b[j].r+b[j].i*b[j].i);
    }
    #pragma omp parallel for schedule(static)
    for(int i=0;i<=10*B;i++)
        for(int j=0;j<=4;j++)F[i][j]=(j?2.:1.)*trig(2*i*j,10*B,0);
    #pragma omp parallel for schedule(static)
    for(int i=0;i<N;i++)C[i]=trig(2*i,N,0);
}
static double op(const double *v,const double *g,int a){
    double s=0.;
    for(int i=0;i<10;i++){
        int r=a+i*B,m=r/10;
        double q=(10-r%10)*v[m];
        if(m<B)q+=(r%10)*v[m+1];
        s+=g[r]*q;
    }
    return .01*s;
}
static void first(int h){
    double v[B+1],w[B+1],g[2][10*B+1];
    for(int i=0;i<=B;i++)v[i]=1;
    for(int b=0;b<2;b++){
        P *c=coeff[h+b];
        for(int m=0;m<=10*B;m++){
            double x=0,y=0;
            for(int j=0;j<=4;j++){x+=F[m][j]*c[j].r;y+=F[m][j]*c[j].i;}
            g[b][m]=sqrt(x*x+y*y);
        }
    }
    for(int k=0;k<16;k++){
        for(int i=0;i<=B;i++)w[i]=op(v,g[0],i)+op(v,g[1],i);
        for(int i=0;i<=B;i++)v[i]=w[i]/w[0];
    }
    double mu=0.,d=0.;
    for(int i=0;i<=B;i++){
        assert(.05<v[i]&&v[i]<5.);
        mu=fmax(mu,v[i]);
        if(i>0)d=fmax(d,B*fabs(v[i]-v[i-1]));
    }
    double add=mu*angular+(5000*mu+500*d)/(800.*B*B)+1.e-8,t=0.;
    for(int i=0;i<=B;i++)for(int b=0;b<2;b++)t=fmax(t,(op(v,g[b],i)+add)/v[i]);
    bound[h]=t+1.e-8;
}
static void second(int h,double *V){
    double lo=1e6,hi=0;
    for(int i=h;i<=h+1;i++){
        double t=0;for(int j=0;j<=4;j++)t+=sq[i][j];
        hi=fmax(hi,t);lo=fmin(lo,t);
    }
    hi+=angular;lo-=angular;
    assert(lo>1 && hi<12);
    const double *a=sq[h],*b=sq[h+1];V[0]=1.;
    for(int step=N/2;step>0;step/=2){
        for(int j=step;j<N;j+=2*step){
            double x=a[0],y=b[0];
            for(int d=1;d<=4;d++){
                double v=C[d*j%N];x+=a[d]*v;y+=b[d]*v;
            }
            double g=(fmax(fabs(x),fabs(y))+angular)/lo;
            V[j]=g*V[10*j%N];
        }
    }
    double eps=0;
    for(int i=1;i<N;i+=2)eps+=V[i];
    eps=eps*(1+1e-8)+1e-10;
    assert(eps<.05);
    errors[h]=eps;
    bound[h]=sqrt(.5*hi*(1.+eps))+1e-8;
}
static void report(int a,int b){
    mpfr_t S,T;
    mpfr_inits2(160,S,T,(mpfr_ptr)0);
    mpfr_set_zero(S,0);
    double lo=10.,hi=0.,err=0.;
    for(int h=a;h<b;h++){
        double x=bound[h];assert(x>0 && isfinite(x));
        lo=fmin(lo,x);hi=fmax(hi,x);err=fmax(err,errors[h]);
        mpfr_set_d(T,x,MPFR_RNDU);mpfr_log(T,T,MPFR_RNDU);
        mpfr_add(S,S,T,MPFR_RNDU);
    }
    mpfr_div_ui(S,S,b-a,MPFR_RNDU);mpfr_exp(S,S,MPFR_RNDU);
    printf("cells [%d,%d) min %.8f max %.8f eps %.9g ",a,b,lo,hi,err);
    mpfr_printf("geometric mean <= %.13RUf\n",S);
    mpfr_clears(S,T,(mpfr_ptr)0);
}
int main(void){
    assert(fegetround()==FE_TONEAREST);
    printf("M %d B %d renewal %d cut %d/%d\n",M,B,K,A,M);
    setup();
    #pragma omp parallel
    {
        double *v=malloc(N*sizeof(double));assert(v);
        #pragma omp for schedule(dynamic)
        for(int h=0;h<M;h++){if(h<A)first(h);else second(h,v);}
        free(v);
    }
    report(0,A);report(A,M);report(0,M);return 0;
}
