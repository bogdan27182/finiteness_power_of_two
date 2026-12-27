/* Conditional integer-shift moments of Phi with one-place transitions. */
#include <assert.h>
#include <fenv.h>
#include <math.h>
#include <mpfr.h>
#include <omp.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#ifndef GRID
#define GRID 40
#endif
enum { B=GRID, S=B+1 };
static double H[10][S];
static double cosine(int k,mpfr_t t){
    mpfr_set_si(t,k,MPFR_RNDN);
    mpfr_div_ui(t,t,10*B,MPFR_RNDN);
    mpfr_cospi(t,t,MPFR_RNDN);
    return mpfr_get_d(t,MPFR_RNDN);
}
static void setup(void){
    mpfr_t t;
    mpfr_init2(t,160);
    for(int k=0;k<10;k++)for(int x=0;x<=B;x++){
        int a=k*B+x;
        H[k][x]=fabs(0.5+cosine(2*a,t)+cosine(4*a,t))+1e-12;
    }
    mpfr_clear(t);
}
static inline double guard(double y,double z){
    return (1.98*fmax(y,z)+0.378*B*fabs(y-z))/(8.0*B*B);
}
static inline void fill(double *restrict out,const double *restrict v,int k){
    const double *p=v+k*(B/10);
    double last=0;
    for(int i=0;i<B/10;i++){
        double y=p[i],z=p[i+1],g=guard(y,z);
        int j=i*10;
        out[j]=y*H[k][j]+fmax(g,last);
        #pragma omp simd
        for(int t=1;t<10;t++)
            out[j+t]=(y*(10-t)+z*t)*0.1*H[k][j+t]+g;
        last=g;
    }
    out[B]=p[B/10]*H[k][B]+last;
}
static inline double powerq(double x,int n){
    double p=x*x;
    if(n==4)return p;
    if(n==5)return p*sqrt(x);
    if(n==6)return p*x;
    if(n==7)return p*x*sqrt(x);
    if(n==8)return p*p;
    if(n==12)return p*p*p;
    return p*p*x;
}
static void run(int h,int n,int count){
    int q=1;for(int k=0;k<h;k++)q*=5;
    int m=q/5;
    size_t cells=(size_t)q*S;
    double *v=malloc(cells*sizeof(double)),*out=malloc(cells*sizeof(double));
    assert(v && out);
    double t0=omp_get_wtime(),best=1e40;
    #pragma omp parallel for schedule(static)
    for(size_t j=0;j<cells;j++)v[j]=1;
    printf("h=%d B=%d q=%.1f rows=%zu\n",h,B,n*.5,cells);
    for(int step=1;step<=count;step++){
        double mx=0,lo=1e40,hi=0;
        #pragma omp parallel for schedule(static) reduction(max:mx,hi) reduction(min:lo)
        for(int a=0;a<q;a++){
            double r[S]={0};
            int k=a%5;
            for(int d=0;d<5;d++){
                int x=a/5+d*m;
                int u=(x%2?x+q:x)/2;
                int w=u+(q-1)/2;
                if(w>=q)w-=q;
                double left[S],right[S];
                fill(left,v+(size_t)u*S,k);
                fill(right,v+(size_t)w*S,k+5);
                #pragma omp simd
                for(int l=0;l<=B;l++)
                    r[l]+=powerq(left[l]+right[l],n);
            }
            size_t j=(size_t)a*S;
            for(int i=0;i<=B;i++){
                double curr=v[j+i];
                lo=fmin(lo,curr);hi=fmax(hi,curr);
                mx=fmax(mx,r[i]*.2/powerq(curr,n));
                out[j+i]=r[i]*.2;
            }
        }
        assert(lo>1e-14 && hi<1e14 && mx>0 && isfinite(mx));
        best=fmin(best,mx*1.00000001);
        if(step==count || step%10==0 || step==1){
            printf("  step=%d best=%.12g root=%.12g min=%.3g max=%.3g time=%.2f\n",step,best,pow(best,2./n),lo,hi,omp_get_wtime()-t0);
            fflush(stdout);
        }
        double norm=out[0];
        #pragma omp parallel for schedule(static)
        for(size_t j=0;j<cells;j++){
            double x=out[j]/norm;
            v[j]=n==4?sqrt(x):n==8?sqrt(sqrt(x)):pow(x,2./n);
        }
    }
    free(out);free(v);
}
int main(int argc,char **argv){
    assert(argc>=4 && fegetround()==FE_TONEAREST && B>=10 && B<=500 && B%10==0);
    int h=atoi(argv[1]),steps=atoi(argv[2]);
    assert(h>=1 && h<=11 && steps>=1);
    setup();
    for(int i=3;i<argc;i++){
        int n=atoi(argv[i]);
        assert((n>=4 && n<=8)||n==10||n==12);
        run(h,n,steps);
    }
    return 0;
}
