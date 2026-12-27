/* Cubic Bernstein certificate for the second moment of Phi.
   gcc -O3 -march=native -mprefer-vector-width=512 -ffp-contract=off -fopenmp -Wall -Wextra pair.c -lmpfr -lgmp -lm -o pair */
#include <assert.h>
#include <fenv.h>
#include <immintrin.h>
#include <math.h>
#include <mpfr.h>
#include <omp.h>
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

enum { N=8192 };
static mpfr_t z;
static double K[10][4][4];
static __m512 R[5][4][16];

static double bern(int i,double x){
    double y=1-x;
    return i==0?y*y*y:i==1?3*x*y*y:i==2?3*x*x*y:x*x*x;
}
static double cosine(unsigned a){
    mpfr_set_ui(z,a,MPFR_RNDN);
    mpfr_div_ui(z,z,10*N,MPFR_RNDN);
    mpfr_cospi(z,z,MPFR_RNDN);
    return mpfr_get_d(z,MPFR_RNDN);
}
static void prepare(void){
    mpfr_init2(z,160);
    for(int k=0;k<10;k++){
        double g[N+1];
        for(int i=0;i<=N;i++){
            int a=k*N+i;
            g[i]=fabs(.5+cosine(2*a)+cosine(4*a));
        }
        for(int h=0;h<4;h++){
            double v[N+1];
            for(int i=0;i<=N;i++) v[i]=g[i]*bern(h,(k+(double)i/N)/10);
            double best=1.e10;
            /* Pick a dominating cubic with small integral. The grid
               enclosure below is independent of the fitting rule. */
            for(int trial=0;trial<=2;trial++){
            double a=64*v[N/4]-27*v[0]-v[N];
            double b=64*v[3*N/4]-v[0]-27*v[N];
            double u[4]={v[0],(3*a-b)/72,(3*b-a)/72,v[N]};
            if(trial){
                int s=trial==1?N/2:1731, r=N-s;
                double x=(double)s/N,y=1-x;
                double dl=N*.5*(v[s+1]-v[s-1]),dr=N*.5*(v[r+1]-v[r-1]);
                if(trial==1){
                    double sm=(8*v[s]-v[0]-v[N])/3,df=(4*dl/3+v[0]-v[N]);
                    u[1]=(sm-df)/2;u[2]=(sm+df)/2;
                }else{
                    double h=y-x,cc=(v[r]-v[s]-dl*h)/(h*h);
                    double d=((dr-dl)/h-2*cc)/h;
                    double c=cc-h*d;
                    u[0]=v[s]-dl*x+c*x*x-d*x*x*x;
                    u[1]=u[0]+(dl-2*c*x+3*d*x*x)/3;
                    u[3]=v[s]+dl*y+c*y*y+d*y*y*y;
                    u[2]=u[3]-(dl+2*c*y+3*d*y*y)/3;
                }
            }
            for(int i=0;i<4;i++)assert(fabs(u[i])<=4);
            double mx=0;
            for(int i=0;i<=N;i++){
                double gap=v[i];
                for(int l=0;l<4;l++)gap-=u[l]*bern(l,(double)i/N);
                if(gap>mx)mx=gap;
            }
            double cost=0;
            for(int i=0;i<4;i++)cost+=fmax(0,u[i]+mx);
            if(cost<best){
                best=cost;
                for(int i=0;i<4;i++) K[k][h][i]=u[i]+mx+120.0/(8*N*N)+1.e-10;
            }
            }
        }
    }
    mpfr_clear(z);
    double neg=0;
    for(int t=0;t<5;t++)for(int h=-1;h<=2;h++)for(int r=0;r<16;r++){
        float row[16];
        for(int s=0;s<16;s++){
            double y=0;
            for(int k=0;k<10;k++){
                int l=t+k-5*h;
                if(l>=0 && l<10)
                    y+=K[k][r/4][s/4]*K[l][r%4][s%4];
            }
            neg=fmin(y,neg);
            row[s]=fmax(0,y+1.e-10)/5;
        }
        R[t][h+1][r]=_mm512_loadu_ps(row);
    }
    printf("minimum matrix entry %.9g\n",neg);
}
static inline __m512 step(const float *V,int t,int a,int Q){
    __m512 v=_mm512_setzero_ps();
    for(int h=0;h<4;h++){
        int r=a+h-1;
        if(r<0)r+=Q;
        if(r>=Q)r-=Q;
        const float *p=V+(size_t)16*((r%2?r+Q:r)/2);
        for(int l=0;l<16;l++)v=_mm512_fmadd_ps(R[t][h][l],_mm512_set1_ps(p[l]),v);
    }
    return v;
}
/* Compare with direct transfer at selected states and real arguments. */
static void audit(int Q,const float *V,const float *W,int b,int seed){
    double mx[16]={0},x=(seed*7231%811)/810.,y=(seed*6121%701)/700.;
    double pi=acos(-1),worst=0;
    for(int d=0;d<5;d++){
        double u[16]={0},val=0;
        for(int k=0;k<10;k++)for(int l=0;l<10;l++){
            int diff=b+Q*d+k-l;
            if(diff%5)continue;
            int child=(int)(((int64_t)(diff/5+Q)*((Q+1)/2))%Q);
            const float *p=V+16*(size_t)child;
            double X=(k+x)/10,Y=(l+y)/10,sum=0;
            for(int r=0;r<16;r++){
                for(int s=0;s<16;s++)u[s]+=p[r]*K[k][r/4][s/4]*K[l][r%4][s%4]/5;
                sum+=p[r]*bern(r/4,X)*bern(r%4,Y);
            }
            val+=sum*fabs((.5+cos(2*pi*X)+cos(4*pi*X))*(.5+cos(2*pi*Y)+cos(4*pi*Y)))/5;
        }
        for(int s=0;s<16;s++)mx[s]=fmax(mx[s],u[s]);
        worst=fmax(worst,val);
    }
    double interp=0;
    for(int s=0;s<16;s++){
        double val=W[16*(size_t)b+s];
        assert(val*1.00001>=mx[s]);
        interp+=val*bern(s/4,x)*bern(s%4,y);
    }
    assert(worst<=1.00001*interp);
}
int main(int argc,char **argv){
    assert(argc==3 && fegetround()==FE_TONEAREST);
    int q=atoi(argv[1]),iters=atoi(argv[2]),Q=1;
    assert(q>=1 && q<=12 && iters>0 && iters<=1000);
    for(int i=0;i<q;i++)Q*=5;
    prepare();
    size_t size=16*(size_t)Q;
    float *V=aligned_alloc(64,size*sizeof(float)),*W=aligned_alloc(64,size*sizeof(float));
    assert(V && W);
    #pragma omp parallel for schedule(static)
    for(size_t i=0;i<size;i++)V[i]=1;
    printf("q=%d, states=%zu\n",q,size);
    double best=1.e30,t0=omp_get_wtime();
    for(int it=1;it<=iters;it++){
        float mx=0,lo=1.e20,hi=0;
        #pragma omp parallel for reduction(max:mx,hi) reduction(min:lo) schedule(static)
        for(int b=0;b<=Q/2;b++){
            __m512 top=_mm512_setzero_ps();
            for(int d=0;d<5;d++)
                top=_mm512_max_ps(top,step(V,b%5,b/5+d*(Q/5),Q));
            size_t base=16*(size_t)b;
            __m512 a=_mm512_load_ps(V+base);
            const __m512i tr=_mm512_setr_epi32(0,4,8,12,1,5,9,13,2,6,10,14,3,7,11,15);
            __m512 other=_mm512_permutexvar_ps(tr,top);
            if(b) _mm512_store_ps(W+16*(size_t)(Q-b),other);
            else top=_mm512_max_ps(top,other);
            _mm512_store_ps(W+base,top);
            mx=fmaxf(mx,_mm512_reduce_max_ps(_mm512_div_ps(top,a)));
            lo=fminf(lo,_mm512_reduce_min_ps(a));
            hi=fmaxf(hi,_mm512_reduce_max_ps(a));
        }
        assert(lo>1.e-10f && hi<1.e10f && mx<1.e20f && mx>0);
        for(int u=0;u<8;u++)audit(Q,V,W,u?(u*12342117+it*74359)%Q:0,it+u);
        best=fmin(best,mx*1.00001);
        if(it%5==0 || it==iters || it==1){
            printf("%3d  best %.10f elapsed %.2f\n",it,best,omp_get_wtime()-t0);
            fflush(stdout);
        }
        float scale=1/W[0];
        #pragma omp parallel for schedule(static)
        for(size_t i=0;i<size;i++) V[i]=W[i]*scale;
    }
    free(V);free(W);
    return 0;
}
