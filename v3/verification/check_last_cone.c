/* Piecewise linear upper bound for the k=2 transition in Appendix D.
   gcc -O3 -march=native -fopenmp check_last_cone.c -lmpfr -lgmp -lm
   Needs AVX512F, MPFR 4.2, IEEE round-to-nearest and no fast-math.
   Arguments are r q Lambda2 iterations [stopping bound].
   The all-cone scan is invoked with "sweep threshold max_q". */
#include <assert.h>
#include <fenv.h>
#include <immintrin.h>
#include <math.h>
#include <mpfr.h>
#include <omp.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

enum { M=15, N=16 };
typedef struct { __m512 weight[3]; int first, count; } Kernel;
static Kernel K[100];
static mpfr_t z;

/* Rounding error < 1e-14. The argument of cospi is at most 40. */
static double cosine(unsigned n) {
    mpfr_set_ui(z,n,MPFR_RNDN);
    mpfr_div_ui(z,z,100*M*N,MPFR_RNDN);
    mpfr_cospi(z,z,MPFR_RNDN);
    return mpfr_get_d(z,MPFR_RNDN);
}
static double abs_g(unsigned n) {
    return fabs(1.0+2.0*(cosine(2*n)+cosine(4*n)));
}
static double tent(int k, int s, int j) {
    return fmax(0.0,1.0-fabs((double)((M*k-100*j)*N+s)/(100*N)));
}
static double entry(int k, int s, int j) {
    int n=k*M*N+s;
    return .25*abs_g(n)*abs_g(10*n)*tent(k,s,j);
}
/* The 16-subinterval pad below is verified independently on a finer
   grid by check_kernel.c. Run that check before using these kernels. */
static void build_kernels(void) {
    mpfr_init2(z,160);
    for (int k=0;k<100;k++) {
        K[k].first=M*k/100;
        K[k].count=(M*(k+1)+99)/100-K[k].first+1;
        assert(K[k].count>=2 && K[k].count<=3);
        for (int h=0;h<K[k].count;h++) {
            int j=K[k].first+h;
            double v[16],pad[16]={0};
            float w[16];
            for (int i=0;i<=M;i++) v[i]=entry(k,i*N,j);
            for (int i=0;i<M;i++) {
                if (!tent(k,i*N,j) && !tent(k,(i+1)*N,j)) continue;
                double gap=0;
                for (int s=1;s<N;s++) {
                    double chord=((N-s)*v[i]+s*v[i+1])/N;
                    gap=fmax(gap,entry(k,i*N+s,j)-chord);
                }
                gap+=.5/(M*M*N*N)+1e-10;
                pad[i]=fmax(pad[i],gap);
                pad[i+1]=fmax(pad[i+1],gap);
            }
            for (int i=0;i<=M;i++)
                w[i]=nextafterf((float)(v[i]+pad[i]+1e-10),INFINITY);
            K[k].weight[h]=_mm512_loadu_ps(w);
        }
    }
    mpfr_clear(z);
}

/* Store the 25 possible high parts of 4a mod Q consecutively. */
static int slot(int u,int stride) {
    return (u%stride)*25+u/stride;
}
static inline void accumulate(__m512 t[25], const float *row, int shift,
                              const Kernel *k) {
    const __m512 f0=k->weight[0], f1=k->weight[1];
    for (int i=0;i<25;i++) {
        int j=i+shift;
        const float *v=row+16*(j<25?j:j-25);
        t[i]=_mm512_fmadd_ps(f0,_mm512_set1_ps(v[0]),t[i]);
        t[i]=_mm512_fmadd_ps(f1,_mm512_set1_ps(v[1]),t[i]);
    }
    if (k->count==3) {
        for (int i=0;i<25;i++) {
            int j=i+shift;
            const float *v=row+16*(j<25?j:j-25);
            t[i]=_mm512_fmadd_ps(k->weight[2],_mm512_set1_ps(v[2]),t[i]);
        }
    }
}
/* Independent scalar check at a row. Enumerate decimal digits and the
   full high parts of the two states directly, without the SIMD rotations.
   Also compare the interpolated result against the unpadded kernel. */
static void audit_row(const float *V,const float *W,int R,int Q,int lambda,
                      int b,int a,int g) {
    double best=0, val=0;
    int inv=1;
    while ((25*inv)%R!=1) inv++;
    double x=(g+.375)/M;
    int inv4=(3*Q+1)/4;
    for (int beta=0;beta<4;beta++) for (int A=0;A<25;A++) {
        double sum=0, direct=0;
        for (int i=0;i<5;i++) for (int j=0;j<5;j++) {
            int w=i+10*j;
            if (w%4!=b%4) continue;
            int B=(((b+beta*R-w)/4+R)*inv)%R;
            int h=a+A*Q+lambda*(w/4),xi=h%25;
            for (int v=0;v<4;v++) {
                int a1=(int)((int64_t)inv4*((h/25+lambda*(B%4)+Q-v)%Q)%Q);
                int k=xi+25*v;
                const float *row=V+16*((size_t)B*Q+slot(4*a1%Q,Q/25));
                for (int l=0;l<K[k].count;l++) {
                    float coeff[16];
                    _mm512_storeu_ps(coeff,K[k].weight[l]);
                    sum+=(double)coeff[g]*row[K[k].first+l];
                }
                double y=(k+x)/100, pi=acos(-1);
                double w1=1+2*cos(2*pi*y)+2*cos(4*pi*y);
                double w2=1+2*cos(20*pi*y)+2*cos(40*pi*y);
                int l=(int)(M*y);
                direct+=fabs(w1*w2)*.25*(row[l]*(1-(M*y-l))+row[l+1]*(M*y-l));
            }
        }
        best=fmax(best,sum);
        val=fmax(val,direct);
    }
    const float *row=W+16*((size_t)b*Q+slot(4*a%Q,Q/25));
    assert(fabs((double)row[g]-best)<best*7e-6);
    assert(val<=(.625*row[g]+.375*row[g+1])*1.000020);
}
static double run(int r,int q,int lambda,int iters,double target,int verbose) {
    assert(4<=r && r<=11 && 2<=q && q<=8 && iters>0);
    int R=1<<r, Q=1, inv=1;
    for (int i=0;i<q;i++) Q*=5;
    while ((25*inv)%R!=1) inv++;
    assert(lambda>0 && lambda<25*Q && lambda%5 && (int64_t)R*Q<INT32_MAX);
    int stride=Q/25, cnt[4]={0},digits[4][10];
    for (int i=0;i<5;i++) for (int j=0;j<5;j++) {
        int w=i+10*j,c=w%4;
        digits[c][cnt[c]++]=w/4;
    }
    for (int c=0;c<4;c++) assert(cnt[c]<=9);
    size_t size=(size_t)R*Q*16;
    float *V=aligned_alloc(64,size*sizeof(float)),*W=aligned_alloc(64,size*sizeof(float));
    assert(V && W);
    #pragma omp parallel for schedule(static)
    for (size_t i=0;i<size;i++) V[i]=1;
    if(verbose) printf("r=%d q=%d Lambda2=%d states=%zu max_threads=%d\n",r,q,lambda,size,omp_get_max_threads());
    double best=1e10,t0=omp_get_wtime();
    for (int it=1;it<=iters;it++) {
        #pragma omp parallel for schedule(static)
        for (int ba=0;ba<R*Q;ba++) {
            int b=ba/Q,a=ba%Q,c=b%4;
            __m512 maximum=_mm512_setzero_ps();
            for (int beta=0;beta<4;beta++) {
                __m512 t[25];
                for (int i=0;i<25;i++) t[i]=_mm512_setzero_ps();
                for (int iz=0;iz<cnt[c];iz++) {
                    int u=digits[c][iz],bn=(inv*(b/4+beta*(R/4)+R-u))&(R-1);
                    int h=(a+lambda*u)%(25*Q),xi=h%25;
                    int base=h/25+lambda*(bn%4);
                    for (int v=0;v<4;v++) {
                        int d=(base+Q-v)%Q;
                        const Kernel *kt=&K[xi+25*v];
                        size_t pos=(size_t)bn*Q+(d%stride)*25;
                        accumulate(t,V+16*pos+kt->first,d/stride,kt);
                    }
                }
                for (int i=0;i<25;i++) maximum=_mm512_max_ps(maximum,t[i]);
            }
            size_t pos=(size_t)b*Q+slot(4*a%Q,stride);
            _mm512_store_ps(W+16*pos,maximum);
        }
        if (it==3 || verbose) {
            for (int i=0;i<(verbose?12:2);i++)
                audit_row(V,W,R,Q,lambda,(lambda+73*i+3*it)%R,
                          (11*lambda+593*i+29*it)%Q,(lambda+i*7+it)%M);
        }
        double mx=0,mn=1e100;
        int invalid=0;
        #pragma omp parallel for reduction(max:mx) reduction(min:mn) reduction(|:invalid) schedule(static)
        for (size_t i=0;i<size;i++) {
            if (!(V[i]>1e-12 && V[i]<1e12 && W[i]>0 && W[i]<1e18)) invalid=1;
            double rat=(double)W[i]/V[i];
            if (rat>mx) mx=rat;
            if (rat<mn) mn=rat;
        }
        assert(!invalid);
        /* Each sum has <= 9*4*3 nonnegative float FMAs. The relative
           rounding loss is < 7e-6. Normalization only defines the next
           candidate vector and is outside the bound being certified. */
        double upper=sqrt(mx*1.000020);
        best=fmin(best,upper);
        if(verbose) printf("%2d  lower-estimate %.8f  upper %.9f  best %.9f  elapsed %.1f s\n",
               it,sqrt(mn),upper,best,omp_get_wtime()-t0);
        fflush(stdout);
        if (best<=target || mx<mn*1.000005) break;
        float scale=1/W[0];
        #pragma omp parallel for schedule(static)
        for (size_t i=0;i<size;i++) V[i]=W[i]*scale;
    }
    free(V); free(W);
    return best;
}
static void sweep(double target,int qmax) {
    assert(qmax>=2 && qmax<=8 && target>4 && target<6);
    int list[25000],next[25000],n=0,mod=625;
    for (int i=1;i<=mod/2;i++) if (i%5) list[n++]=i;
    double t0=omp_get_wtime(),worst=0;
    for (int q=2;q<=qmax && n;q++) {
        int remain=0;
        double worst_full=worst;
        int r=q<=2?5:q<=4?6:7;
        printf("Start q=%d mod=%d count=%d target=%.9f\n",q,mod,n,target);
        for (int i=0;i<n;i++) {
            int lambda=list[i];
            double b=run(r,q,lambda,14,target,0);
            int used=r;
            if (b>target && q>=6) {
                double t=run(9,q,lambda,19,target,0);
                if (t<b) {b=t; used=9;}
            }
            if (q>=5 || b>target)
                printf("q=%d lambda=%d r=%d upper=%.9f elapsed=%.2f\n",q,lambda,used,b,omp_get_wtime()-t0);
            worst_full=fmax(worst_full,b);
            if (b<=target) worst=fmax(worst,b);
            else {
                assert(remain+5<=25000);
                for (int a=0;a<5;a++) next[remain++]=lambda+a*mod;
            }
            fflush(stdout);
        }
        printf("Done q=%d count=%d unresolved=%d kept=%.9f global=%.9f elapsed=%.2f\n",
               q,n,remain/5,worst,worst_full,omp_get_wtime()-t0);
        fflush(stdout);
        memcpy(list,next,remain*sizeof(int));
        n=remain; mod*=5;
    }
}
int main(int argc,char **argv) {
    assert(argc>=4 && fegetround()==FE_TONEAREST);
    build_kernels();
    if (!strcmp(argv[1],"sweep")) sweep(atof(argv[2]),atoi(argv[3]));
    else {
        assert(argc>=5);
        run(atoi(argv[1]),atoi(argv[2]),atoi(argv[3]),atoi(argv[4]),
            argc>5?atof(argv[5]):0,1);
    }
    return 0;
}
