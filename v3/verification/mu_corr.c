/* Positive comparison for triple differences of the absolute coefficients.
   Uses the two grid transforms of Appendix C. */
#define SPLINE_LIBRARY
#include "spline.c"
enum {M=5,L=32,Q=3125,K=100000,BITS=18};

static double *sample(int T){
    Plan p=setup(M,BITS);
    unsigned n=p.n;
    Pair *x=calloc(n,sizeof(Pair)),*y=malloc((size_t)n*sizeof(Pair));
    assert(x && y);
    double fourth=0;
    for(int u=0;u<Q;u++){
        int d=0;
        for(int i=0,v=u;i<M;i++,v/=5)d=d*10+v%5-2;
        double a=d*(double)d;
        fourth+=a*a;
        x[addr(p,(n+d)%n)].r=1;
    }
    assert(8.1*sqrt(fourth/n)/n+.00002<.00515);
    mixed(x,p);
    #pragma omp parallel for schedule(static)
    for(unsigned i=0;i<n;i++)y[addr(p,i)]=(Pair){fabs(x[i].r),0};
    free(x);
    mixed(y,p);
    free(p.rev5);free(p.rev2);free(p.coarse);free(p.fine);
    double *A=malloc((size_t)K*T*sizeof(double)); assert(A && n%(K*T)==0);
    #pragma omp parallel for schedule(static)
    for(int r=0;r<K*T;r++){
        double u=0;
        for(unsigned j=r;j<n;j+=K*T)u+=fabs(y[j].r)/n;
        A[(r%K)*T+r/K]=u;
    }
    free(y);
    printf("spline grid %u fourth %.12g seconds %.2f\n",n,fourth,omp_get_wtime()-start);
    fflush(stdout);
    return A;
}
static double cubic(const double *w){
    double s=0;
    for(int i=0;i<=Q/2;i++){
        double a=0;
        #pragma omp simd reduction(+:a)
        for(int j=0;j<Q;j++)a+=w[j]*w[j+i];
        s+=(i?2:1)*a*a*a;
    }
    return s;
}
static void compare(const double *A,int T,int iters,int S){
    int inv=1;
    while((inv*Q-1)&(T-1))inv++;
    double v[T],f[2*T],out[L*T],best=1.e90;
    double *a=malloc((size_t)K*T*sizeof(double));assert(a);
    for(int i=0;i<T;i++)v[i]=1;
    #pragma omp parallel for
    for(int i=0;i<K;i++){
        for(int j=0;j<T;j++){
            double b=0;
            for(int t=j;t<S;t+=T)b+=A[(size_t)i*S+t];
            a[(i%L*Q+i/L)*T+j]=b;
        }
    }
    for(int it=0;it<iters;it++){
        double peak=0;
        for(int i=0;i<T;i++){
            assert(v[i]>.01 && v[i]<100);
            peak=fmax(peak,v[i]);
            f[i]=f[i+T]=v[(T-i)&(T-1)];
        }
        double top=0,bot=1.e99;
        #pragma omp parallel for reduction(max:top) reduction(min:bot) schedule(static)
        for(int c=0;c<L*T;c++){
            double w[Q*2];
            const double *b=a+(c%L)*Q*T;
            for(int i=0;i<Q;i++){
                double u=0;
                const double *g=f+((inv*(i-c/L))&(T-1));
                #pragma omp simd reduction(+:u)
                for(int j=0;j<T;j++)u+=b[i*T+j]*g[j];
                w[i]=w[i+Q]=u;
            }
            double l=cubic(w),x=v[c%T];
            double root=pow(l,1./6)*1.00000001,u=root*root;
            assert(u*u*u>=l*1.00000001 && root>0 && root<1.e6);
            double y=root+.00515*peak;
            out[c]=y;
            double t=y/x;
            top=fmax(top,t);bot=fmin(bot,t);
        }
        best=fmin(best,top*1.000001);
        for(int i=0;i<T;i++){
            double b=0;
            for(int j=i;j<L*T;j+=T)b=fmax(b,out[j]);
            v[i]=b/out[0];
        }
        if(it==0 || it==4 || it==iters-1){
            printf("T %d iter %d ratio %.12g base %.10f lower %.10f sec %.2f\n",T,it+1,best,
                pow(best,6./M),pow(bot,6./M),omp_get_wtime()-start);
            fflush(stdout);
        }
    }
    free(a);
}
int main(int argc,char **argv){
    start=omp_get_wtime();
    assert(argc>=3 && fegetround()==FE_TONEAREST);
    int iters=atoi(argv[1]),s=atoi(argv[2]);
    assert(iters>=1 && s>=1 && s<=10);
    int S=1<<s;
    double *A=sample(S);
    for(int i=2;i<argc;i++){
        int t=atoi(argv[i]);assert(t>=0 && t<=s);
        compare(A,1<<t,iters,S);
    }
    free(A);return 0;
}
