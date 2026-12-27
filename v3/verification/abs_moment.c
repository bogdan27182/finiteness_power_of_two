/* Conditional moments of the absolute coefficients at order 7/2, 15/4 or 4. */
#define main sparse_main
#include "certify_sparse.c"
#undef main

enum { K=1000000, Q=15625, L=64, B=64, bits=28 };
static const unsigned N=1u<<bits;

static void estimate(Pair *a, double mass,int R,int iters,int real,int mode) {
    double order=3.75+.25*mode;
    double d=6.284*K/N;
    double margin=5.0/192*(mass+1)*d*d*d*d+1e-10*(mass+1);
    double *upper=malloc(sizeof(double)*K*B);
    assert(upper);
    #pragma omp parallel for schedule(static)
    for (int i=0;i<K;i++) {
        for(int b=0;b<B;b++){
            unsigned l=(uint64_t)(i*B+b)*N/(K*B);
            unsigned h=((uint64_t)(i*B+b+1)*N+K*B-1)/(K*B);
            double best=0;
            for (unsigned j=l;j<h;j++) {
                Pair w=a[(j-1)&(N-1)],x=a[j],y=a[(j+1)&(N-1)],z=a[(j+2)&(N-1)];
                double v0=real?w.r:w.i, v1=real?x.r:x.i;
                double v2=real?y.r:y.i, v3=real?z.r:z.i;
                double peak=fmax(fabs(v0-2*v1+v2),fabs(v1-2*v2+v3));
                best=fmax(best,fmax(fabs(v1),fabs(v2))+peak/8);
            }
            upper[b*K+(i%Q)*L+i/Q]=best+margin;
        }
    }
    printf("input=%s curvature_guard=%.10g\n",real?"abscoeff":"digits",margin);
    assert(R>=5 && R<=Q && Q%R==0 && K%B==0 && iters>0);
    int inv=1;
    while((inv*L)%R!=1)inv++;
    int stride=R+L;
    double *v=malloc(B*R*sizeof(double)),*out=malloc(B*R*sizeof(double));
    double *f=malloc(B*stride*sizeof(double)); assert(v && out && f);
    for(int k=0;k<R*B;k++)v[k]=1;
    double best=1.e90,t0=omp_get_wtime();
    printf("precision=%d intervals=%d iterations=%d\n",R,B,iters);
    for(int it=0;it<iters;it++){
        for(int b=0;b<B;b++)for(int k=0;k<stride;k++)
            f[b*stride+k]=v[b*R+((k+R-(L%R))*inv)%R];
        double top=0,bot=1.e100;
        #pragma omp parallel for reduction(max:top) reduction(min:bot) schedule(static)
        for(int row=0;row<R*B;row++){
            double mass4=0;
            int b=row/R;
            for(int i=row%R;i<Q;i+=R){
                double temp[Q];
                for(int l=0;l<R;l++)temp[l]=0;
                for(int j=0;j<L;j++){
                    double a=upper[b*K+i*L+j]/L;
                    const double *w=f+((i+Q*j)/(K/B))*stride+L-j;
                    #pragma omp simd
                    for(int l=0;l<R;l++)temp[l]+=a*w[l];
                }
                double part=0;
                #pragma omp simd reduction(+:part)
                for(int l=0;l<R;l++){
                    double x=temp[l],q=x*x;
                    part+=mode>0?q*q:mode<0?q*x*sqrt(x):q*x*sqrt(x)*sqrt(sqrt(x));
                }
                mass4+=part;
            }
            double y=v[row],d=y*y,u=mass4/Q/(mode>0?d*d:mode<0?d*y*sqrt(y):d*y*sqrt(y)*sqrt(sqrt(y)));
            top=fmax(top,u);bot=fmin(bot,u);
            out[row]=pow(mass4/Q,1./order);
        }
        best=fmin(best,top*1.000001);
        for(int k=0;k<R*B;k++){
            v[k]=out[k]/out[0];assert(v[k]>1.e-5 && v[k]<1.e3);
        }
        printf("it %2d top=%.9g min=%.8g guarded_best=%.13g root=%.10g elapsed=%.2f\n",
               it+1,top,pow(bot,1./(6*order)),best,pow(best,1./(6*order)),omp_get_wtime()-t0);
        fflush(stdout);
    }
    free(v);free(out);free(f);
    free(upper);
}
int main(int argc,char **argv) {
    assert((argc==4 || (argc==5 && atoi(argv[4])==350)) && fegetround()==FE_TONEAREST && LDBL_MANT_DIG>=64);
    FILE *f=fopen(argv[1],"r"); assert(f);
    int m,count;
    assert(fscanf(f,"%d%d",&m,&count)==2 && m==6);
    double *c=calloc(K,sizeof(double)); assert(c);
    long double mass=0;
    int prev=-1;
    for(int k=0;k<count;k++) {
        int j; double x;
        assert(fscanf(f,"%d%lf",&j,&x)==2 && j>prev && j<K && isfinite(x));
        mass+=(j?2:1)*fabsl(x); prev=j;
        c[j]=x;
    }
    fclose(f);
    assert(mass>1 && mass<1e6);
    printf("file=%s mass=%.13Lg\n",argv[1],mass);
    /* Check the stored polynomial without repairing it. The return value
       equals the fixed safety bump only when the guarded deficit is zero. */
    assert(c[0]>0 && c[0]<21.734535);
    assert(mass<21627.573L);
    double bump=cover(c,K,m,27,(double)mass,0);
    assert(bump==1e-8);
    double eps=renewal(c,K,m,4,(double)mass);
    printf("stored polynomial c0=%.14g renewal_bound=%.14g\n",c[0],eps);
    assert(eps<.000020027);
    Pair *a=calloc(N,sizeof(Pair)); assert(a);
    for(int j=0;j<K;j++)
        a[reverse(j,bits)].r=a[reverse((N-j)&(N-1),bits)].r=fabs(c[j]);
    free(c);
    for(int j=0;j<Q;j++) {
        int f=0,u=j;
        for(int k=0;k<6;k++){ f=10*f+u%5-2; u/=5; }
        unsigned p=reverse((N+f)&(N-1),bits);
        assert(a[p].i==0);
        a[p].i=1;
    }
    fft(a,N);
    for(int mode=argc==5?-1:0;mode<=(argc==5?-1:1);mode++) {
        printf("q=%.2f\n",3.75+.25*mode);
        estimate(a,(double)mass+Q,atoi(argv[2]),atoi(argv[3]),1,mode);
    }
    free(a);
    return 0;
}
