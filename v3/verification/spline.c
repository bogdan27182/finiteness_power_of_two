/* Certified lift norm for absolute coefficients by linear interpolation.
   N = 5^m * 2^bits, where 10^m divides N. */
#define main sparse_main
#include "certify_sparse.c"
#undef main

static double start;
static int powi(int k,int m){int v=1;while(m-->0)v*=k;return v;}
typedef struct {
    unsigned n,L,Q;
    unsigned *rev5,*rev2;
    Pair *coarse,*fine;
} Plan;

static Plan setup(int m,int bits){
    unsigned q=powi(5,m),l=1u<<bits,n=l*q;
    Plan p={n,l,q,NULL,NULL,NULL,NULL};
    p.rev5=malloc(q*sizeof(unsigned));p.rev2=malloc(l*sizeof(unsigned));
    p.coarse=malloc((1+n/4096)*sizeof(Pair));p.fine=malloc(4096*sizeof(Pair));
    assert(p.rev5 && p.rev2 && p.coarse && p.fine);
    for(unsigned u=0;u<q;u++){
        unsigned v=u,a=0;
        for(int i=0;i<m;i++){a=5*a+v%5;v/=5;}
        p.rev5[u]=a*l;
    }
    for(unsigned u=0;u<l;u++)p.rev2[u]=reverse(u,bits);
    mpfr_t z;
    mpfr_init2(z,160);
    for(unsigned u=0;u<=n/4096;u++)p.coarse[u]=unit(4096*u,n,z);
    for(unsigned u=0;u<4096;u++)p.fine[u]=unit(u,n,z);
    mpfr_clear(z);
    return p;
}

static inline Pair twiddle(Plan p,unsigned j){
    return product(p.coarse[j>>12],p.fine[j&4095]);
}
static inline Pair plus(Pair a,Pair b){return (Pair){a.r+b.r,a.i+b.i};}
static inline unsigned addr(Plan p,unsigned j){return p.rev5[j%p.Q]+p.rev2[j/p.Q];}

static void mixed(Pair *x,Plan p){
    const unsigned n=p.n;
    Pair *w=malloc((p.L/2)*sizeof(Pair));assert(w);
    for(unsigned h=1;h<p.L;h*=2){
        unsigned step=n/(h*2);
        for(unsigned j=0;j<h;j++)w[j]=twiddle(p,j*step);
        #pragma omp parallel for schedule(static)
        for(unsigned b=0;b<n/2;b+=4096)for(unsigned k=b;k<b+4096;k++){
            unsigned j=k&(h-1),l=2*k-j;
            Pair a=x[l],c=product(w[j],x[l+h]);
            x[l]=plus(a,c);x[l+h]=(Pair){a.r-c.r,a.i-c.i};
        }
    }
    free(w);
    Pair rot[5];
    for(unsigned j=0;j<5;j++)rot[j]=twiddle(p,j*(n/5));
    for(unsigned h=p.L;h<n;h*=5){
        unsigned step=n/(5*h);
        #pragma omp parallel for schedule(static)
        for(unsigned lane=0;lane<n/5;lane+=4096){
            unsigned block=lane/h,base=lane-block*h;
            for(unsigned k=0;k<4096;k++){
                unsigned j=base+k,ind=block*(h*5)+j;
                Pair a[5];a[0]=x[ind];
                for(int l=1;l<5;l++)a[l]=product(x[ind+l*h],twiddle(p,(l*step)*j));
                for(int t=0;t<5;t++){
                    Pair y=a[0];
                    for(int l=1;l<5;l++)y=plus(y,product(a[l],rot[(l*t)%5]));
                    x[ind+t*h]=y;
                }
            }
        }
    }
}


#ifndef SPLINE_LIBRARY
/* Sum the four or five last nontrivial binary factors. */
static void renew(Pair *x,unsigned n,int m,double rem,int tag){
    int L=1<<m,K=powi(10,m);
    double W=x[0].r;
    assert(W>rem && W<100000);
    for(int q=1;q<=5;q++){
        unsigned N=1u<<(m*q);
        double total=0;
        #pragma omp parallel for reduction(+:total) schedule(static)
        for(unsigned j=0;j<N;j++){
            if(j%L==0)continue;
            double prod=1;unsigned a=j;
            for(int i=0;i<q;i++){
                uint64_t t=(uint64_t)n*a;
                unsigned r=t/N;double f=(double)(t%N)/N;
                double y=(1-f)*fabs(x[r].r)+f*fabs(x[(r+1)%n].r);
                prod*=(y+rem)/(W-rem);
                a=(a*K)&(N-1);
            }
            total+=prod;
        }
        total*=1.000001;
        printf("renew%d depth %d Wupper %.11f eps %.11g root %.10g\n",tag,q,W+rem,total,pow((W+rem)*(1+total)/L,1./m));
        fflush(stdout);
    }
}
static double *series(int m,int bits,int B){
    int K=powi(10,m),Q=powi(5,m),L=1<<m;
    Plan p=setup(m,bits);
    unsigned n=p.n;
    printf("m=%d bits=%d N=%u B=%d\n",m,bits,n,B);
    Pair *x=calloc(n,sizeof(Pair)),*y=malloc((size_t)n*sizeof(Pair));
    assert(x && y);
    double fourth=0;
    for(int u=0;u<Q;u++){
        int d=0;
        for(int i=0,v=u;i<m;i++,v/=5)d=d*10+v%5-2;
        double a=d*(double)d;
        fourth+=a*a;
        x[addr(p,(n+d)%n)].r=1;
    }
    double *aliases=calloc(K,sizeof(double));
    assert(aliases);
    for(int it=0;it<3;it++){
        mixed(x,p);
        printf("transform %d, DC %.12g time %.2f\n",it+1,x[0].r,omp_get_wtime()-start);fflush(stdout);
        if(it==2)break;
        if(it==1){
            #pragma omp parallel for schedule(static)
            for(int r=0;r<K;r++){
                double z=0;
                for(unsigned j=r;j<n;j+=K)z+=fabs(x[j].r)/n;
                aliases[r]=z;
            }
        }
        double scale=it==0?1:1./n;
        #pragma omp parallel for schedule(static)
        for(unsigned i=0;i<n;i++)y[addr(p,i)]=(Pair){scale*fabs(x[i].r),0};
        Pair *swap=x;x=y;y=swap;
    }
    /* Independent coefficient error = spline + roundoff for three FFTs. */
    double rem=8.1*sqrt(fourth/n)/n+0.00002;
    printf("fourth %.13g guard %.12g W %.12g\n",fourth,rem,pow(x[0].r,1./m)/2);
    double *vals=malloc((size_t)K*B*sizeof(double));
    assert(vals && fabs(x[0].r)<100000);
    #pragma omp parallel for schedule(static)
    for(int i=0;i<K;i++){
        for(int b=0;b<B;b++){
            unsigned l=(uint64_t)(i*B+b)*n/(K*B);
            unsigned h=((uint64_t)(i*B+b+1)*n+K*B-1)/(K*B);
            double best=0;
            for(unsigned t=l;t<=h;t++)best=fmax(best,fabs(x[t%n].r));
            vals[b*K+(i%Q)*L+i/Q]=best+rem;
        }
    }
    renew(x,n,m,rem,1);
    /* y still contains the second transform. */
    double hi=0;
    for(int i=0;i<K;i++)hi=fmax(hi,aliases[i]);
    #pragma omp parallel for schedule(static)
    for(unsigned i=0;i<n;i++)
        x[addr(p,i)]=(Pair){fabs(y[i].r)/n*sqrt(aliases[i%K]),0};
    free(y);free(aliases);
    mixed(x,p);
    double err=1.6*sqrt(hi+rem)*rem+0.00005;
    printf("weighted max %.12g error %.12g\n",hi,err);
    renew(x,n,m,err,3);
    free(x);free(p.coarse);free(p.fine);free(p.rev2);free(p.rev5);
    return vals;
}

static void test(int m,int bits,int B,int R,int iters,int order,const double *vals) {
    int K=powi(10,m),Q=powi(5,m),L=1<<m;
    double *v=malloc(B*R*sizeof(double)),*out=malloc(B*R*sizeof(double));
    assert(v && out && Q>=R && Q%R==0 && K%B==0);
    for(int k=0;k<R*B;k++)v[k]=1;
    int inv=1;while((inv*L)%R!=1)inv++;
    int stride=R+L;double *f=malloc(stride*B*sizeof(double));
    double best=1.e90;
    for(int it=0;it<iters;it++){
        for(int a=0;a<B*R;a++)assert(v[a]>1e-14 && v[a]<1e14);
        for(int b=0;b<B;b++)for(int k=0;k<stride;k++)
            f[b*stride+k]=v[b*R+((k+(1+L/R)*R-L)*inv)%R];
        double top=0,bot=1.e100;
        #pragma omp parallel for reduction(max:top) reduction(min:bot) schedule(static)
        for(int row=0;row<B*R;row++){
            double mass=0;
            int b=row/R;
            for(int i=row%R;i<Q;i+=R){
                double temp[3125];
                for(int l=0;l<R;l++)temp[l]=0;
                for(int j=0;j<L;j++){
                    double a=vals[b*K+i*L+j]/L;
                    const double *w=f+((i+Q*j)/(K/B))*stride+L-j;
                    #pragma omp simd
                    for(int l=0;l<R;l++)temp[l]+=a*w[l];
                }
                double part=0;
                #pragma omp simd reduction(+:part)
                for(int l=0;l<R;l++){
                    double x=temp[l],q=x*x;
                    part+=order==2?q:order==3?q*x:q*q;
                }
                mass+=part;
            }
            double y=v[row],d=y*y,u=mass/Q/(order==2?d:order==3?d*y:d*d);
            top=fmax(top,u);bot=fmin(bot,u);
            out[row]=pow(mass/Q,1./order);
        }
        assert(top>0 && isfinite(top)); best=fmin(best,top*1.0000001);
        for(int k=0;k<B*R;k++)v[k]=out[k]/out[0];
        if(it==iters-1 || it==4 || it==9)printf("m=%d bits=%d B=%d R=%d p=%d root %.9f lower %.9f raw %.13g time %.2f\n",m,bits,B,R,order,pow(best,1./(m*order)),pow(bot,1./(m*order)),best,omp_get_wtime()-start);
        fflush(stdout);
    }
    free(f);free(v);free(out);
}

int main(int argc,char **argv){
    start=omp_get_wtime();assert(argc>=7 && fegetround()==FE_TONEAREST);
    int m=atoi(argv[1]),bits=atoi(argv[2]),B=atoi(argv[3]),R=atoi(argv[4]),iters=atoi(argv[5]);
    assert(m>=2 && m<=5 && bits>=13 && bits<=20 && (int64_t)powi(5,m)*(1u<<bits)<1000000000);
    assert(B>=1 && B<=500 && powi(10,m)%B==0 && R>1 && R<=3125 && iters>0);
    double *vals=series(m,bits,B);
    for(int k=6;k<argc;k++){
        int order=atoi(argv[k]);assert(order>=2 && order<=4);
        test(m,bits,B,R,iters,order,vals);
    }
    free(vals);
    return 0;
}
#endif
