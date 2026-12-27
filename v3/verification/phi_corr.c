/* Cubic moment of the autocorrelation of Phi^2.
   As in condition.c but with a norm on five values defined by twelve
   copies, sharing a displacement between each pair of squares. */
#define main phi_moment_main
#include "condition.c"
#undef main
static inline double cube(double v){return v*v*v;}
static inline double square(double v){return v*v;}

int main(int argc,char **argv){
    assert(argc==3 && fegetround()==FE_TONEAREST && B>=10 && B<=500 && B%10==0);
    int h=atoi(argv[1]),steps=atoi(argv[2]);
    assert(h>=1 && h<=11 && steps>=1);
    setup();
    int q=1;for(int k=0;k<h;k++)q*=5;
    int m=q/5;
    size_t cells=(size_t)q*S;
    double *v=malloc(cells*sizeof(double)),*out=malloc(cells*sizeof(double));
    assert(v && out);
    double t0=omp_get_wtime(),best=1e40;
    #pragma omp parallel for schedule(static)
    for(size_t j=0;j<cells;j++)v[j]=1;
    printf("h=%d B=%d rows=%zu\n",h,B,cells);
    for(int step=1;step<=steps;step++){
        double mx=0,lo=1e40,hi=0;
        #pragma omp parallel for schedule(static) reduction(max:mx,hi) reduction(min:lo)
        for(int a=0;a<q;a++){
            double r[5][S];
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
                for(int l=0;l<=B;l++)r[d][l]=square(left[l]+right[l]);
            }
            size_t j=(size_t)a*S;
            #pragma omp simd reduction(max:mx,hi) reduction(min:lo)
            for(int i=0;i<=B;i++){
                double p=r[0][i],s=r[1][i],t=r[2][i],u=r[3][i],w=r[4][i];
                double c0=p*p+s*s+t*t+u*u+w*w;
                double c1=p*s+s*t+t*u+u*w+w*p;
                double c2=p*t+t*w+w*s+s*u+u*p;
                double val=(cube(c0)+2*(cube(c1)+cube(c2)))/625;
                double curr=v[j+i];
                lo=fmin(lo,curr);hi=fmax(hi,curr);
                mx=fmax(mx,val/cube(square(square(curr))));
                out[j+i]=val;
            }
        }
        assert(lo>1e-14 && hi<1e14 && mx>0 && isfinite(mx));
        best=fmin(best,mx*1.00000001);
        if(step==steps || step%10==0 || step==1){
            printf("step=%d best=%.12g root=%.12g min=%.3g max=%.3g time=%.2f\n",step,best,pow(best,1./12),lo,hi,omp_get_wtime()-t0);
            fflush(stdout);
        }
        double norm=out[0];
        #pragma omp parallel for schedule(static)
        for(size_t j=0;j<cells;j++)v[j]=pow(out[j]/norm,1./12);
    }
    free(out);free(v);return 0;
}
