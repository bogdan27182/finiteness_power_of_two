/* Third moment of the number of representations of a difference.
   Evaluate the absolute character sum on the primitive binary grid. */
#define main sparse_main
#include "certify_sparse.c"
#undef main

static double certificate(int k){
    const int n=1<<k,m=n/2;
    mpfr_t z;
    mpfr_init2(z,160);
    double *cosine=malloc(2*n*sizeof(double));
    assert(cosine);
    for(int u=0;u<2*n;u++)cosine[u]=unit(u,2*n,z).r;
    mpfr_clear(z);
    double (*sym)[m+1][5]=malloc(sizeof(*sym)*k);
    double (*phase)[2][4][m+1]=malloc(sizeof(*phase)*k);
    assert(sym && phase);
    for(int i=0,h=1;i<k;i++,h=10*h%(2*n)){
        for(int x=0;x<=m;x++){
            for(int j=0;j<=4;j++){
                double v=0;
                for(int l=j-4;l<=4-j;l+=2)v+=cosine[(unsigned)(l*x*h)&(2*n-1)];
                sym[i][x][j]=v;
            }
            for(int r=0;r<2;r++)for(int j=1;j<=4;j++)
                phase[i][r][j-1][x]=2*cosine[((2*x+r)*j*h)%(2*n)];
        }
    }
    free(cosine);
    double total=0;
    uint64_t count=0;
    #pragma omp parallel for reduction(+:total,count) schedule(dynamic)
    for(int x=0;x<=m;x++){
        double ax=0;
        for(int y=0;y<=x;y++){
            double ay=0;
            for(int t=0;t<=y;t++){
                const int r=(x+y+t)&1,p=(x+y+t)/2;
                const int full=(x|y|t)&1;
                double prod[m+1];
                for(int a=0;a<=m-r;a++)prod[a]=1;
                for(int i=0;i<k;i++){
                    double b[5];
                    for(int j=0;j<=4;j++)b[j]=sym[i][x][j]*sym[i][y][j]*sym[i][t][j];
                    #pragma omp simd
                    for(int a=0;a<=m-r;a++){
                        double v=b[0]+b[1]*phase[i][r][0][a]+b[2]*phase[i][r][1][a]
                              +b[3]*phase[i][r][2][a]+b[4]*phase[i][r][3][a];
                        prod[a]*=(fabs(v)+1.e-10)/325.;
                    }
                }
                double s=0;
                for(int a=full?0:1-(p&1);a<=m-r;a+=full?1:2)
                    s+=prod[a]*((r==0 && (a==0 || a==m))?1:2);
                int ways=(x==y?(t==y?1:3):(t==y?3:6));
                ways<<=(x>0 && x<m)+(y>0 && y<m)+(t>0 && t<m);
                count+=(uint64_t)ways*(full?n:m);
                ay+=ways*s;
            }
            ax+=ay;
        }
        total+=ax;
    }
    assert(count==15*(UINT64_C(1)<<(4*(k-1))));
    free(sym);free(phase);
    return total*1.000001;
}
int main(int argc,char **argv){
    assert(argc==3);
    int h=atoi(argv[1]),k=atoi(argv[2]);
    assert(h>=1 && h<=k && k<=12);
    double start=omp_get_wtime();
    for(int i=h;i<=k;i++){
        double eps=certificate(i);
        printf("depth %d epsilon %.12g base %.12g seconds %.2f\n",i,eps,(1+eps)*325./16,omp_get_wtime()-start);
        fflush(stdout);
    }
    return 0;
}
