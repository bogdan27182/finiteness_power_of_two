/* gcc -O3 -march=native -ffp-contract=off -fopenmp certify_phi_zero.c -lm -o certify_phi_zero */
#include <assert.h>
#include <math.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
typedef __int128 Z;
/* Test the signed polynomial inequalities at dyadic points in [-1,1].
   The degree-seven Chebyshev polynomial has denominator n^7 there. */
static void test_polynomial(void) {
    const Z n=1<<14;
    Z n2=n*n,n4=n2*n2,n6=n4*n2,n7=n6*n;
    Z margin=(Z)1000000*n7;
    for (Z i=-n;i<=n;i++) {
        Z i2=i*i,i3=i*i2,i5=i3*i2,i7=i5*i2;
        Z p=2150005*n7+2*(822619*i*n6+425000*(2*i2*n-n*n2)*n4
            +155354*(4*i3-3*i*n2)*n4
            +22027*(64*i7-112*i5*n2+56*i3*n4-7*i*n6));
        Z g=1000000*(4*i2+2*i*n-n2)*n4*n;
        Z d=p-(g>0?g:-g);
        if(d<margin) margin=d;
    }
    /* Second derivative bounds for T7,T3,T2,g are 784,24,4,8. */
    printf("polynomial grid margin %.10g\n",(double)margin/1e6/(double)n7);
    assert(margin>n7);
}
int main(int argc,char **argv) {
    test_polynomial();
    int r=argc>1?atoi(argv[1]):21;
    assert(r>=5 && r<=26);
    unsigned R=1u<<r,mask=R-1,inv=1;
    while ((5*inv&mask)!=1) inv+=2;
    const int d[2][6]={{0,-2,2},{-1,1,-3,3,-7,7}};
    const unsigned w[2][6]={{2150005,425000,425000},{822619,822619,155354,155354,22027,22027}};
    uint64_t *a=malloc(R*sizeof(uint64_t)),*b=malloc(R*sizeof(uint64_t));
    assert(a && b);
    for (unsigned j=0;j<R;j++) a[j]=10000000000ULL;
    unsigned best=4000000;
    for(int it=1;it<=110;it++) {
        unsigned peak=0;
        #pragma omp parallel for reduction(max:peak) schedule(static)
        for(unsigned c=0;c<R;c++) {
            unsigned p=c&1;
            uint64_t s0=0,s1=0;
            for(int j=0;j<(p?6:3);j++) {
                unsigned t=(((c+2*R-d[p][j])/2)*inv)&mask;
                s0+=a[t]*w[p][j]; s1+=a[t^(R/2)]*w[p][j];
            }
            uint64_t sum=s0>s1?s0:s1;
            assert(a[c]>0 && a[c]<1000000000000ULL);
            uint64_t bound=(sum+a[c]-1)/a[c];
            assert(bound<UINT32_MAX);
            if(bound>peak) peak=bound;
            b[c]=(sum+1250000)/2500000;
        }
        if(peak<best) best=peak;
        if(it%5==0 || peak<=2500005) printf("r=%d it=%d peak=%u best=%u per million\n",r,it,peak,best);
        uint64_t *tmp=a;a=b;b=tmp;
        if(peak<=2500005) break;
    }
    free(a);free(b);return 0;
}
