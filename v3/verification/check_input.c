/* A cheap check of coefficient magnitudes, without the large transforms.
   The coefficients used by the comparison programs are the parsed doubles.
   A per-operation upper bound follows by rounding one double upwards. */
#include <assert.h>
#include <fenv.h>
#include <math.h>
#include <stdio.h>
int main(void) {
    assert(fegetround()==FE_TONEAREST);
    FILE *f=fopen("m6_mean.poly","r"); assert(f);
    int m,N;
    assert(fscanf(f,"%d%d",&m,&N)==2 && m==6 && N==1000000);
    double W=0, energy[64]={0};
    for(int i=0;i<N;i++) {
        int j; double x;
        assert(fscanf(f,"%d%lf",&j,&x)==2 && j==i && isfinite(x));
        if(!i)assert(x>0 && x<21.734535);
        double square=nextafter(x*x,INFINITY);
        for(int k=0;k<=(i!=0);k++) {
            int c=(k?N-i:i)%64;
            energy[c]=nextafter(energy[c]+square,INFINITY);
            W=nextafter(W+fabs(x),INFINITY);
        }
    }
    char end;
    assert(fscanf(f," %c",&end)==EOF && feof(f));
    fclose(f);
    double peak=0;
    for(int c=0;c<64;c++)peak=fmax(peak,energy[c]);
    assert(W<21627.573 && peak<902);
    printf("%d coefficients. Absolute mass < 21627.573, sum of squares per carry < 902.\n",N);
}
