/* Reconcile the saved finite comparisons. No transfer iterations here.
   Run from verification, or pass a replacement results directory. */
#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <string.h>
enum { A=625, Q=15625, P=78125, M=390625 };
static const char *dir="results";
static const int mod[]={0,0,A,3125,Q,P,M};
static double raw[7][M], local[M], weighted[3][M];
static char line[2048];
static FILE *open_log(const char *file){
    char name[2048];
    assert(snprintf(name,sizeof(name),"%s/%s",dir,file)<(int)sizeof(name));
    FILE *f=fopen(name,"r");
    if(!f)perror(name);
    assert(f);
    return f;
}
static void improve(double *p, double x){
    assert(isfinite(x)&&x>4.0&&x<6);
    if(!*p||x<*p)*p=x;
}
/* Allow 0.00005 for the printed sixth power and 0.00000005 for its
   root. The final grouping allows a full 0.000001 on the root. */
static void check_sixth_power(double root,double power){
    double t=root+0.0000005;
    t*=t;
    assert(power>14000 && t*t*t>power+.00006);
}
/* Below level five the sweep prints only rows that must be split.
   Check the sizes, parent memberships and positive tests in both sweeps.
   The coarser sweep has one unresolved slope with five further lifts. */
static void sweep(int global){
    memset(raw,0,sizeof(raw));
    int q,d,n,u,r,i,prev=0,level=2,seen=0,pending=0,exception=0,last=-1;
    double x,limit=global?4.66999:4.430,child[5]={0};
    FILE *f=open_log(global?"check_last_cone.out":"sweep430.out");
    while(fgets(line,sizeof(line),f)){
        if(sscanf(line,"q=%d lambda=%d r=%d upper=%lf",&q,&d,&r,&x)==4){
            assert(level==q&&q<=6&&d>0&&d<mod[q]&&d%5&&d%A<=312);
            assert(q==2||raw[q-1][d%mod[q-1]]>limit);
            assert(!raw[q][d]&&x>4&&x<6);
            raw[q][d]=x; seen++;
            if(x>limit){pending++; exception=d;}
        }else if(sscanf(line,"Done q=%d count=%d unresolved=%d kept=%lf",&q,&n,&u,&x)==4){
            assert(q==level&&n==(q==2?250:prev*5));
            assert(u==pending&&seen==(q<5?u:n)&&x<=limit+1e-9);
            assert(x+1e-8<(global?4.6696:4.431));
            prev=u; seen=pending=0; level++;
        }else if(sscanf(line,"r=%d q=7 Lambda2=%d",&r,&d)==2){
            assert(global&&level==7&&d%M==exception&&d>=0&&d<5*M);
            last=d/M;
        }else if(last>=0&&sscanf(line," %d lower-estimate %*f upper %*f best %lf",&i,&x)==2){
            if(x<4.6696)improve(child+last,x);
        }
    }
    fclose(f);
    assert(level==(global?7:6)&&!seen);
    if(global){
        assert(prev==1&&exception==103192);
        for(i=0;i<5;i++)assert(child[i]&&child[i]+1e-8<4.6696);
        puts("Uniform digit bound 4.6696 checked including all five last lifts.");
    }else assert(prev==49);
}
static void refinements(const char *name){
    FILE *f=open_log(name);
    FILE *schedule=!strcmp(name,"refinements.out")?fopen("refinements.txt","r"):NULL;
    if(!strcmp(name,"refinements.out"))assert(schedule);
    int d,m,q,nb,it,used=0,active=0,level=0,bins=0;
    double x,power,lo,hi,best=1e5;
    while(fgets(line,sizeof(line),f)){
        if(sscanf(line,"=== Certifying %d-bin q=%d cone lam=%d",&nb,&q,&d)==3){
            assert(!active);active=d;level=q;bins=nb;best=1e5;
            continue;
        }
        int n=sscanf(line," CERT(ALL) it %d: t <= %lf (T^6 <= %lf) V in [%lf, %lf]",
                     &it,&x,&power,&lo,&hi);
        if(n>=3){
            assert(active && (n==3||n==5));
            if(n==5)assert(lo>.0801&&hi<1.0099);
            else assert(level==1&&bins==16);
            check_sixth_power(x,power);
            best=fmin(best,x);
            continue;
        }
        if(sscanf(line,"CERTIFIED q=0 d3=%d: t <= %lf (T^6 <= %lf",&d,&x,&power)==3){
            check_sixth_power(x,power);
            assert(d>0&&d<Q&&d%5); improve(&weighted[0][d],x); used++; continue;
        }else if(sscanf(line," >>> CERTIFIED %d-bin q=%d lam=%d (mod %d): t <= %lf",&nb,&q,&d,&m,&x)==5){
            assert((q==1||q==2)&&m==(q==1?P:M)&&d>0&&d<m&&d%5);
            assert(nb==bins&&q==level&&d==active&&x==best);
            active=0;
            improve(&weighted[q][d],x); used++; continue;
        }else if(sscanf(line,"q=6 lam=%d: %d lower-estimate %*f upper %*f best %lf",&d,&it,&x)!=3)continue;
        int id,steps;
        assert(schedule&&fscanf(schedule,"%d%d",&id,&steps)==2&&id==d&&it>0&&it<=steps);
        assert(d>0&&d<M&&d%5&&raw[5][d%P]>4.430&&!local[d]); improve(local+d,x); used++;
    }
    if(schedule){
        assert(used==220&&fscanf(schedule,"%d",&d)==EOF);
        fclose(schedule);
    }
    fclose(f);assert(used && !active);
}
int main(int argc,char **argv){
    if(argc==2)dir=argv[1];
    sweep(1);sweep(0);
    const char *names[]={"refinements.out","weighted_zero.out",
        "cert_q1_25067.log","cert_q1_6cones.log","cert_q1_warm9.log","cert_q1_extra.log",
        "cert_q2_A.log","cert_q2_B.log","cert_q2_C.log","cert_q2_D.log","cert_q2_E.log"};
    for(size_t i=0;i<sizeof(names)/sizeof(*names);i++)refinements(names[i]);
    const double b[]={4.431,4.452,4.479,4.552,4.6696},t[]={5.316,5.270,5.215,5.114,5.01223};
    const int expected[]={156142,38,16,45,9};
    int used[5]={0},total=0,member[5][108];
    double maxb[5]={0},maxt[5]={0};
    for(int d=1;d<M;d++){
        if(d%5==0||d%A>312)continue;
        total++;
        double x=4.430,y=5.31592;
        int q=2;
        for(;q<=5;q++)if(raw[q][d%mod[q]]<=4.430)break;
        if(q==6){
            x=raw[5][d%P];assert(x>4.430);
            if(local[d])x=fmin(x,local[d]);
            int a=16*d%Q;if(a>Q/2)a=Q-a;
            if(weighted[0][a])y=fmin(y,weighted[0][a]);
            if(weighted[1][d%P])y=fmin(y,weighted[1][d%P]);
            if(weighted[2][d])y=fmin(y,weighted[2][d]);
        }
        x=fmin(4.6696,x+.000001); y+=.000001;
        int j=0;
        while(j<5&&(x>b[j]||y>t[j]))j++;
        assert(j<5);
        if(j){assert(used[j]<108);member[j][used[j]]=d;}
        used[j]++; maxb[j]=fmax(maxb[j],x); maxt[j]=fmax(maxt[j],y);
    }
    for(int j=0;j<5;j++){
        printf("Row %d pairs %d maxima %.9f %.9f\n",j+1,used[j],maxb[j],maxt[j]);
        assert(used[j]==expected[j]);
        if(j){
            printf("Lambda");
            for(int i=0;i<used[j];i++)printf(" %d",member[j][i]);
            printf("\n");
        }
    }
    assert(total==156250);
    return 0;
}
