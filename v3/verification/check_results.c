/* Threshold checks on the numerical reports. Recompute the underlying
   comparisons with reproduce.sh. Never use these tests in their place. */
#include <assert.h>
#include <math.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static const char *dir;
static char buf[2048];
static FILE *open_file(const char *file){
    char path[2048]; assert(snprintf(path,sizeof(path),"%s/%s",dir,file)<(int)sizeof(path));
    FILE *f=fopen(path,"r"); if(!f)perror(path);
    assert(f);return f;
}
static void limit(const char *file,const char *prefix,const char *label,double lo,double hi){
    FILE *f=open_file(file);int found=0;
    while(fgets(buf,sizeof buf,f)){
        if(strncmp(prefix,buf,strlen(prefix)))continue;
        char *p=strstr(buf,label);if(!p)continue;
        p+=strlen(label);char *end;
        double x=strtod(p,&end);
        if(end==p||!(lo<x&&x<hi)){
            fprintf(stderr,"%s failed for %s at %.15g\n",file,label,x);exit(EXIT_FAILURE);
        }
        found++;
    }
    fclose(f);
    if(found!=1){fprintf(stderr,"%s, expected one %s %s, got %d\n",file,prefix,label,found);exit(EXIT_FAILURE);}
}
static void moments(void){
    limit("fine.out","cells [0,12160)","mean <= ",1,1.313771);
    limit("fine.out","cells [12160,25600)","mean <= ",1,1.773413);
    limit("fine.out","cells [0,25600)","mean <= ",1,1.537879);
    limit("phi_zero.out","polynomial grid margin","margin ",4.99e-6,5.01e-6);
    limit("phi_zero.out","r=25 it=85 ","peak=",2500000,2500032.5);
    limit("pair.out","135 ","best ",2.5,2.563645);
    FILE *f=open_file("phi_ten.out");int seen=0;double q=0,r;
    while(fgets(buf,sizeof buf,f)){
        if(sscanf(buf,"h=10 B=60 q=%lf",&q)==1)continue;
        if(sscanf(buf," step=54 best=%lf",&r)==1){
            if(q==3.5){assert(r>7&&r<7.247333);seen|=1;}
            if(q==3){assert(r>5&&r<5.011372);seen|=2;}
        }
    }
    fclose(f);assert(seen==3);
    limit("abs35.out","file=","mass=",21000,21627.573);
    limit("abs35.out","m=6 bits=27 ","grid_lower=",.00466608,.005);
    limit("abs35.out","m=6 bits=27 ","curvature=",0,.00466168);
    limit("abs35.out","m=6 bits=27 ","guard=",0,.00000373);
    limit("abs35.out","stored polynomial","c0=",21,21.734535);
    limit("abs35.out","stored polynomial","renewal_bound=",0,.000020027);
    limit("abs35.out","it 10 ","guarded_best=",250000,254591);
    limit("spline5.log","fourth ","guard ",0,.00515);
    limit("spline5.log","weighted max ","max ",0,12);
    limit("spline5.log","renew1 depth 5 ","Wupper ",7500,7531.565);
    limit("spline5.log","renew1 depth 5 ","eps ",0,.000001);
    limit("spline5.log","renew3 depth 5 ","Wupper ",4300,4339.732);
    limit("spline5.log","renew3 depth 5 ","eps ",0,.001026);
    f=open_file("spline5.log");seen=0;
    while(fgets(buf,sizeof buf,f)){
        char *p=strstr(buf,"p=3 root ");
        if(p&&(p=strstr(p,"raw "))&&sscanf(p,"raw %lf",&r)==1&&r>8400&&r<8431.491)seen++;
    }
    fclose(f);assert(seen);
    limit("mu_corr.out","T 256 iter 10 ","ratio ",18,18.8417984);
    limit("digit_cert.out","depth 11 ","epsilon ",0,.01403165);
    limit("phi_corr.out","step=54 ","best=",428,428.877775);
    puts("Moment and correlation thresholds passed.");
}
int main(int argc,char **argv){
    assert(argc==3);dir=argv[1];
    if(!strcmp(argv[2],"moments"))moments();
    else{
        assert(!strcmp(argv[2],"slopes"));
        limit("exact.out","  t <= ","t^6 <= ",22000,22566.62);
        FILE *f=open_file("exact.out");
        int k=0,n,total,d,previous=0,count=0;
        double x,y;
        while(fgets(buf,sizeof buf,f)){
            if(sscanf(buf," Slopes > %*f needing slope-specific V_{d3}: %d / %d (max accepted = %lf",
                      &n,&total,&x)==3){
                assert(n==45&&total==6250&&x>5&&x+.000001<5.31592);
                count++;
            }
            if(sscanf(buf," [ %d/ %d] d3= %d: global-V=%lf -> slope-specific V=%lf",
                      &n,&total,&d,&x,&y)==5){
                k++;
                assert(n==k&&total==45&&d>previous&&d<7813&&d%5);
                assert(x>=5.316&&y>4&&y+.000001<5.31592);
                previous=d;
            }
        }
        fclose(f);assert(k==45&&count==1);
        puts("Uniform six-place threshold passed.");
    }
}
