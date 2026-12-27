/* The five slope classes and the final exponents. */
#define main subsqrt_main
#include "check_subsqrt.c"
#undef main
static const I one={1,1},five={5,5};
static I test(I t,I D,I p,I q,I dq,I lambda){
    I e=add(sub(p,exact(2)),ratio(times(2,p),q));
    I result=mul(power(ratio(t,D),e),mul(lambda,square(ratio(dq,D))));
    assert(result.hi<1);
    return result;
}

static void check_new(I b,I t,I u,I v){
    printf("\nb <= %.6f, t <= %.6f\n",b.hi,t.hi);
    I r=dec(2.500001),ell=dec(1.582161),z0=dec(2.500032),lambda=dec(2.56365);
    assert(dec(21.734535).hi<power(dec(1.670547),exact(6)).lo);
    assert(ratio(mul(dec(21627.573),dec(1.000020027)),exact(64)).hi<power(dec(2.639205),exact(6)).lo);
    assert(dec(254591).hi<power(dec(1.808928),exact(21)).lo);
    assert(dec(22566.62).hi<power(dec(5.31592),exact(6)).lo);
    I bg=dec(4.6696),a=dec(3.95541),D=dec(4.17643),rho=dec(1.711272),d35=dec(1.761024);
    assert(mul(r,ell).hi<a.lo && mul(dec(2.639205),ell).hi<D.lo && mul(dec(1.670547),z0).hi<D.lo);
    show("A contraction",test(b,a,u,exact(3.5),d35,lambda));
    show("T contraction",test(t,D,v,exact(3.5),dec(1.808928),lambda));
    I W=dec(2.9809),U=dec(2.671),L=dec(4.7163),p=dec(3.82255);
    I q=dec(4.15),d3=dec(1.826952);
    I tb=mul(mul(power(U,ratio(exact(2),exact(3))),rho),power(five,ratio(one,exact(3))));
    I wc=ratio(mul(dec(7531.565),dec(1.000001)),exact(32));
    I uc=ratio(mul(dec(4339.732),dec(1.001026)),exact(32));
    assert(wc.hi<power(W,five).lo && uc.hi<power(U,five).lo);
    assert(dec(8431.491).hi<power(d3,exact(15)).lo);
    assert(dec(5.011372).hi<power(rho,exact(3)).lo && dec(7.247333).hi<power(d35,exact(3.5)).lo);
    assert(mul(W,ell).hi<L.lo && add(ratio(one,q),ratio(one,u)).hi<.5);
    show("low mass",mul(W,ell));show("uniform sum",tb);
    show("slope sum contraction",test(tb,L,q,exact(3),d3,lambda));
    I drift=ratio(mul(mul(r,power(lambda,exact(.5))),mul(z0,dec(1.81))),mul(a,L));
    assert(drift.hi<1);
    I c=dec(3.27045),G=dec(20.598),M=dec(33.896),Z=dec(428.878);
    assert(mul(ratio(exact(325),exact(16)),add(one,dec(.01403165))).hi<G.lo);
    assert(power(dec(18.841799),exact(6)).hi<power(M,five).lo);
    I c0=power(mul(mul(five,G),mul(M,Z)),ratio(one,exact(12)));
    I gain=square(ratio(mul(a,L),square(c)));
    assert(c0.hi<c.lo);
    show("block norm",square(c0));show("length base",c0);
    show("k base squared",gain);show("valuation drift",drift);
    I eps=ln(ratio(b,a)),d=ln(ratio(b,D)),h=ln(ratio(a,c)),w=times(.5,ln(gain));
    I xi=sub(one,ratio(one,u)),alpha=ratio(h,sub(w,h));
    I kappa=ratio(sub(xi,exact(.5)),sub(w,h));
    I gmin=sub(ratio(one,v),mul(kappa,d));
    I upmin=sub(ratio(exact(3),v),xi);
    I dnmax=add(sub(ratio(exact(2),v),xi),mul(kappa,eps));
    assert(d.lo>0 && eps.lo>d.hi && h.lo>0 && w.lo>h.hi && xi.lo>.5 && kappa.lo>0);
    assert(gmin.lo>0 && upmin.lo>0 && dnmax.hi<0);
    show("kink slope min",gmin);show("left slope min",upmin);show("right slope max",dnmax);
    I vd=mul(v,d);
    I p3=sub(p,exact(3));
    I x=ratio(mul(vd,sub(p3,alpha)),sub(one,mul(vd,kappa)));
    I delta=sub(alpha,mul(kappa,x));
    assert(x.lo>0 && delta.lo>0 && delta.hi<.55 && alpha.hi<.55 && p3.lo>.55 && p3.hi<1);
    I logS=add(mul(p,ln(b)),times(2,sub(ratio(x,v),d)));
    logS=sub(sub(logS,mul(add(one,delta),eps)),mul(xi,x));
    I balance=ratio(power(r,times(2,p)),five);
    I rel=ratio(increasing(logS,mpfr_exp),balance);
    I tail=ratio(mul(times(3,r),power(bg,sub(p,one))),times(5,balance));
    I expnt=ratio(sub(times(2,mul(p,ln(r))),ln(five)),mul(sub(times(2,p),one),ln(five)));
    show("critical x",x);show("critical delta",delta);show("worst/balance",rel);
    show("valuation ratio",tail);show("counting exponent",expnt);
    assert(rel.hi<dec(.999996).lo && tail.hi<dec(.528).lo && expnt.hi<dec(.504512581).lo);
}
int main(void){
    mpfr_init2(z,160);
    check_new(dec(4.431),dec(5.316),dec(5.0668),dec(3.2034));
    check_new(dec(4.452),dec(5.270),dec(4.9151),dec(3.2756));
    check_new(dec(4.479),dec(5.215),dec(4.7379),dec(3.3702));
    check_new(dec(4.552),dec(5.114),dec(4.3391),dec(3.5728));
    check_new(dec(4.6696),dec(5.01223),dec(3.86797),dec(3.82626));
    mpfr_clear(z);mpfr_free_cache();return 0;
}
