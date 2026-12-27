/* The final comparisons use printed roots enlarged by at least 1e-6.
   Check the root against the unrounded sixth power with ample room
   for the three roundings in the test. */
static double checked_root(double x) {
    double r=pow(x,1./6),u=r+1.e-8,t=u*u;
    assert(x>0 && isfinite(x) && r>0 && isfinite(r) && t*t*t>x*(1.+1.e-12));
    return r;
}
