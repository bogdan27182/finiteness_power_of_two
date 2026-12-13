"""Check affine and quadratic lifts, Fourier groups and the two depth-40 examples."""
from itertools import product
from math import prod
from collections import Counter
import sys
if not __debug__:
    sys.exit("Run the cross-check with assertions enabled")
def ok(x):
    return set(str(x)) <= set("01234")

def check_lifts():
    count = 0
    for J in range(3,8):
        N = 5**(J-1)
        w = J//2
        s = J-w
        b = 2*s+w
        Q = 5**w
        P = 4*5**(s-1)
        H = (pow(2,P,5**b)-1)//5**s
        assert H%5
        for tau in [0,5,50,5550,-19,5*10**(b-1)+505,10**b+133]:
            for m0 in range(N,N+P):
                low = (pow(2,m0,10**J)-tau)%10**J
                if not ok(low % 10**s):
                    continue
                v = (low//10**s)%2**w
                d = (low//10**s)//2**w
                c = pow(2,m0-J,Q)*H%Q
                assert c%5
                seen = set()
                for t in range(Q):
                    m = m0 + t*P
                    y = (c*t+d)%Q
                    actual = pow(2,m,10**b)
                    direct = (actual-tau)%10**J
                    assert direct == low%10**s + 10**s*(v+2**w*y)
                    assert ok(direct) == ok(v+2**w*y)
                    tri = t*(t-1)//2
                    assert actual == pow(2,m0,10**b)*(1+5**s*H*t+5**(2*s)*H**2*tri)%10**b
                    if ok(direct): seen.add(y)
                    count += 1
                assert len(seen)==sum(ok(v+2**w*y) for y in range(Q))
    print(count, "translated affine and quadratic lifts checked for J=3 through 7.")

def check_groups():
    coeff = {0:2000,1:1115,3:364,5:204,7:150,9:180,10:131,20:127,40:24}
    freq = list(coeff)+[-k for k in coeff if k]
    for h in range(1,5):
        seen = set()
        masses = Counter()
        for eps in product(freq, repeat=h):
            F = sum(a*100**i for i,a in enumerate(eps))
            assert F not in seen
            seen.add(F)
            if F==0:
                assert not any(eps)
                continue
            i = next(i for i,e in enumerate(eps) if e)
            assert F%(5**(2*i))==0 and F%(5**(2*i+2))!=0
            masses[i] += prod(coeff[abs(a)] for a in eps)
        assert all(masses[i]==2000**i*4590*6590**(h-1-i) for i in range(h))
    print("Exact Fourier masses, uniqueness and valuations checked for products of lengths 1 through 4.")

def check_examples():
    for m,expected in [(28716527684727549,0),(139961797405090049,8)]:
        W=pow(2,m,10**41)
        assert ok(W%10**40) and W//10**26%10**14 == 32110321314234
        assert W//10**40==expected and m%20==9 and m<4*5**25
    print("Both depth-40 examples checked.")

check_lifts()
check_groups()
check_examples()
