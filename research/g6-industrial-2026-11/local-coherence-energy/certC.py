# Certified (ball arithmetic) evaluation of C_n(tau) for zeta, independent of zeros and primes:
#  C_n = d^2 sum_{j=0}^{n-1} C(n-1,j) d^j (j+2) l_{j+2},  where log F(A+h) = sum l_m h^m,  F = s(s-1) pi^{-s/2} Gamma(s/2) zeta(s)
import sys
from flint import acb, acb_series, arb, ctx
from math import comb
def Cn(n, a, tau, prec=400):
    ctx.prec=prec; ctx.cap=n+6
    d=2*a-1
    A=acb(a,tau)
    x=acb_series([A,1])
    logF = x.log() + (x-1).log() - (x/2)*acb(1).pi().log() + (x/2).lgamma() + x.zeta().log()
    l=logF.coeffs()
    tot=acb(0)
    for j in range(n):
        tot += comb(n-1,j)*acb(d)**j*(j+2)*l[j+2]
    return d*d*tot
if __name__=='__main__':
    for n in (2,3,4):
        print(n, Cn(n,2,0.7).str(12))
