import numpy as np, math, mpmath as mp
from math import comb
from flint import acb, ctx
from certC import Cn
a=2.0; tau=0.7; d=2*a-1; A=complex(a,tau)
X=int(1e8)
# sieve + Lambda
s=np.ones(X+1,bool); s[:2]=False
for i in range(2,int(X**.5)+1):
    if s[i]: s[i*i::i]=False
P=np.nonzero(s)[0].astype(np.float64); del s
Ns=[P]; Ls=[np.log(P)]
q=P*P; k=2
while True:
    m=q<=X
    if not m.any(): break
    Ns.append(q[m]); Ls.append(np.log(P[m])); q=q[m]*P[m] if False else None; break
# prime powers p^k, k>=2
Ns=[P]; Ls=[np.log(P)]
cur=P.copy(); base=P
k=2
while True:
    cur=base[:len(cur)]*cur if False else cur
    break
# simple loop over k
Ns=[P]; Ls=[np.log(P)]
k=2
while 2**k<=X:
    pk=P**k; m=pk<=X
    Ns.append(pk[m]); Ls.append(np.log(P[m])); k+=1
Ns=np.concatenate(Ns); Lam=np.concatenate(Ls)
lg=np.log(Ns); x=d*lg
def L1(n,x):
    L0=np.ones_like(x); L1_=2-x
    for kk in range(1,n-1):
        L0,L1_=L1_,((2*kk+2-x)*L1_-(kk+1)*L0)/(kk+1)
    return L0 if n==1 else L1_
def gam_pole_cert(n):
    ctx.prec=200
    A_=acb(a,tau); tot=acb(0)
    for j in range(n):
        tot+= comb(n-1,j)*acb(-d)**j * acb(2)**(-(j+2)) * (acb(j+2)).zeta(A_/2) if False else comb(n-1,j)*acb(-d)**j * acb(2)**(-(j+2)) * acb(j+2).zeta(A_/2)
    def Sn(u): return (1-d/u)**(n-1)/u**2
    pol=Sn(A_)+Sn(A_-1)
    return tot-pol
def f_bound(n):
    # f(x)=log x * x^{-a} * P_n(d log x),  P_n(y)=(1/n) sum_j C(n,j+1) y^j/j!
    def f(xx):
        u=mp.log(xx); return u*mp.e**(-a*u)*sum(mp.binomial(n,j+1)*(d*u)**j/mp.factorial(j) for j in range(n))/n
    return f
def tail_bound(n,X0,c=0.94):
    f=f_bound(n)
    main=mp.quad(f,[X0,10**3*X0,mp.inf])
    # eps(x)=c sqrt(x) valid <=1e19 (Buthe, UNVERIFIED citation); beyond use RS 1.03883x
    edge=f(X0)*c*mp.sqrt(X0)
    intE=mp.quad(lambda xx: c*mp.sqrt(xx)*abs(mp.diff(f,xx)),[X0,10*X0,100*X0,mp.inf])
    rs=1.03883
    return main, edge, intE, main+edge+intE
for n in (2,3,4):
    Cc=Cn(n,a,tau)
    gp=gam_pole_cert(n)
    terms=Lam*lg*np.exp(-A*lg)*L1(n,x)/n
    ar=d*d*(complex(gp.real.mid(),gp.imag.mid())+terms.sum())
    diff=abs(ar-complex(Cc.real.mid(),Cc.imag.mid()))
    main,edge,intE,tb=tail_bound(n,X)
    print(f'n={n}: C_cert={Cc.str(10)}   arith(X=1e8)={ar:.10f}  |diff|={diff:.2e}   rigorous-style tail bound*d^2 = {float(d*d*tb):.2e} (main {float(d*d*main):.1e}, edge {float(d*d*edge):.1e}, intE {float(d*d*intE):.1e})')

print('--- signed PNT-integral correction (numerical, NOT interval-certified) ---')
mp.mp.dps=30
for n in (2,3,4):
    Cc=Cn(n,a,tau)
    gp=gam_pole_cert(n)
    terms=Lam*lg*np.exp(-A*lg)*L1(n,x)/n
    ar=d*d*(complex(gp.real.mid(),gp.imag.mid())+terms.sum())
    def Lm(u): return sum(mp.binomial(n,j+1)*(-d*u)**j/mp.factorial(j) for j in range(n))
    phi=lambda u: u*mp.e**(-(A-1)*u)*Lm(u)/n   # substituting x=e^u : integral of log x x^{-A} L dx/n = u e^{-(A-1)u} L du
    tailint=mp.quad(phi,[math.log(X),math.log(X)+20,math.log(X)+80,mp.inf])
    corr=ar+d*d*complex(tailint)
    print(f'n={n}: |C_cert - (arith+PNT tail)| = {abs(corr-complex(Cc.real.mid(),Cc.imag.mid())):.2e}')
