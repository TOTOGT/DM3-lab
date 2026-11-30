import numpy as np, mpmath as mp, math
mp.mp.dps=25
a=10.0; d=2*a-1; tau=0.7; A=a+1j*tau
def sieve(M):
    s=np.ones(M+1,bool); s[:2]=False
    for i in range(2,int(M**.5)+1):
        if s[i]: s[i*i::i]=False
    return np.nonzero(s)[0]
M=2_000_000
P=sieve(M)
Ns=[];Lam=[]
for p in P:
    q=int(p)
    while q<=M:
        Ns.append(q); Lam.append(math.log(p)); q*=int(p)
Ns=np.array(Ns,float); Lam=np.array(Lam); order=np.argsort(Ns); Ns=Ns[order]; Lam=Lam[order]
lg=np.log(Ns); x=d*lg
def L1(n,x):  # L^{(1)}_{n-1}(x) by recurrence, float64
    L0=np.ones_like(x); L1_=2-x   # L_0, L_1 (alpha=1)
    if n-1==0: return L0
    for k in range(1,n-1):
        L0,L1_=L1_,((2*k+2-x)*L1_-(k+1)*L0)/(k+1)
    return L1_
# check against mpmath
print('recurrence check', L1(20,np.array([5.0]))[0], float(mp.laguerre(19,1,5.0)))
def S(u): return (1-d/u)**(1)  # placeholder
def Sn(n,u): return (1-d/u)**(n-1)/u**2
def gam_pole(n):
    g=mp.nsum(lambda k: Sn(n,A+2*k),[0,mp.inf]); pol=Sn(n,A)+Sn(n,A-1)
    return complex(g-pol)
Z=[mp.zetazero(k) for k in range(1,301)]; T=float(Z[-1].imag)
def zero_side(n):
    s=0
    for r in Z:
        for rho in (r,mp.conj(r)):
            w=1-d/(A-rho); s+=-d**2/(A-rho)**2*w**(n-1)
    f=lambda t:(mp.log(t/(2*mp.pi))/(2*mp.pi))*(1/(A-0.5-1j*t)**2+1/(A-0.5+1j*t)**2)
    s+=-d**2*mp.quad(f,[T,mp.inf])   # density tail: numerical only
    return complex(s)
for n in (30,60):
    Lg=L1(n,x)
    terms=Lam*lg*np.exp(-A*lg)*Lg/n
    Cz=zero_side(n); gp=gam_pole(n)
    print(f'n={n}  4n/d={4*n/d:.2f}  zero-side C_n={Cz:.5g}')
    for mult in (1,2,3,4,5,6):
        X=math.exp(mult*n/d)
        if X>M: break
        sel=Ns<=X
        partial=d**2*(gp+terms[sel].sum())
        absum=d**2*np.abs(terms[sel]).sum()
        print(f'  log X/(n/d)={mult}:  |C_n^(X)-C_n|={abs(partial-Cz):.3g}   sum|terms|={absum:.3g}   e^(2n/d)={math.exp(2*n/d):.3g}')
