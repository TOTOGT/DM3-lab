import numpy as np, scipy.linalg as sl, itertools
from scipy.integrate import solve_ivp
np.set_printoptions(precision=4,suppress=True,linewidth=150)
rng=np.random.default_rng(7)
# A. dimer self-trapping threshold: all norm P on site 0, i psi' = -J A psi + lam|psi|^2 psi
print("A. DNLS dimer: min <|psi0|^2>/P over t vs lam*P/J (self-trapping if never drops below 1/2)")
def dimer(lamP,J=1.0,P=1.0,T=60):
    A=np.array([[0,1],[1,0]],float); lam=lamP/P
    f=lambda t,y:(lambda p:-1j*(-J*A@p+lam*np.abs(p)**2*p))(y[:2]+1j*y[2:]).view(float) if False else None
    def rhs(t,y):
        p=y[:2]+1j*y[2:]; d=-1j*(-J*A@p+lam*np.abs(p)**2*p); return np.r_[d.real,d.imag]
    s=solve_ivp(rhs,[0,T],[np.sqrt(P),0,0,0],rtol=1e-10,atol=1e-12,dense_output=True)
    t=np.linspace(0,T,6001); y=s.sol(t); return (y[0]**2+y[2]**2).min()/P
for lp in [1,2,3,3.9,4.0,4.1,5,8]:
    print(f"  lam*P/J={lp:4.1f}: min n0/P={dimer(lp):.3f}")
print("  -> transition at lam*P/J = 4 (matches the 4J/(lam P) structure of criticalRadiusNorm; definitions of a,P in CatGT not re-derived)")
# B. noise robustness of PST vs uniform chain: random detuning/coupling errors
print("\nB. Perfect-state-transfer fidelity under 5% static coupling error / detuning (200 trials), N=6")
def pst(N,cerr,derr,trials=200):
    j=np.arange(1,N); k0=0.5*np.sqrt(j*(N-j)); out=[]
    for _ in range(trials):
        k=k0*(1+cerr*rng.standard_normal(N-1)); d=derr*rng.standard_normal(N)
        H=np.diag(k,1)+np.diag(k,-1)+np.diag(d); out.append(abs(sl.expm(-1j*H*np.pi)[N-1,0])**2)
    return np.mean(out),np.min(out)
for ce,de in [(0,0),(.05,0),(0,.05),(.05,.05),(.01,.01)]:
    m,mn=pst(6,ce,de); print(f"  coupling err {ce:.2f}, detuning {de:.2f}: mean F={m:.3f} min F={mn:.3f}")
# C. damping: transfer under loss, classical amplitude decay exp(-g t) at t=pi
print("\nC. Loss: amplitude transfer |U|e^{-g pi}, N=6 PST chain:",[round(np.exp(-g*np.pi),3) for g in (0.01,0.05,0.2)])
# D. Delayed coupling toy: two oscillators x1''+w^2 x1 = k x2(t-tau); stability via max Re root of char eq
print("\nD. Delay: x1''+2g x1'+w^2 x1 = k x2(t-tau), symmetric; mode x1=x2: s^2+2gs+w^2-k e^{-s tau}=0; max Re(s) over tau")
from scipy.optimize import fsolve
def maxre(g,w,k,tau):
    best=-9
    for w0 in np.linspace(0.3,2,25):
        for a0 in (-.05,0,.05):
            F=lambda v:(lambda s:[ (s*s+2*g*s+w*w-k*np.exp(-s*tau)).real,(s*s+2*g*s+w*w-k*np.exp(-s*tau)).imag])(v[0]+1j*v[1])
            v,info,ier,_=fsolve(F,[a0,w0],full_output=True)
            if ier==1 and v[1]>0.05: best=max(best,v[0])
    return best
for tau in [0,0.5,1,2,4,8]:
    print(f"  g=0.02 k=0.3 tau={tau}: max Re s(sym mode)={maxre(0.02,1,0.3,tau):.4f}   (antisym mode k->-k: {maxre(0.02,1,-0.3,tau):.4f})")
# E. Bose-Hubbard info transfer: single-particle & two-particle transfer 1->N, Krawczyk vs uniform, with U
def bh(N,M,kmat,U):
    B=[c for c in itertools.product(range(M+1),repeat=N) if sum(c)==M]; idx={b:i for i,b in enumerate(B)}
    H=np.zeros((len(B),)*2)
    for b,i in idx.items():
        H[i,i]+=0.5*U*sum(n*(n-1) for n in b)
        for a in range(N):
            for c in range(N):
                if kmat[a,c] and b[c]>0:
                    nb=list(b);amp=np.sqrt(nb[c]);nb[c]-=1;amp*=np.sqrt(nb[a]+1);nb[a]+=1
                    H[idx[tuple(nb)],i]+=kmat[a,c]*amp
    return B,H
print("\nE. Bose-Hubbard transfer: all M bosons from site 0 to site N-1 at t=pi (Krawczyk couplings, N=4) vs best uniform over t<=30")
N=4;j=np.arange(1,N);kj=.5*np.sqrt(j*(N-j));Kr=np.diag(kj,1)+np.diag(kj,-1);Ku=0.5*(np.diag(np.ones(N-1),1)+np.diag(np.ones(N-1),-1))
for M in [1,2,3]:
    for U in [0,0.2,1.0]:
        res=[]
        for K in (Kr,Ku):
            B,H=bh(N,M,K,U); i0=B.index(tuple([M]+[0]*(N-1))); i1=B.index(tuple([0]*(N-1)+[M]))
            ev,V=np.linalg.eigh(H); p0=np.zeros(len(B));p0[i0]=1
            f=lambda t:abs((V@(np.exp(-1j*ev*t)*(V.T@p0)))[i1])**2
            res.append((f(np.pi), max(f(t) for t in np.linspace(0,30,1501))))
        print(f"  M={M} U={U:3.1f}: Krawczyk F(pi)={res[0][0]:.3f} (best t<=30: {res[0][1]:.3f});  uniform best t<=30={res[1][1]:.3f}")
