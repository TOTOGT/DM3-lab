import numpy as np, scipy.linalg as sl
from scipy.optimize import minimize
np.set_printoptions(precision=5,suppress=True,linewidth=150)
def spin_ops(N):
    s=(N-1)/2; m=-s+np.arange(N)
    Sp=np.zeros((N,N))
    for i in range(N-1): Sp[i+1,i]=np.sqrt((s-m[i])*(s+m[i]+1))
    Sx=(Sp+Sp.T)/2; return Sx
def chain(N,J0=1.0):
    j=np.arange(1,N); k=J0*np.sqrt(j*(N-j)); return np.diag(k,1)+np.diag(k,-1)
print("B1. H = 2 J0 S_x (spin s=(N-1)/2) vs chain J_j=J0 sqrt(j(N-j)): max|diff|")
for N in range(2,13): print(f" N={N}: {np.abs(chain(N)-2*spin_ops(N)).max():.1e}",end=";")
print("\nB2. U(t*), t*=pi/(2J0), J0=1: U = (-i)^(N-1) * antidiag(1)?  F(t)=<N|U|1>=(-i sin J0 t)^(N-1)")
for N in range(2,13):
    U=sl.expm(-1j*chain(N)*np.pi/2); P=np.fliplr(np.eye(N))
    ph=(-1j)**(N-1); e1=np.abs(U-ph*P).max()
    t=0.7; F=sl.expm(-1j*chain(N)*t)[N-1,0]; e2=abs(F-(-1j*np.sin(t))**(N-1))
    print(f" N={N}: |U-(-i)^(N-1)P|={e1:.1e}  |F-(-i sin)^(N-1)|={e2:.1e}",end=";")
print("\n -> uniform global phase on all mirror pairs: ANY single-excitation superposition is mirror-transferred with a global phase")
print("\nB3. fractional revival in the Krawtchouk chain: max over t in (0,t*) of |U11|^2+|UN1|^2 (=1 would be FR)")
for N in range(2,9):
    ts=np.linspace(0.05,np.pi/2-0.05,400)
    v=[(abs(sl.expm(-1j*chain(N)*t)[0,0])**2+abs(sl.expm(-1j*chain(N)*t)[N-1,0])**2) for t in ts]
    print(f" N={N}: max={max(v):.6f}",end=";")
print("\n -> analytic: cos^{2(N-1)}+sin^{2(N-1)} < 1 for N>=3 in (0,pi/2): no FR in pure Krawtchouk chain")
print("\nB3b. search: N=4 mirror-symmetric chain (a,b,a)+end detunings d(1,0,0,1): does ANY choice give |U11|^2=|U41|^2=1/2 at some T?")
def cost(p):
    a,b,d,T=p; H=np.diag([a,b,a],1)+np.diag([a,b,a],-1)+np.diag([d,0,0,d]); U=sl.expm(-1j*H*T)
    return (abs(U[0,0])**2-.5)**2+(abs(U[3,0])**2-.5)**2
best=None
rng=np.random.default_rng(0)
for _ in range(60):
    r=minimize(cost,rng.uniform(.2,2,4),method='Nelder-Mead',options=dict(xatol=1e-10,fatol=1e-16,maxiter=4000))
    if best is None or r.fun<best.fun: best=r
print(f" best cost={best.fun:.2e} params (a,b,d,T)={best.x} -> FR exists in this 4-parameter family: {best.fun<1e-12}")
# C. GRAPE-lite routing on star: source leaf 1 -> leaf 2 or 3
print("\nC. Routing by programmed piecewise-constant detunings on a 4-node star (centre 0, leaves 1,2,3); H0=uniform J=1; fidelity of |1>-> target leaf, T=12, K=12 steps")
A=np.zeros((4,4))
for l in (1,2,3): A[0,l]=A[l,0]=1
def fid(u,ctrl,T,K,tgt):
    U=np.eye(4,dtype=complex); dt=T/K
    for k in range(K):
        H=A.copy(); 
        for c,i in enumerate(ctrl): H[i,i]+=u[k*len(ctrl)+c]
        U=sl.expm(-1j*H*dt)@U
    return abs(U[tgt,1])**2
for ctrl in ([1],[1,2,3],[0,1,2,3]):
    for tgt in (2,3):
        best=0
        for s in range(8):
            u0=rng.uniform(-2,2,12*len(ctrl))
            r=minimize(lambda u:1-fid(u,ctrl,12,12,tgt),u0,method='L-BFGS-B',options=dict(maxiter=300))
            best=max(best,1-r.fun)
        print(f" controls on nodes {ctrl}, target leaf {tgt}: best F={best:.4f}")
