import numpy as np, scipy.linalg as sl, json
np.set_printoptions(precision=5, suppress=True, linewidth=150)
out={}
phi=lambda k: max(np.roots([1]+[-1]*k).real)   # k-bonacci constant
PH={k:phi(k) for k in range(2,14)}
# ---------- 1. Claim 5.1, parametric ----------
def split(w1,w2,w3,k12=1/9,k23=1/27):
    D=np.diag([w1**2,w2**2,w3**2]).astype(float)
    D[0,1]=D[1,0]=-k12*w1*w2; D[1,2]=D[2,1]=-k23*w2*w3
    e=np.sqrt(np.linalg.eigvalsh(D)); return e
print("== Claim 5.1: w+/w- for kappa12=1/9,kappa23=1/27, w1=1; scan w2, w3")
res=[]
for r3 in [PH[2],PH[3],PH[4],PH[5],PH[6]]:
    for r2 in [1.2,np.sqrt(r3),(1+r3)/2,1.5]:
        e=split(1,r2,r3); res.append((r3,r2,e[-1]/e[0]))
    print(f"w3/w1={r3:.4f}: w+/w- over w2 in {{1.2,sqrt(r3),mid,1.5}} =", [round(x[2],4) for x in res[-4:]])
print("targets phi_{n+1}:",[round(PH[k],4) for k in range(3,8)])
# weak-coupling perturbative: w+/w- ~ w3/w1 to O(kappa^2)
out['claim51_max_dev_from_w3w1']=max(abs(x[2]-x[0]) for x in res)
# can ANY (w2,w3) give w+/w- = phi_{n+1} with w3/w1 = phi_n ?  scan w2 in [0.1,10]
print("min |w+/w- - phi_{n+1}| over w2 in [0.1,10] when w3/w1=phi_n:")
for k in range(2,7):
    r3=PH[k]; g=np.linspace(0.1,10,4001)
    ratios=np.array([split(1,x,r3)[-1]/split(1,x,r3)[0] for x in g])
    print(f" n={k-1}: w3/w1={r3:.4f} target {PH[k+1]:.4f}; ratio range [{ratios.min():.4f},{ratios.max():.4f}]; best |dev|={np.abs(ratios-PH[k+1]).min():.4f} at w2={g[np.abs(ratios-PH[k+1]).argmin()]:.2f}")
# ---------- 2. Polynomial recurrence & eigenvalue realisability ----------
print("\n== characteristic polynomial recurrence (verify P_N=(s-d_N)P_{N-1}-k_{N-1}^2 P_{N-2})")
rng=np.random.default_rng(1)
N=6; d=rng.uniform(1,3,N); k=rng.uniform(.1,.5,N-1)
J=np.diag(d)+np.diag(k,1)+np.diag(k,-1)
P=[np.poly1d([1]), np.poly1d([1,-d[0]])]
for n in range(2,N+1): P.append(np.poly1d([1,-d[n-1]])*P[n-1]-k[n-2]**2*P[n-2])
print(" max coeff err vs np.poly:",np.abs(P[N].coeffs-np.poly(J)).max())
print("\n== n-bonacci polynomial roots: real vs complex")
for kk in range(2,7):
    r=np.roots([1]+[-1]*kk); print(f" k={kk}: #complex roots={int(sum(abs(r.imag)>1e-9))}  -> realisable as eigenvalues of real-symmetric matrix: {not any(abs(r.imag)>1e-9)}")
# Fibonacci via recurrence with non-reciprocal coupling k_ij k_ji=-1
print("\n== Fibonacci numbers from P_N(s) at d=0,s=1 with k_{i,i+1}k_{i+1,i}=-1 (non-Hermitian/gain-loss)")
F=[1,1]
for n in range(2,10): F.append(F[-1]+F[-2])
print(" F:",F[:10])
# Hermitian uniform chain eigenvalues
print(" Hermitian uniform chain N=4 eig:",np.linalg.eigvalsh(np.diag(np.ones(3),1)+np.diag(np.ones(3),-1)),"(2cos(j pi/5))")
# ---------- 3. Inverse spectral (Lanczos) ----------
def lanczos(eigs,w):
    n=len(eigs);Q=np.zeros((n,n));a=np.zeros(n);b=np.zeros(n-1)
    q=np.sqrt(w); Q[:,0]=q/np.linalg.norm(q); Lam=np.diag(eigs)
    for j in range(n):
        v=Lam@Q[:,j]; a[j]=Q[:,j]@v; v-=a[j]*Q[:,j]
        if j>0: v-=b[j-1]*Q[:,j-1]
        for i in range(j+1): v-=(Q[:,i]@v)*Q[:,i]   # reorth
        if j<n-1: b[j]=np.linalg.norm(v); Q[:,j+1]=v/b[j]
    return a,b
print("\n== inverse problem: prescribed omega^2 = phi^2 ladder, uniform weights; recovered coupling and conditioning")
for n in [3,4,6,8]:
    om=np.array([1.0]+[PH[j] for j in range(2,n+1)])
    om=np.sort(om); ev=om**2
    a,b=lanczos(ev,np.ones(n))
    Jm=np.diag(a)+np.diag(b,1)+np.diag(b,-1)
    print(f" N={n}: omega={np.round(om,4)}  coupling b={np.round(b,4)} min b={b.min():.3e} eig err={np.abs(np.linalg.eigvalsh(Jm)-ev).max():.1e}")
# sensitivity: perturb weights 1%
n=6; om=np.sort(np.array([1,PH[2],PH[3],PH[4],PH[5],PH[6]])); ev=om**2
a,b=lanczos(ev,np.ones(n)); b2=lanczos(ev,np.ones(n)*(1+0.01*rng.standard_normal(n)))[1]
print(" N=6 relative change in couplings for 1% weight perturbation:",np.round(np.abs(b2-b)/b,3))
# ---------- 4. Classical coupled resonators ----------
def net(N,topo,k=0.1,w=None):
    w=np.ones(N) if w is None else w
    K=np.zeros((N,N))
    if topo=='chain':
        for i in range(N-1): K[i,i+1]=K[i+1,i]=k
    elif topo=='ring':
        for i in range(N): K[i,(i+1)%N]=K[(i+1)%N,i]=k
    elif topo=='star':
        for i in range(1,N): K[0,i]=K[i,0]=k
    elif topo=='complete':
        K=k*(np.ones((N,N))-np.eye(N))
    return np.diag(w**2)+(-K)* 1.0, K    # stiffness matrix Om^2 - K sign: use Om^2 - K
print("\n== classical: x'' + 2G x' + (Om^2 - K) x =0  (K positive couplings reduce stiffness along sym modes)")
def classical(N,topo,gam=0.01,k=0.1,T=200,w=None):
    w=np.ones(N) if w is None else w
    _,K=net(N,topo,k,w); S=np.diag(w**2)-K
    lam,V=np.linalg.eigh(S)
    # state space
    A=np.block([[np.zeros((N,N)),np.eye(N)],[-S,-2*gam*np.eye(N)]])
    ev=np.linalg.eigvals(A)
    B=np.zeros((2*N,1)); B[N,0]=1          # force on resonator 0
    C=np.zeros((1,2*N)); C[0,N-1]=1        # observe position of last resonator
    # controllability/observability matrices
    Co=np.hstack([np.linalg.matrix_power(A,i)@B for i in range(2*N)])
    Ob=np.vstack([C@np.linalg.matrix_power(A,i) for i in range(2*N)])
    sc=lambda M: np.linalg.svd(M,compute_uv=False)
    # free evolution, energy
    x0=np.zeros(2*N); x0[0]=1
    ts=np.linspace(0,T,2001); Ex=[]; 
    E=sl.expm(A*ts[1]); x=x0.copy(); xs=[x0]
    for _ in ts[1:]: x=E@x; xs.append(x)
    xs=np.array(xs); En=0.5*(xs[:,N:]**2).sum(1)+0.5*np.einsum('ti,ij,tj->t',xs[:,:N],S,xs[:,:N])
    # transfer: max |x_last| over time / initial amplitude
    tr=np.abs(xs[:,N-1]).max()
    ipr=(V[:,0]**4).sum()
    return dict(freq=np.sqrt(np.abs(lam)).round(4), minfreq_gap=float(np.diff(np.sqrt(lam)).min()), rankC=int(np.sum(sc(Co)>1e-9*sc(Co)[0])), rankO=int(np.sum(sc(Ob)>1e-9*sc(Ob)[0])), condC=float(sc(Co)[0]/max(sc(Co)[-1],1e-300)), maxRealPole=float(ev.real.max()), E_decay=float(En[-1]/En[0]), E_cons_gam0=None, transfer=float(tr), IPR_lowest=float(ipr))
for N in [2,3,4,8]:
    for topo in (['chain'] if N==2 else ['chain','ring','star','complete']):
        r=classical(N,topo)
        print(f" N={N} {topo:8s} freq={r['freq'][:4]}.. gap={r['minfreq_gap']:.4f} rankC={r['rankC']}/{2*N} rankO={r['rankO']}/{2*N} maxRe={r['maxRealPole']:.4f} transfer={r['transfer']:.3f}")
# energy conservation undamped (symplectic/exact)
r0=classical(4,'chain',gam=0.0)
print(" undamped N=4 chain: E_end/E_0 =",round(r0['E_decay'],10))
# degenerate case: uncontrollable
print(" ring N=4 (symmetry): rankC from site 0 / rankO from site N-1 shows hidden modes:",classical(4,'ring')['rankC'],classical(4,'ring')['rankO'])
# ---------- 5. Perfect state transfer by programmed couplings ----------
print("\n== programmed coupling: Krawczyk chain k_j = (w/2)sqrt(j(N-j)) gives mirror transfer (coupled-mode/single-excitation)")
for N in [3,4,6,10]:
    j=np.arange(1,N); kj=0.5*np.sqrt(j*(N-j))
    H=np.diag(kj,1)+np.diag(kj,-1)
    ev=np.linalg.eigvalsh(H); 
    t=np.pi; U=sl.expm(-1j*H*t); 
    print(f" N={N}: eigs equally spaced: {np.allclose(np.diff(ev),1)}  |U[N-1,0]|={abs(U[N-1,0]):.12f}")
    Hu=0.5*(np.diag(np.ones(N-1),1)+np.diag(np.ones(N-1),-1))
    tt=np.linspace(0,60,6001); best=max(abs(sl.expm(-1j*Hu*x)[N-1,0]) for x in tt[::20])
    print(f"      uniform chain best |U[N-1,0]| over t<=60: {best:.3f}")
# ---------- 6. Graph DNLS ----------
print("\n== DNLS i dpsi/dt = -J A psi - lam |psi|^2 psi (RK4): norm & Hamiltonian conservation, localisation")
def dnls(A,psi0,J=1.0,lam=1.0,T=20,dt=1e-3):
    f=lambda p: -1j*(-J*A@p + lam*np.abs(p)**2*p)   # d psi/dt
    p=psi0.astype(complex)
    H=lambda p: -J*np.real(np.conj(p)@A@p)+0.5*lam*np.sum(np.abs(p)**4)
    n0=np.sum(abs(p)**2);H0=H(p);iprs=[]
    for s in range(int(T/dt)):
        k1=f(p);k2=f(p+dt/2*k1);k3=f(p+dt/2*k2);k4=f(p+dt*k3);p=p+dt/6*(k1+2*k2+2*k3+k4)
        if s%1000==0: iprs.append(np.sum(abs(p)**4)/np.sum(abs(p)**2)**2)
    return abs(np.sum(abs(p)**2)-n0), abs(H(p)-H0), np.mean(iprs)
def adj(N,topo):
    return net(N,topo,1.0)[1]
for N,topo in [(3,'chain'),(3,'complete'),(4,'chain'),(4,'ring'),(4,'star'),(16,'chain')]:
    A=adj(N,topo); p0=np.zeros(N); p0[N//2 if topo!='star' else 0]=1.0
    for lam in [0.0,2.0,8.0]:
        dn,dH,ip=dnls(A,p0,lam=lam,T=10)
        print(f" N={N:2d} {topo:8s} lam={lam:3.0f}: |dNorm|={dn:.1e} |dH|={dH:.1e} <IPR>={ip:.3f}")
# ---------- 7. Bose-Hubbard exact ----------
import itertools
def bh_basis(N,M):
    return [c for c in itertools.product(range(M+1),repeat=N) if sum(c)==M]
def bh_H(N,M,A,J,U):
    B=bh_basis(N,M); idx={b:i for i,b in enumerate(B)}; d=len(B); H=np.zeros((d,d))
    for b,i in idx.items():
        H[i,i]+=0.5*U*sum(n*(n-1) for n in b)
        for a in range(N):
            for c in range(N):
                if A[a,c]!=0 and b[c]>0:
                    nb=list(b); amp=np.sqrt(nb[c]); nb[c]-=1; amp*=np.sqrt(nb[a]+1); nb[a]+=1
                    H[idx[tuple(nb)],i]+=-J*A[a,c]*amp
    return B,H
print("\n== Bose-Hubbard exact vs mean-field DNLS (site 0 initially holds all M bosons / coherent state)")
for N,M,topo in [(2,4,'chain'),(3,4,'chain'),(3,6,'complete'),(4,3,'chain'),(4,4,'ring'),(5,3,'chain')]:
    A=adj(N,topo); B,H=bh_H(N,M,A,1.0,0.5)
    # herm check, dim
    assert np.allclose(H,H.T)
    ev,V=np.linalg.eigh(H)
    # initial Fock state all bosons at site 0 (index of (M,0..))
    i0=B.index(tuple([M]+[0]*(N-1))); psi0=np.zeros(len(B)); psi0[i0]=1
    ts=np.linspace(0,6,121); n_t=[]
    for t in ts:
        ps=V@(np.exp(-1j*ev*t)*(V.T@psi0))
        n_t.append([sum(abs(ps[i])**2*b[s] for i,b in enumerate(B)) for s in range(N)])
    n_t=np.array(n_t)
    # energy conservation & total number
    E0=psi0@H@psi0; 
    # mean-field DNLS with coherent amplitudes sqrt(M) at site 0 (nonlinearity lam=U)
    p0=np.zeros(N); p0[0]=np.sqrt(M)
    f=lambda p:-1j*(-1.0*A@p+0.5*0.5*2*np.abs(p)**2*p/1.0*1.0)  # mean-field: g|psi|^2 with g=U (HF: U n)
    f=lambda p:-1j*(-A@p+0.5*np.abs(p)**2*p)
    p=p0.astype(complex);dt=2e-3;mf=[]
    for s in range(int(6/dt)+1):
        if s%int(0.05/dt)==0: mf.append(abs(p)**2)
        k1=f(p);k2=f(p+dt/2*k1);k3=f(p+dt/2*k2);k4=f(p+dt*k3);p=p+dt/6*(k1+2*k2+2*k3+k4)
    mf=np.array(mf[:len(ts)])
    err=np.abs(n_t[:,0]-mf[:,0]).max()
    print(f" N={N} M={M} {topo:8s} dim={len(B):3d}: total n err={abs(n_t.sum(1)-M).max():.1e}, <n0>(t) min exact={n_t[:,0].min():.2f} MF={mf[:,0].min():.2f}, max|exact-MF|={err:.2f}")
