"""
Stochastic spectral-geometric lattice (CatGT-SGL) toolkit.  Finite-dimensional Gaussian model only.
    dq = M q dt + S dW,   M = B - eps (L (x) I2) - delta I,   delta_t = q_t - E q_t,   X_(t,v) = <v, delta_t>.
Every function states whether its output is exact (up to floating point), a rigorous bound (given exact arithmetic and the
stated standard theorems), or a Monte Carlo estimate.  No universal constants from Talagrand's theory are used or claimed;
the explicit bounds below are derived from (a) E max of M centred Gaussians with sd <= s is <= s sqrt(2 ln M),
(b) Sudakov-Fernique,  (c) Borell-TIS.  Theorem statements are recalled from the literature and must be checked against
Talagrand, Upper and Lower Bounds for Stochastic Processes (2nd ed., Springer; DOI 10.1007/978-3-030-82595-9).
"""
import numpy as np, scipy.linalg as sla, scipy.integrate as sint, scipy.stats as sst, math

# ---------------- graphs and the lattice ----------------
EDGES = {
    'chain':    [(0,1),(1,2),(2,3)],
    'ring':     [(0,1),(1,2),(2,3),(3,0)],
    'star':     [(0,1),(0,2),(0,3)],
    'complete': [(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)],
}
def laplacian(top, m=4, directed_chain=False):
    A = np.zeros((m,m))
    for i,j in EDGES[top]:
        A[i,j]=A[j,i]=1.0
    if directed_chain:               # non-normal example: i -> i+1 coupling only
        A = np.zeros((m,m))
        for i in range(m-1): A[i+1,i]=1.0
        return np.diag(A.sum(1)) - A
    return np.diag(A.sum(1)) - A

def build_M(top, C_budget, delta, kappa=(0.15,-0.15,0.05,-0.05), omega=(1.0,1.2,0.9,1.1),
            directed=False, unit_edge_weight=True):
    """equal-TOTAL-coupling-budget normalisation: eps * (#edges) = C_budget (coupling cost = sum of edge weights)."""
    m=4
    ne = len(EDGES[top]) if not directed else m-1
    eps = C_budget/ne
    B = np.zeros((2*m,2*m))
    for j in range(m):
        B[2*j:2*j+2,2*j:2*j+2] = np.array([[kappa[j],-omega[j]],[omega[j],kappa[j]]])
    L = laplacian(top, m, directed)
    return B - eps*np.kron(L,np.eye(2)) - delta*np.eye(2*m), eps

# ---------------- exact Gaussian transitions ----------------
def vanloan_cov(M, Q, t):
    """Sigma_t = int_0^t e^{sM} Q e^{sM^T} ds  (exact, Van Loan block exponential)."""
    D=M.shape[0]
    Z=np.block([[-M,Q],[np.zeros((D,D)),M.T]])*t
    E=sla.expm(Z); return E[D:,D:].T@E[:D,D:]

def grid_covariance(M, S, T, K):
    """exact joint covariance Gram[(i,j)] = Cov(delta_{t_i}, delta_{t_j}),  t_i = i T/K, i=1..K; also Sigma_{t_i}."""
    D=M.shape[0]; h=T/K; Q=S@S.T
    P=sla.expm(M*h); Sh=vanloan_cov(M,Q,h)
    Sg=[np.zeros((D,D))]
    for i in range(K): Sg.append(P@Sg[-1]@P.T+Sh)        # exact one-step recursion Sigma_{t+h} = P Sigma_t P^T + Sigma_h
    Sg=Sg[1:]
    pows=[np.eye(D)]
    for i in range(K): pows.append(pows[-1]@P)
    G=np.zeros((K*D,K*D))
    for i in range(K):
        for j in range(K):
            if i>=j: Cij=pows[i-j]@Sg[j]               # Cov(delta_ti, delta_tj) = e^{(ti-tj)M} Sigma_tj
            else:    Cij=(pows[j-i]@Sg[i]).T
            G[i*D:(i+1)*D,j*D:(j+1)*D]=Cij
    return (G+G.T)/2, Sg

def stationary_cov(M,S):
    """Lyapunov  M X + X M^T + S S^T = 0, only if M is Hurwitz."""
    if np.linalg.eigvals(M).real.max()>=0: return None
    return sla.solve_continuous_lyapunov(M,-(S@S.T))

# ---------------- stability diagnostics ----------------
def stability(M, tmax=60.0, n=3000):
    ev=np.linalg.eigvals(M)
    alpha=ev.real.max()                                   # spectral abscissa
    mu=np.linalg.eigvalsh((M+M.T)/2).max()                # numerical abscissa (||e^{tM}|| <= e^{t mu})
    ts=np.linspace(0,tmax,n); h=ts[1]; P=sla.expm(M*h); X=np.eye(M.shape[0]); nrm=[]
    for _ in ts:
        nrm.append(np.linalg.norm(X,2)); X=P@X
    nrm=np.array(nrm); k=int(nrm.argmax())
    return dict(alpha=float(alpha), mu=float(mu), amp=float(nrm.max()), t_amp=float(ts[k]), eig=ev)

# ---------------- index set, embedding, nets ----------------
def sensors(D, nv, rng):
    V=rng.standard_normal((nv,D)); return V/np.linalg.norm(V,axis=1,keepdims=True)

def embed(G, K, D, V):
    """canonical pseudometric d(u,u')=sqrt(E|X_u-X_u'|^2) realised as a Euclidean distance between rows of Y."""
    w,U=np.linalg.eigh(G); w=np.clip(w,0,None); R=(U*np.sqrt(w)).T     # G = R^T R
    nv=V.shape[0]; Y=np.zeros((K*nv,K*D))
    for i in range(K):
        E=np.zeros((nv,K*D)); E[:,i*D:(i+1)*D]=V
        Y[i*nv:(i+1)*nv]=E@R.T
    return Y,R

def greedy_nets(Y, sizes):
    N=Y.shape[0]; sizes=[min(s,N) for s in sizes]
    c=[0]; dist=np.linalg.norm(Y-Y[0],axis=1)
    radii=[dist.max()]; dmin=[dist.copy()]; nets=[list(c)]; seps=[]
    for sz in sizes[1:]:
        while len(c)<sz:
            j=int(dist.argmax()); seps.append(float(dist[j])); c.append(j)
            dist=np.minimum(dist,np.linalg.norm(Y-Y[j],axis=1))
        nets.append(list(c)); radii.append(float(dist.max())); dmin.append(dist.copy())
    return nets,radii,dmin,seps

def explicit_chaining_bound(radii, nets_sizes):
    """E sup_T X <= sum_{n>=1} (r_n + r_{n-1}) sqrt(2 ln(|T_n||T_{n-1}|))   [rigorous for the finite T: telescoping along
    nearest-point maps pi_n, E max of M centred Gaussians with sd<=s is <= s sqrt(2 ln M)]; X_{pi_0}=X_{u0} has mean 0."""
    tot=0.0
    for n in range(1,len(radii)):
        M_=nets_sizes[n]*nets_sizes[n-1]
        tot+=(radii[n]+radii[n-1])*math.sqrt(2*math.log(M_))
    return tot

def emax_iid(k):
    """E max of k iid N(0,1): exact quadrature."""
    if k==1: return 0.0
    f=lambda x: x*k*sst.norm.pdf(x)*sst.norm.cdf(x)**(k-1)
    return sint.quad(f,-12,12,limit=200)[0]

def sudakov_explicit_lower(seps):
    """greedy points c_1..c_k are pairwise >= eps_k apart (eps_k = k-th selection distance, nonincreasing), so by
    Sudakov-Fernique against Y_i=(eps/sqrt2) g_i:  E sup >= (eps_k/sqrt2) E max_{i<=k} g_i.  Return best over k."""
    best=(0.0,1,0.0)
    for k in range(2,len(seps)+2):
        eps=seps[k-2]; val=eps/math.sqrt(2)*emax_iid(k)
        if val>best[0]: best=(val,k,eps)
    return best

def mc_sup(R, V, K, D, nmc, rng, chunk=500):
    """Monte Carlo E sup over the finite sensor-time set, standard error reported."""
    sups=[]
    for s in range(0,nmc,chunk):
        n=min(chunk,nmc-s); Z=rng.standard_normal((n,K*D)); delta=(Z@R).reshape(n,K,D)
        sups.append((delta@V.T).reshape(n,-1).max(1))
    sups=np.concatenate(sups); return float(sups.mean()), float(sups.std(ddof=1)/math.sqrt(nmc)), sups

def threshold(U, sigma_max, eta):
    return U+sigma_max*math.sqrt(2*math.log(1/eta))

def discretisation_bound(M, S, T, K, Sg):
    """RIGOROUS (exact arithmetic) bound on  E sup_{t in [0,T], a} <v_a, delta_t>  - E max_{i,a} <v_a, delta_{t_i}>.
    On [t_i,t_i+h]:  <v,delta_t> <= <v,delta_ti> + eta_h |delta_ti| + rho_h |Wtilde_s|,  eta_h<=e^{h|M|}-1, rho_h<=e^{h mu},
    E max_i |delta_ti| <= max_i sqrt(tr Sigma_ti) + sigma_max sqrt(2 ln K)   (Lipschitz concentration),
    E max_i sup_s |Wtilde^{(i)}_s| <= 2 sqrt(tr St_h) + sig_h sqrt(2 ln K)    (Doob L2 + sub-Gaussian max),
    St_h = int_0^h e^{-rM} Q e^{-rM^T} dr."""
    D=M.shape[0]; h=T/K; Q=S@S.T
    mu=np.linalg.eigvalsh((M+M.T)/2).max(); nM=np.linalg.norm(M,2)
    eta=math.expm1(h*nM); rho=math.exp(max(h*mu,0.0))
    St=vanloan_cov(-M,Q,h)
    tr_max=max(math.sqrt(np.trace(s)) for s in Sg); sig_max=max(math.sqrt(np.linalg.eigvalsh(s)[-1]) for s in Sg)
    t1=eta*(tr_max+sig_max*math.sqrt(2*math.log(K)))
    t2=rho*(2*math.sqrt(np.trace(St))+math.sqrt(np.linalg.eigvalsh(St)[-1])*math.sqrt(2*math.log(K)))
    return t1+t2, dict(eta=eta,rho=rho,t1=t1,t2=t2)

def analyse(M,S,T=10.0,K=16,nv=24,nmc=4000,seed=20261130,sizes=(1,2,4,16,256,10**9),do_mc=True):
    rng=np.random.default_rng(seed); D=M.shape[0]
    G,Sg=grid_covariance(M,S,T,K); V=sensors(D,nv,rng)
    Y,R=embed(G,K,D,V); N=Y.shape[0]
    nets,radii,dmin,seps=greedy_nets(Y,list(sizes)); nsz=[len(n) for n in nets]
    U=explicit_chaining_bound(radii,nsz)
    gam=max(sum(2**(n/2)*dmin[n][u] for n in range(len(nets))) for u in range(N))
    lo,kbest,epsbest=sudakov_explicit_lower(seps[:255])
    sig=max(math.sqrt(np.linalg.eigvalsh(s)[-1]) for s in Sg)        # max_u sd of X_u  (sup over unit v)
    sig_sensors=float(np.sqrt(np.diag(Y@Y.T)).max()) if N<=2000 else float(np.linalg.norm(Y,axis=1).max())
    out=dict(N=N,D=D,K=K,nv=nv,T=T,sizes=nsz,radii=radii,U_chain=U,gamma2_upper=gam,sudakov_lower=lo,
             sudakov_k=kbest,sudakov_eps=epsbest,sigma_max=sig_sensors,sigma_sphere=sig)
    if do_mc:
        m,se,sups=mc_sup(R,V,K,D,nmc,rng); out.update(Esup_mc=m,Esup_se=se,sups=sups)
    db,dd=discretisation_bound(M,S,T,K,Sg); out.update(disc_bound=db,disc_detail=dd)
    out['Y']=Y; out['nets']=nets; out['G']=G; out['Sg']=Sg
    return out
