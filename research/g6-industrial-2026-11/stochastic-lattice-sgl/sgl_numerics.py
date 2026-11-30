"""
CatGT-SGL finite-dimensional Gaussian numerics (NUMERICAL EVIDENCE only; nothing here is a theorem).
Model:  dq = M q dt + S dW,  M = B - eps L,  q(0)=q0 deterministic,  delta_t = q_t - E q_t.
Index set T = {(t_i, v_a)} finite, X_(t,v) = <v, delta_t>.  E sup_T X is compared with
  (i)  Monte Carlo,
  (ii) a chaining upper bound  sup_u sum_n 2^{n/2} d(u,T_n)  built from nested farthest-point nets with |T_n|<=2^{2^n}
       (a valid admissible sequence for the finite T, hence an upper bound for gamma_2(T,d); the universal constants are NOT
       used or claimed),
  (iii) the Dudley-type sum  sum_n 2^{n/2} r_n  with r_n the greedy net radii,
and the Borell-TIS tail  P(sup - E sup > r) <= exp(-r^2/(2 sigma^2)),  sigma^2 = max_u Var X_u.
"""
import numpy as np, scipy.linalg as sla, sys, math
rng = np.random.default_rng(12345)

def build(m=4, sigma=-0.05, omega=1.0, eps=0.3, s=0.2):
    rot = np.array([[sigma, -omega],[omega, sigma]])
    B = np.kron(np.eye(m), rot)
    Lap = 2*np.eye(m) - np.roll(np.eye(m),1,0) - np.roll(np.eye(m),-1,0)
    L = np.kron(Lap, np.eye(2))
    M = B - eps*L
    S = s*np.eye(2*m)
    return M, S

def cov_blocks(M, S, times):
    """exact covariance of delta at the grid times: Gram[i,j] = Cov(delta_ti, delta_tj)."""
    D = M.shape[0]; Q = S@S.T
    def Sig(t):  # Van Loan: Sigma_t = int_0^t e^{sM} Q e^{sM^T} ds
        Z = np.block([[-M, Q],[np.zeros((D,D)), M.T]])*t
        E = sla.expm(Z); F12 = E[:D,D:]; F22 = E[D:,D:]
        return F22.T@F12
    Sg = [Sig(t) for t in times]
    K = len(times); G = np.zeros((K*D,K*D))
    for i in range(K):
        for j in range(K):
            if i>=j: Cij = sla.expm(M*(times[i]-times[j]))@Sg[j]
            else:    Cij = (sla.expm(M*(times[j]-times[i]))@Sg[i]).T
            G[i*D:(i+1)*D, j*D:(j+1)*D] = Cij
    G = (G+G.T)/2
    return G, Sg

def sphere_dirs(D, n):
    V = rng.standard_normal((n,D)); V /= np.linalg.norm(V,axis=1,keepdims=True); return V

def run(label, M, S, T=10.0, K=24, nv=150, nmc=4000, verbose=True):
    D = M.shape[0]; times = np.linspace(T/K, T, K)
    G, Sg = cov_blocks(M,S,times)
    w, U = np.linalg.eigh(G); w = np.clip(w,0,None); R = (U*np.sqrt(w)).T   # G = R^T R
    V = sphere_dirs(D, nv)
    # index points y_(i,a) = R^T (e_i (x) v_a)  (embedding: d(u,u') = ||y_u - y_u'||)
    idx = [(i,a) for i in range(K) for a in range(nv)]
    Y = np.zeros((len(idx), K*D))
    for n_,(i,a) in enumerate(idx):
        e = np.zeros(K*D); e[i*D:(i+1)*D] = V[a]; Y[n_] = R@e
    N = Y.shape[0]
    # Monte Carlo of the finite-set supremum
    Z = rng.standard_normal((nmc, K*D)); delta = Z@R          # delta ~ N(0,G)
    X = delta@np.array([np.concatenate([np.zeros(i*D),V[a],np.zeros((K-1-i)*D)]) for (i,a) in idx]).T if False else None
    sup_fin = np.empty(nmc); sup_norm = np.empty(nmc)
    for k in range(nmc):
        dk = delta[k].reshape(K,D)
        sup_fin[k] = (dk@V.T).max()            # sup over the finite index set
        sup_norm[k] = np.linalg.norm(dk,axis=1).max()   # sup over the whole sphere (= sup_t |delta_t|)
    Esup = sup_fin.mean(); se = sup_fin.std()/math.sqrt(nmc)
    # nested greedy nets, |T_n| <= 2^{2^n}
    sizes = [1,2,4,16,256,N]
    sizes = [min(s_,N) for s_ in sizes]
    centers=[0]; dist = np.linalg.norm(Y-Y[0],axis=1)
    nets=[[0]]; radii=[dist.max()]; dmin=[dist.copy()]
    for sz in sizes[1:]:
        while len(centers)<sz:
            c = int(dist.argmax()); centers.append(c)
            dist = np.minimum(dist, np.linalg.norm(Y-Y[c],axis=1))
        nets.append(list(centers)); radii.append(dist.max()); dmin.append(dist.copy())
    gam2_up = max(sum(2**(n_/2)*dmin[n_][u] for n_ in range(len(sizes))) for u in range(N))
    dudley = sum(2**(n_/2)*radii[n_] for n_ in range(len(sizes)))
    sigma2 = max(np.linalg.eigvalsh(Sg_)[-1] for Sg_ in Sg)
    # crude Sudakov-type scale (constant NOT claimed): max_k r_k sqrt(log k) from greedy separation
    sud = 0
    cent=[0]; dd=np.linalg.norm(Y-Y[0],axis=1)
    for k in range(2,300):
        c=int(dd.argmax()); r=dd[c]; cent.append(c); dd=np.minimum(dd,np.linalg.norm(Y-Y[c],axis=1))
        sud=max(sud, r*math.sqrt(math.log(k)))
    out = dict(label=label, N=N, D=D, K=K, nv=nv, Esup_fin=Esup, se=se, Esup_sphere=sup_norm.mean(),
               gamma2_upper=gam2_up, dudley_sum=dudley, sudakov_scale=sud, sigma_max=math.sqrt(sigma2), radii=radii)
    # Borell-TIS tails
    tails=[]
    for rr in (0.5,1.0,1.5,2.0):
        r_ = rr*math.sqrt(sigma2)
        emp = float(np.mean(sup_fin > Esup + r_)); bnd = math.exp(-r_**2/(2*sigma2))
        tails.append((rr, emp, bnd))
    out['tails']=tails
    if verbose:
        print(f"== {label}: D={D}, K={K} times, {nv} directions -> |T|={N}")
        print(f"   E sup (MC, finite T)      = {Esup:.4f} +/- {se:.4f}      E sup_t |delta_t| (whole sphere) = {sup_norm.mean():.4f}")
        print(f"   chaining upper bound (greedy admissible seq.) sup_u sum 2^(n/2) d(u,T_n) = {gam2_up:.4f}")
        print(f"   Dudley-type sum  sum 2^(n/2) r_n = {dudley:.4f}   (greedy radii r_n = {[round(r,3) for r in radii]})")
        print(f"   Sudakov-type scale max_k r_k sqrt(log k) = {sud:.4f}   (universal constant not claimed)")
        print(f"   sigma_max = {math.sqrt(sigma2):.4f};  Borell-TIS: r/sigma, empirical P(sup>E+r), bound exp(-r^2/2sigma^2):")
        for rr,emp,bnd in tails: print(f"      r/sigma={rr}:  {emp:.4f}  <=  {bnd:.4f}")
    return out

if __name__=='__main__':
    res=[]
    for lab,kw in [("stable, eps=0.3, sigma=-0.05", dict(sigma=-0.05,eps=0.3)),
                   ("growing consensus mode, eps=0.3, sigma=+0.05", dict(sigma=0.05,eps=0.3)),
                   ("no dispersal eps=0, sigma=-0.05", dict(sigma=-0.05,eps=0.0)),
                   ("strong dispersal eps=1.0, sigma=-0.05", dict(sigma=-0.05,eps=1.0))]:
        M,S = build(**kw); res.append(run(lab,M,S))
