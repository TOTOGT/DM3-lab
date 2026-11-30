"""
Zeolite adsorption-site network -> CTMC generator -> constrained linear-noise OU -> spectral/first-passage observables.
Input contract (to be filled from IZA CIF + force field, NOT assumed here):
   sites  : list of minima of the host-guest potential energy (kJ/mol), with positions
   edges  : (i,j, dG_ij) free-energy barriers (kJ/mol) between neighbouring minima
   prefactor nu_ij (1/s): from TST harmonic or measured from MD; kept an explicit input.
Everything below is exact linear algebra given those inputs.  The ONLY physical content comes from the inputs.
"""
import numpy as np, scipy.linalg as sla
R=8.314462618e-3  # kJ/mol/K
def generator(n, edges, T, nu=1.0e12):
    """edges: list of (i,j,dGdagger_ij_kJmol) with barrier measured from the HIGHER of the two minima? -> we take
    dG_ij = barrier from site i, dG_ji = barrier from site j (pass both directions explicitly) to keep detailed balance
    a property of the input, not an imposition."""
    Q=np.zeros((n,n))
    for i,j,dG in edges: Q[i,j]+=nu*np.exp(-dG/(R*T))
    Q-=np.diag(Q.sum(1)); return Q            # rows sum to 0:  dp/dt = Q^T p
def reversible_edges(F, pairs, Fsad):
    """detailed balance by construction from site free energies F_i and saddle free energies Fsad_ij:
    dG_ij = Fsad_ij - F_i, dG_ji = Fsad_ij - F_j  =>  pi_i k_ij = pi_j k_ji with pi ~ exp(-F/RT)."""
    e=[]
    for (i,j),fs in zip(pairs,Fsad): e+= [(i,j,fs-F[i]),(j,i,fs-F[j])]
    return e
def stationary(Q):
    w,v=sla.eig(Q.T); k=np.argmin(abs(w)); p=np.real(v[:,k]); return p/p.sum()
def spectral(Q,pi):
    """symmetrised generator  S = D^{1/2} Q D^{-1/2} is symmetric iff detailed balance; returns eigenvalues, gap"""
    D=np.sqrt(pi); S=(D[:,None]*Q)/D[None,:]; asym=np.abs(S-S.T).max()
    w=np.sort(np.linalg.eigvalsh((S+S.T)/2))[::-1]; return w, -w[1], asym
def mfpt(Q,target):
    """mean first-passage time to the set 'target' from every site: solve  -Q_AA t = 1 on A=complement."""
    n=Q.shape[0]; A=[i for i in range(n) if i not in target]
    t=np.zeros(n); t[A]=np.linalg.solve(-Q[np.ix_(A,A)],np.ones(len(A))); return t
def ou_linear_noise(Q,pi,N):
    """Linear-noise (van Kampen / chemical Langevin) approximation for N independent non-interacting molecules,
    fluctuation xi = (n - N pi)/sqrt(N):  d xi = Q^T xi dt + B dW, B B^T = diag(flux) - sym flux matrix.
    Q^T has the neutral mode 1 (mass conservation): fluctuations live on the sum-zero subspace, where Q^T is Hurwitz
    iff the graph is connected. Returns Jacobian restricted to that subspace and noise covariance there."""
    n=Q.shape[0]; K=(pi[:,None]*Q); np.fill_diagonal(K,0)       # K_ij = pi_i k_ij  (stationary flux i->j)
    Dm=np.diag(K.sum(1)+K.sum(0))-(K+K.T)                       # diffusion matrix (weighted Laplacian-type, PSD)
    J=Q.T
    # orthonormal basis of the sum-zero subspace
    U,_,_=np.linalg.svd(np.eye(n)-np.ones((n,n))/n); U=U[:,:n-1]
    Jr=U.T@J@U; Dr=U.T@Dm@U
    Sig=sla.solve_continuous_lyapunov(Jr,-Dr)                    # stationary covariance on the subspace
    return Jr,Dr,Sig,U
if __name__=="__main__":
    # SYNTHETIC validation only (a 6-site ring with two inequivalent site energies) -- not a zeolite
    n=6; F=np.array([0,5,0,5,0,5.0]); pairs=[(i,(i+1)%n) for i in range(n)]; Fsad=[30.0]*n
    Q=generator(n,reversible_edges(F,pairs,Fsad),T=400.0)
    pi=stationary(Q); w,gap,asym=spectral(Q,pi)
    print("detailed-balance asymmetry",asym,"; pi check",np.abs(pi-np.exp(-F/(R*400))/np.exp(-F/(R*400)).sum()).max())
    print("spectral gap (1/s)",gap)
    Jr,Dr,Sig,U=ou_linear_noise(Q,pi,100)
    print("max Re eig(Jr)",np.linalg.eigvals(Jr).real.max(),"(<0: Hurwitz on constrained subspace)")
    print("full J neutral eig",np.sort(np.linalg.eigvals(Q.T).real)[-1],"(0 = mass conservation)")
    # Lyapunov check and exact equality of stationary variance with multinomial: Var(xi)=diag(pi)-pi pi^T
    full=U@Sig@U.T; mult=np.diag(pi)-np.outer(pi,pi)
    print("stationary cov equals multinomial/Poisson-limit diag(pi)-pi pi^T :",np.abs(full-mult).max())
    print("MFPT to site 3 from 0 (s):",mfpt(Q,[3])[0])
