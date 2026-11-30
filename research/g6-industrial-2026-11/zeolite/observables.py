import sys,json,math; sys.path.insert(0,'.'); sys.path.insert(1,'../sgl')
from network_rates import *
import sgl_lib as S
from zeo_generator import stationary, ou_linear_noise
def bloch(r,theta):
    ng=r['ng']; Q=np.zeros((ng,ng),complex); L=r['H'].L
    for (a,b,sh),kk in r['k'].items():
        d=r['pos'][b]+np.array(sh)@L-r['pos'][a]       # displacement ga->gb (unwrapped), sh = cell shift of target group root
        Q[a,b]+=kk*np.exp(1j*theta@d)
    Q-=np.diag(np.array([sum(kk for (a,b,sh),kk in r['k'].items() if a==i) for i in range(ng)]))
    return Q
def Dtensor(r,h=1e-4):
    """D_ab = -1/2 d^2 lambda0/dtheta_a dtheta_b, lambda0 = top eigenvalue of the Bloch generator (A^2/s)"""
    def l0(th): return np.max(np.linalg.eigvals(bloch(r,np.array(th))).real)
    D=np.zeros((3,3)); e=np.eye(3)*h; L0=l0([0,0,0])
    for i in range(3): D[i,i]=-(l0(e[i])+l0(-e[i])-2*L0)/(2*h*h)
    for i in range(3):
        for j in range(i+1,3):
            D[i,j]=D[j,i]=-(l0(e[i]+e[j])+l0(-e[i]-e[j])-l0(e[i]-e[j])-l0(-e[i]+e[j]))/(4*2*h*h)
    return D,L0
def run(name,merge=1.0,T=298.0,Nmol=20,horizon_taus=5.0,K=10,nmc=3000):
    r=analyse(name,T=T,merge_kJ=merge)
    ng=r['ng']; Q0=bloch(r,np.zeros(3)).real
    out=dict(name=name,sites=ng,basins=r['ns'],edges=len(r['edges']),refine_fail_frac=r['nfail']/max(len(r['edges']),1),nu_fb=r['nu_fb'])
    comp=sla.null_space(Q0.T) if False else None
    pi=stationary(Q0); out['pi_min']=float(pi.min())
    # detailed balance diagnostic
    K_=pi[:,None]*Q0; asym=float(np.abs(K_-K_.T).max()/max(np.abs(K_).max(),1e-300)); out['db_asym']=asym
    w,v=np.linalg.eig(Q0); w=np.sort(w.real)[::-1]; out['gap']=float(-w[1]) if ng>1 else None; out['relax_time_s']=float(1/-w[1]) if ng>1 else None
    out['mean_residence_s']=float(np.sum(pi/np.array([-Q0[i,i] for i in range(ng)])))
    D,l0=Dtensor(r); Dm2s=D*1e-20; out['D_eig_m2s']=np.linalg.eigvalsh(D).tolist(); out['D_avg_m2s']=float(np.trace(D)/3*1e-20); out['lambda0_theta0']=float(l0)
    out['site_E_kJ']=sorted(set(np.round(r['Egs'],2).tolist())); out['max_saddle_kJ']=float(max(x['Es'] for x in r['edges']) )if r['edges'] else None
    if ng>1 and out['gap'] and asym<0.2:
        Jr,Dr,Sig,U=ou_linear_noise(Q0,pi,Nmol); n=ng
        # stationary process xi_t on full space; Cov(xi_s,xi_t)=e^{(t-s)Q^T}Sigma (t>=s)
        Tmax=horizon_taus*out['relax_time_s']; Kg=K; h=Tmax/Kg
        P=sla.expm(Q0.T*h); Sf=U@Sig@U.T*Nmol    # counts covariance (xi scaled back by sqrt(N))
        Pp=[np.eye(n)]; 
        for i in range(Kg): Pp.append(Pp[-1]@P)
        G=np.zeros((Kg*n,Kg*n))
        for i in range(Kg):
            for j in range(Kg):
                C=(Pp[i-j]@Sf) if i>=j else (Pp[j-i]@Sf).T
                G[i*n:(i+1)*n,j*n:(j+1)*n]=C
        G=(G+G.T)/2; w_=np.linalg.eigvalsh(G); out['G_min_eig']=float(w_.min())
        V=np.eye(n); rng=np.random.default_rng(20261130)
        Y,Rm=S.embed(G,Kg,n,V); nets,radii,dmin,seps=S.greedy_nets(Y,[1,2,4,16,64,10**9]); nsz=[len(x) for x in nets]
        Uc=S.explicit_chaining_bound(radii,nsz); lo,kb,eb=S.sudakov_explicit_lower(seps[:255])
        m,se,sups=S.mc_sup(Rm,V,Kg,n,nmc,rng); sig=float(np.sqrt(np.diag(Sf)).max())
        out.update(N=Nmol,horizon_s=Tmax,sigma_max_counts=sig,Esup_mc=m,Esup_se=se,U_chain=Uc,sudakov_lower=lo,Esup_over_sigma=m/sig,
                   b95_cert=S.threshold(Uc,sig,0.05),b95_mc=S.threshold(m,sig,0.05),exceed_at_b95_mc=float((sups>S.threshold(m,sig,0.05)).mean()))
    return out
if __name__=='__main__':
    res=[]
    for nm in sys.argv[1:]:
        t=time.time(); o=run(nm); res.append(o); print(json.dumps({k:(round(v,6) if isinstance(v,float) else v) for k,v in o.items()}),'\n  time %.0fs'%(time.time()-t),flush=True)
    json.dump(res,open('real_results_'+'_'.join(sys.argv[1:])+'.json','w'),indent=1)
