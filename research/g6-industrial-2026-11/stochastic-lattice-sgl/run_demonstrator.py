import sys, json, math, numpy as np
sys.path.insert(0,'.')
from sgl_lib import *
T,K,NV,NMC=8.0,12,16,3000
ETA=0.05
def S_iso(s): return s*np.eye(8)
def report(label,M,S,seed=20261130):
    st=stability(M,tmax=40,n=1500)
    r=analyse(M,S,T=T,K=K,nv=NV,nmc=NMC,seed=seed,sizes=(1,2,4,16,128,10**9))
    st_cov=stationary_cov(M,S)
    sups=r['sups']; U=r['U_chain']; sm=r['sigma_max']
    thr_cert=threshold(U,sm,ETA)
    thr_mc=threshold(r['Esup_mc'],sm,ETA)          # Borell-TIS with the MC mean (estimate, not certificate)
    emp=float((sups>thr_mc).mean())
    d=dict(label=label,alpha=st['alpha'],mu=st['mu'],amp=st['amp'],t_amp=st['t_amp'],
           stationary_trace=None if st_cov is None else float(np.trace(st_cov)),
           trace_Sigma_T=float(np.trace(r['Sg'][-1])),
           Esup_mc=r['Esup_mc'],Esup_se=r['Esup_se'],U_chain=U,gamma2_upper=r['gamma2_upper'],
           sudakov_lower=r['sudakov_lower'],sudakov_k=r['sudakov_k'],sigma_max=sm,
           b_cert=thr_cert,b_mcmean=thr_mc,exceed_freq_at_b_mc=emp,disc_bound=r['disc_bound'],
           sizes=r['sizes'])
    print(f"{label:34s} alpha={d['alpha']:+.3f} mu={d['mu']:+.3f} amp={d['amp']:.2f} trSigT={d['trace_Sigma_T']:.3f} "
          f"Esup={d['Esup_mc']:.3f}±{d['Esup_se']:.3f} low={d['sudakov_lower']:.3f} g2<={d['gamma2_upper']:.2f} "
          f"U={U:.2f} b_cert={thr_cert:.2f} b_mc={thr_mc:.2f} freq={emp:.4f} disc={d['disc_bound']:.2f}")
    assert d['sudakov_lower']<=d['Esup_mc']+3*d['Esup_se']<=U+1e-9, "bound ordering violated"
    return d,r
res={'config':dict(T=T,K=K,nv=NV,nmc=NMC,eta=ETA),'topology':[],'regimes':[]}
print("== topology comparison, equal total coupling budget C=1.2, delta=0.25, noise 0.3 I")
for top in EDGES:
    M,eps=build_M(top,1.2,0.25); d,r=report(top,M,S_iso(0.3)); d['eps']=eps; res['topology'].append(d)
    if top=='ring': np.save('chain_geom_ring.npy',r['Y'][:, :]) 
print("== regimes")
kap=(0.15,-0.15,0.05,-0.05)
cases=[]
M,_=build_M('ring',1.2,0.25); cases.append(('stable (ring, delta=.25)',M,S_iso(0.3)))
M,_=build_M('ring',1.2,-0.20); cases.append(('noise-excited unstable (delta=-.2)',M,S_iso(0.3)))
# unforced unstable: decoupled, node1 unstable, noise only on nodes 2-4
M,_=build_M('chain',0.0,0.0,kappa=(0.3,-0.3,-0.3,-0.3)); S=np.diag([0,0,.3,.3,.3,.3,.3,.3]); cases.append(('unforced unstable (noise off node 1)',M,S))
M,_=build_M('chain',0.0,0.0,kappa=(0,0,0,0)); cases.append(('marginal (pure rotation, delta=0)',M,S_iso(0.3)))
Mn,_=build_M('chain',2.0,0.25,directed=True,kappa=(0,0,0,0)); cases.append(('non-normal (directed chain)',Mn,S_iso(0.3)))
for lab,M,S in cases:
    d,r=report(lab,M,S); res['regimes'].append(d)
# polynomial vs exponential growth of tr Sigma_t
ts=[2,4,8,16]
growth={}
for lab,M,S in cases:
    growth[lab]=[float(np.trace(vanloan_cov(M,S@S.T,t))) for t in ts]
res['growth_trSigma']=dict(times=ts,**growth)
print("tr Sigma_t at t=2,4,8,16:"); [print(' ',k,[round(x,3) for x in v]) for k,v in growth.items() if k!='times']
# small L2 distance != strong correlation
M,_=build_M('ring',1.2,0.25); r=analyse(M,S_iso(0.3),T=T,K=K,nv=NV,nmc=10,do_mc=False)
Y=r['Y']; nrm=np.linalg.norm(Y,axis=1); i=int(nrm.argmin()); 
dd=np.linalg.norm(Y-Y[i],axis=1); dd[i]=1e9; j=int(dd.argmin())
cor=float(Y[i]@Y[j]/(nrm[i]*nrm[j]))
res['distance_vs_corr']=dict(d=float(dd[j]),sd_i=float(nrm[i]),sd_j=float(nrm[j]),corr=cor)
print("nearest pair at min-variance point: d=%.4f sd=(%.4f,%.4f) corr=%.3f"%(dd[j],nrm[i],nrm[j],cor))
# inverse design: min cost  C + w*delta  s.t. alpha<0 and certified/MC reliability
b=1.4; eta=0.05; res['inverse']={'b':b,'eta':eta,'rows':[]}
print("== inverse design  b=%.2f eta=%.2f  cost = C_budget + 1.0*delta"%(b,eta))
rows=[]
for top in EDGES:
  for C in (0.0,0.6,1.2,2.4):
    for dl in (0.0,0.1,0.2,0.3,0.5):
        M,_=build_M(top,C,dl); a=stability(M,tmax=1,n=2)['alpha']
        if a>=0: continue
        r=analyse(M,S_iso(0.3),T=T,K=K,nv=NV,nmc=1500,sizes=(1,2,4,16,128,10**9))
        p_mc=float((r['sups']>b).mean()); bt=threshold(r['Esup_mc'],r['sigma_max'],eta)
        cert=threshold(r['U_chain'],r['sigma_max'],eta)<=b
        rows.append(dict(top=top,C=C,delta=dl,cost=C+dl,alpha=a,p_mc=p_mc,feasible_mc=bool(p_mc<=eta),feasible_cert=bool(cert),Esup=r['Esup_mc']))
res['inverse']['rows']=rows
for crit in('feasible_mc','feasible_cert'):
    f=[x for x in rows if x[crit]]
    best=min(f,key=lambda x:x['cost']) if f else None
    print(crit,'n_feasible=',len(f),'best=',best)
json.dump(res,open('demo_results.json','w'),indent=1,default=float)
