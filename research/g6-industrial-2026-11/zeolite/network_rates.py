import sys,json,time; sys.path.insert(0,'.')
from site_network import *
from collections import defaultdict,deque
KT=lambda T: R_kJ*T
def nu_harm(w,mass=M_CH4):   # w: Hessian eigenvalues kJ/mol/A^2 -> frequencies (Hz)
    k=np.abs(w)*1e3/NA/1e-20   # J/m^2
    return np.sqrt(k/mass)/(2*np.pi)
def analyse(name,T=298.0,merge_kJ=1.0,barrier_max=45.0,verbose=True):
    H,Eg,mins,sad,sites=build(name)
    ns=len(mins); Es=np.array([s[1] for s in sites]); L=H.L
    # --- merge basins whose connecting barrier from the shallower side is < merge_kJ, with cell offsets
    adj=defaultdict(list)
    for (a,b,s),(e,_) in sad.items():
        if e-max(Es[a],Es[b])<merge_kJ: adj[a].append((b,np.array(s))); adj[b].append((a,-np.array(s)))
    grp=-np.ones(ns,int); off=np.zeros((ns,3),int); ng=0; loops=0
    for r in range(ns):
        if grp[r]>=0: continue
        grp[r]=ng; dq=deque([r])
        while dq:
            a=dq.popleft()
            for b,s in adj[a]:
                if grp[b]<0: grp[b]=ng; off[b]=off[a]+s; dq.append(b)
                elif not np.array_equal(off[b],off[a]+s): loops+=1
        ng+=1
    # super-site position & weights
    pos=np.zeros((ng,3)); Eg_site=np.zeros(ng); members=[[] for _ in range(ng)]
    for a in range(ns): members[grp[a]].append(a)
    kTv=KT(T)
    for g in range(ng):
        m=members[g]; w=np.exp(-(Es[m]-Es[m].min())/kTv); w/=w.sum()
        pos[g]=sum(w[i]*(sites[a][0]+off[a]@L) for i,a in enumerate(m))
        Eg_site[g]=Es[m].min()-kTv*np.log(np.exp(-(Es[m]-Es[m].min())/kTv).sum())
    # --- inter-site edges: refine saddles, Vineyard prefactors
    best={}
    for (a,b,s),(e,pt) in sad.items():
        ga,gb=grp[a],grp[b]; sh=tuple(np.array(s)+off[a]-off[b])
        if ga==gb and sh==(0,0,0): continue
        if e-Es[a]>barrier_max and e-Es[b]>barrier_max: continue
        key=(a,b,sh)
        if key not in best or e<best[key][0]: best[key]=(e,pt)
    edges=[]; nfail=0
    for (a,b,sh),(e,pt) in best.items():
        x0=(pt)@L; xs,es,gn,w=H.refine(x0,1)
        ok=(gn<0.05)and(np.sum(w<0)==1)and(abs(es-e)<1.0)and(np.linalg.norm(xs-x0)<0.5)
        if not ok: nfail+=1; es=e; nu=None; nub=None   # keep grid-pass energy, fallback prefactor
        else:
            _,_,_,wa=sites[a]; _,_,_,wb=sites[b]; npos=np.prod(nu_harm(w[w>0])); nu=np.prod(nu_harm(wa))/npos; nub=np.prod(nu_harm(wb))/npos
        edges.append(dict(a=a,b=b,shift=sh,Es=es,nu=nu,nub=nub,ok=ok))
    nus=np.array([x['nu'] for x in edges if x['ok'] and x['nu'] is not None and np.isfinite(x['nu']) and x['nub'] is not None and np.isfinite(x['nub'])])
    nu_fb=float(np.median(nus)) if len(nus) else 1e12
    # --- lumped rate matrix between super-sites, Boltzmann-within-site weights, Bloch form
    wg=[np.exp(-(Es[m]-Es[m].min())/kTv)/np.exp(-(Es[m]-Es[m].min())/kTv).sum() for m in members]
    widx={a:wg[grp[a]][members[grp[a]].index(a)] for a in range(ns)}
    k=defaultdict(float)   # (ga,gb,shift)->rate
    for ed in edges:
        a,b=ed['a'],ed['b']; ga,gb=grp[a],grp[b]
        good=ed['ok'] and ed['nu'] and np.isfinite(ed['nu']) and ed['nub'] and np.isfinite(ed['nub'])
        nu=ed['nu'] if good else nu_fb; nub=ed['nub'] if good else nu_fb
        # shift between supersites: cell of a's super-site vs b's: shift_edge + off[b]-off[a] already included in ed['shift'], plus group-representative offset: super-site positions already unwrapped so use shifts relative to member offsets
        kk=nu*np.exp(-(ed['Es']-Es[a])/kTv)*widx[a]
        k[(ga,gb,tuple(np.array(ed['shift'])))]+=kk
        k[(gb,ga,tuple(-np.array(ed['shift'])))]+=nub*np.exp(-(ed['Es']-Es[b])/kTv)*widx[b]
    # reverse edges generated from the other direction automatically exist when (b,a,-s) was found; symmetrise via detailed balance
    return dict(H=H,ns=ns,ng=ng,loops=loops,nfail=nfail,Es=Es,Egs=Eg_site,pos=pos,k=dict(k),edges=edges,nu_fb=nu_fb,nus=nus,members=members,grp=grp,off=off,T=T,merge=merge_kJ)
if __name__=='__main__':
    t=time.time(); r=analyse(sys.argv[1]); print(sys.argv[1],'basins',r['ns'],'sites',r['ng'],'loops',r['loops'],'edges',len(r['edges']),'saddle-refine fails',r['nfail'],'median nu %.2e'%r['nu_fb'],'time %.0fs'%(time.time()-t))
    print(sorted(set(np.round(r['Egs'],2))))
