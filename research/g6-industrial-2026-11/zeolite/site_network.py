GRID='h20'
import sys,json; sys.path.insert(0,'.')
from zeo_real import *
base='/tmp/claude-0/-home-claude/fb124a57-0797-5630-b058-b978b6553c40/scratchpad/acq/Zeolite_CIF_Parser/CIFs/'
M_CH4=16.04246e-3/NA   # kg
class Host:
    def __init__(s,name):
        s.name=name; cell,ops,atoms=parse_cif(base+name+'.cif'); s.cell=cell; A=apply_ops(ops,atoms); s.L=lattice(cell)
        fa=np.array([[x,y,z] for _,x,y,z in A]); el=np.array([e for e,*_ in A])
        sh=np.array(list(itertools.product(range(-2,3),repeat=3)))
        P=(fa[None]+sh[:,None]).reshape(-1,3)@s.L; E=np.tile(el,len(sh))
        s.tr={k:cKDTree(P[E==k]) for k in('O','Si')}; s.pos={k:P[E==k] for k in('O','Si')}
    def U(s,p):
        p=np.atleast_2d(p); out=np.zeros(len(p))
        for k in('O','Si'):
            e=np.sqrt(LJ[k][0]*CH4[0]); sg=0.5*(LJ[k][1]+CH4[1]); Ush=4*e*((sg/RC)**12-(sg/RC)**6)
            for i,idx in enumerate(s.tr[k].query_ball_point(p,RC)):
                d=np.maximum(np.linalg.norm(s.pos[k][idx]-p[i],axis=1),0.5); out[i]+=(4*e*((sg/d)**12-(sg/d)**6)-Ush).sum()
        return out*R_kJ
    def grad_hess(s,x,h=0.02):
        g=np.zeros(3); H=np.zeros((3,3)); I=np.eye(3)*h
        pts=[x]+[x+I[i] for i in range(3)]+[x-I[i] for i in range(3)]+[x+I[i]+I[j] for i in range(3) for j in range(i+1,3)]
        # simple central differences
        e0=s.U(x)[0]
        ep=s.U(np.array([x+I[i] for i in range(3)])); em=s.U(np.array([x-I[i] for i in range(3)]))
        g=(ep-em)/(2*h)
        for i in range(3): H[i,i]=(ep[i]+em[i]-2*e0)/h**2
        for i in range(3):
            for j in range(i+1,3):
                a=s.U(np.array([x+I[i]+I[j],x-I[i]-I[j],x+I[i]-I[j],x-I[i]+I[j]]))
                H[i,j]=H[j,i]=(a[0]+a[1]-a[2]-a[3])/(4*h*h)
        return e0,g,H
    def refine(s,x,index,maxit=60):
        """Newton to a stationary point; index = number of negative Hessian eigenvalues required (0 min, 1 saddle)"""
        x=x.copy()
        for it in range(maxit):
            e,g,H=s.grad_hess(x); w,v=np.linalg.eigh(H)
            if index==0:
                w2=np.abs(w); step=-(v@((v.T@g)/np.maximum(w2,1.0)))   # damped
            else:
                step=-(v@((v.T@g)/np.where(np.abs(w)<1.0,np.sign(w+1e-12)*1.0,w)))
            n=np.linalg.norm(step)
            if n>0.15: step*=0.15/n
            x=x+step
            if np.linalg.norm(g)<2e-3 and n<2e-3: break
        e,g,H=s.grad_hess(x); w=np.linalg.eigvalsh(H)
        return x,e,np.linalg.norm(g),w

def watershed(E,Ecut=None):
    """steepest-descent basins on the periodic grid; returns label (flat index of the minimum, in the unit cell)
    and smin = integer cell offset of that minimum relative to the grid point's own cell (unwrapped tracking)."""
    n=np.array(E.shape); N=E.size; idx=np.arange(N).reshape(E.shape)
    grid=np.stack(np.meshgrid(*[np.arange(k) for k in E.shape],indexing='ij'),-1)
    best=E.copy(); ptr=idx.copy(); sh=np.zeros(E.shape+(3,),int)
    for d in itertools.product((-1,0,1),repeat=3):
        if d==(0,0,0): continue
        Er=np.roll(E,tuple(-x for x in d),(0,1,2)); Ir=np.roll(idx,tuple(-x for x in d),(0,1,2))
        shd=np.floor_divide(grid+np.array(d),n)
        m=Er<best-1e-12; best=np.where(m,Er,best); ptr=np.where(m,Ir,ptr); sh=np.where(m[...,None],shd,sh)
    p=ptr.ravel(); S=sh.reshape(-1,3).copy()
    for _ in range(40):
        S=S+S[p]; p=p[p]
    return p.reshape(E.shape),S.reshape(E.shape+(3,))

def build(name,merge_kJ=1.0,Ecut=-3.0,verbose=True):
    Eg=np.load(f'E_{name}_{GRID}.npy'); n=Eg.shape; H=Host(name); L=H.L
    lab,smin=watershed(Eg,Ecut); mins=np.unique(lab.ravel()); mins=mins[Eg.ravel()[mins]<Ecut]
    # edges: min over neighbour pairs across basins of max(E_p,E_q); record integer cell shift
    ids={m:i for i,m in enumerate(mins)}; flat=lab.ravel()
    sad={}  # (a,b,shift) -> (E,point)
    grid=np.stack(np.meshgrid(*[np.arange(k) for k in n],indexing='ij'),-1)
    for d in [(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,-1,0),(1,0,1),(1,0,-1),(0,1,1),(0,1,-1),(1,1,1),(1,1,-1),(1,-1,1),(-1,1,1)]:
        la=lab; lb=np.roll(lab,tuple(-x for x in d),(0,1,2)); Ea=Eg; Eb=np.roll(Eg,tuple(-x for x in d),(0,1,2))
        gp=grid+np.array(d); shift=np.floor_divide(gp,np.array(n))+np.roll(smin,tuple(-x for x in d),(0,1,2))-smin  # cell of b's min relative to a's min
        ok=(la!=lb)&(np.isin(la,mins))&(np.isin(lb,mins))
        mx=np.maximum(Ea,Eb)
        for (i,j,k) in zip(*np.where(ok)):
            a=ids[la[i,j,k]]; b=ids[lb[i,j,k]]; sft=tuple(shift[i,j,k]); e=mx[i,j,k]
            key=(a,b,sft)
            if key not in sad or e<sad[key][0]: sad[key]=(e,((np.array([i,j,k])+0.5*np.array(d))/np.array(n)))
    # site positions (fractional, then refined)
    sites=[]
    for m in mins:
        ijk=np.array(np.unravel_index(m,n)); x0=(ijk/np.array(n))@L
        x,e,gn,w=H.refine(x0,0); sites.append((x,e,gn,w))
    return H,Eg,mins,sad,sites
if __name__=='__main__':
    nm=sys.argv[1]; H,Eg,mins,sad,sites=build(nm)
    print(nm,'basins with Emin<-3:',len(mins),'raw edges',len(sad))
    print('site energies', sorted(round(s[1],2) for s in sites)[:12])
