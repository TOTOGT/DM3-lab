import sys,time,json,hashlib; sys.path.insert(0,'.')
from zeo_real import *
base='/tmp/claude-0/-home-claude/fb124a57-0797-5630-b058-b978b6553c40/scratchpad/acq/Zeolite_CIF_Parser/CIFs/'
for f in sys.argv[1:]:
    t=time.time(); cell,ops,atoms=parse_cif(base+f+'.cif'); A=apply_ops(ops,atoms); L=lattice(cell)
    # sanity: shortest Si-O distance (periodic) should be ~1.6 A
    fa=np.array([[x,y,z] for _,x,y,z in A]); el=np.array([e for e,*_ in A])
    sh=np.array(list(itertools.product(range(-1,2),repeat=3))); P=(fa[None]+sh[:,None]).reshape(-1,3)@L; Ee=np.tile(el,27)
    trO=cKDTree(P[Ee=='O']); dd,_=trO.query(fa[el=='Si']@L,k=5); 
    Eg,n=energy_grid(L,A,h=0.20)
    np.save(f'E_{f}_h20.npy',Eg)
    print(f,'grid',n,'SiO dmin/dmax(4 nn) %.3f %.3f'%(dd[:,0].min(),dd[:,:4].max()),'Emin %.2f Emax %.1f kJ/mol'%(Eg.min(),Eg.max()),'time %.0fs'%(time.time()-t),flush=True)
