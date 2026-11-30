"""
Real-structure methane site network.  INPUTS (all from files, none invented):
  CIF: IZA-SC (via morazov/Zeolite_CIF_Parser clone), pure SiO2, DLS76-optimised idealised geometry.
  Force field: ZeoDiff_HTP/MD_Simulation_Inputs/RASPA_Input_Examples/force_field_mixing_rules.def
        O 53.2 K, 3.304 A ; Si 22.2 K, 2.31 A ; CH4 148.0 K, 3.73 A ; Lorentz-Berthelot ; 'shifted' ; tail corrections 'no'.
  Cutoff: NOT stated in the repo inputs -> RASPA default assumed 12.0 A (ASSUMPTION, flagged).
  Rigid framework, classical TST, no ZPE, single methane (infinite dilution), united-atom methane.
"""
import numpy as np, re, sys, itertools, scipy.sparse as sp, scipy.sparse.linalg as spl, scipy.linalg as sla
from scipy.spatial import cKDTree
kB=1.380649e-23; NA=6.02214076e23; hP=6.62607015e-34; R_kJ=8.314462618e-3
LJ={'O':(53.2,3.304),'Si':(22.2,2.31)}; CH4=(148.0,3.73); RC=12.0

def parse_cif(path):
    t=open(path).read()
    cell=[float(re.search(rf'_cell_{k}\s+([\d\.]+)',t).group(1)) for k in ['length_a','length_b','length_c','angle_alpha','angle_beta','angle_gamma']]
    ops=re.findall(r"^'([^']+)'\s*$",t,re.M)
    atoms=[]; lines=t.splitlines(); i=[k for k,l in enumerate(lines) if l.strip()=='_atom_site_fract_z'][0]+1
    for l in lines[i:]:
        p=l.split()
        if len(p)>=5 and not l.startswith('_'): atoms.append((p[1],float(p[2]),float(p[3]),float(p[4])))
    return cell,ops,atoms
from fractions import Fraction
def _comp(c,x,y,z):
    v=0.0
    for sign,term in re.findall(r'([+-]?)([^+-]+)',c.replace(' ','')):
        sg=-1.0 if sign=='-' else 1.0
        if term in ('x','y','z'): v+=sg*{'x':x,'y':y,'z':z}[term]
        else: v+=sg*float(Fraction(term))
    return v
def apply_ops(ops,atoms):
    seen={}
    for el,x,y,z in atoms:
        for o in ops:
            f=[_comp(c,x,y,z)%1.0 for c in o.split(',')]
            key=(el,)+tuple(int(round(v*1e3))%1000 for v in f)
            seen[key]=(el,*f)
    return list(seen.values())
def lattice(c):
    a,b,cc,al,be,ga=c; al,be,ga=np.radians([al,be,ga])
    v1=np.array([a,0,0]); v2=np.array([b*np.cos(ga),b*np.sin(ga),0])
    cx=cc*np.cos(be); cy=cc*(np.cos(al)-np.cos(be)*np.cos(ga))/np.sin(ga); cz=np.sqrt(max(cc**2-cx**2-cy**2,0))
    return np.array([v1,v2,[cx,cy,cz]])
def energy_grid(L,frac_atoms,h=0.30):
    n=[int(np.ceil(np.linalg.norm(L[i])/h)) for i in range(3)]
    shifts=np.array(list(itertools.product(range(-2,3),repeat=3)))
    fa=np.array([[x,y,z] for _,x,y,z in frac_atoms]); el=np.array([e for e,*_ in frac_atoms])
    P=(fa[None,:,:]+shifts[:,None,:]).reshape(-1,3); E=np.tile(el,len(shifts)); cart=P@L
    g=np.stack(np.meshgrid(*[np.arange(k)/k for k in n],indexing='ij'),-1).reshape(-1,3); gc=g@L
    out=np.zeros(len(gc))
    for s_ in ('O','Si'):
        e_ij=np.sqrt(LJ[s_][0]*CH4[0]); s_ij=0.5*(LJ[s_][1]+CH4[1]); rc=RC
        Ush=4*e_ij*((s_ij/rc)**12-(s_ij/rc)**6)
        tr=cKDTree(cart[E==s_])
        for a in range(0,len(gc),30000):
            tg=cKDTree(gc[a:a+30000]); M=tg.sparse_distance_matrix(tr,rc,output_type='coo_matrix')
            d=np.maximum(M.data,0.5); u=4*e_ij*((s_ij/d)**12-(s_ij/d)**6)-Ush
            out[a:a+30000]+=np.bincount(M.row,weights=u,minlength=min(30000,len(gc)-a))
    return out.reshape(n)*R_kJ, n
