# Moonshine replication: exact-arithmetic certificate (S=100 and S=800)
Status: computation only. Nothing here is a Lean proof and nothing here derives modularity from replication.
Each section below is a verbatim copy of one file; the SHA-256 given is of the original file, so extracting a block and hashing it should reproduce the value (S150/S200/S400/S600 logs omitted, see their SHA-256 at the end).
## What the logs say (read from the S=800 log, not inferred)
Seeds tested: (c1,c2,c3,c5) with Borcherds g=1 product identity, replication used to assign composites, all-integer coefficients checked.
- Seeds that survive at S=800: (0,0,0,0), (1,0,0,0), (1,1,1,2), (1,1,2,3), (1,2,3,5), (2,2,3,7), (3,3,6,13), (3,4,7,17), (4,7,13,33), (196884, 21493760, 864299970, 333202640600). 10 seeds, 740 assigned, 1295 checks each.
- Seeds that pass S=100 but die before S=800 (first violated pair (a,b), n=ab): (-1,2,1,-2) at (3,112), n=336; (6,10,21,61) at (3,240), n=720; (7,14,29,92) at (3,192), n=576; (12,28,66,258) at (3,112), n=336; (17,46,116,533) at (3,80), n=240.
- Seeds already dead at S=100: (0,0,1,1) at n=96; (2,1,2,4) at n=98; (2,8,-5,-10) at n=96; (51,204,681,5135) at n=96; and four others at n=48.
- What this does NOT establish: that any survivor is a Hauptmodul, that survivors are modular, or that replication forces c1=196884. Identification of survivors with known replicable functions is in identify.py and is not claimed here.

## seeds_cert.py
sha256: 3f9172c2f5b0954c32859d14fba28a0314e7390f7e170d2321bd4f970dd100fd  bytes: 3388

~~~
# Test the 19 seeds surviving at ab<=64 against the E(a,b) system at higher truncation S.
# Real exact arithmetic over Q. Equations E(a,b), 2<=a<=b, ab<=S, from the product identity only.
import sys, math, time
from sympy import ring, QQ
S=int(sys.argv[1]); A=math.isqrt(S); B=S//2
names=['c%d'%i for i in range(1,S+1)]
R,*cs=ring(names+['p','q'],QQ)
C={i+1:cs[i] for i in range(S)}; p=cs[S]; q=cs[S+1]
def trunc(f): return R.from_dict({m:v for m,v in f.items() if m[S]<=A and m[S+1]<=B and m[S]*m[S+1]<=S})
t0=time.time()
L=R(0)
for m in range(1,A+1):
  for n in range(1,B+1):
    for k in range(1,A+1):
      if m*k<=A and n*k<=B and (m*n)<=S and (m*k)*(n*k)<=S: L-=C[m*n]*p**(m*k)*q**(n*k)*QQ(1,k)
E=R(1); term=R(1)
for k in range(1,S+1):
    term=trunc(term*L)*QQ(1,k)
    if term==0: break
    E+=term
def coef(f,a,b): return R.from_dict({m[:S]+(0,0):v for m,v in f.items() if m[S]==a and m[S+1]==b})
eqs=[((a,b),coef(E,a,b)+C[a+b-1]) for a in range(2,A+1) for b in range(a,S//a+1)]
print('S=%d: %d equations built in %.0fs'%(S,len(eqs),time.time()-t0),flush=True)
seeds=[(-1,2,1,-2),(0,0,0,0),(0,0,1,1),(1,0,0,0),(1,1,1,2),(1,1,2,3),(1,2,3,5),(2,1,2,4),(2,2,3,7),(2,8,-5,-10),(3,3,6,13),(3,4,7,17),(4,7,13,33),(6,10,21,61),(7,14,29,92),(12,28,66,258),(17,46,116,533),(51,204,681,5135),(196884,21493760,864299970,333202640600),(1,0,1,1),(-6,20,15,0),(1,4,6,10),(2,1,1,3)]  # last four: seeds that died at ab<=64 (negative controls)
def run(seed):
    val={1:seed[0],2:seed[1],3:seed[2],5:seed[3]}
    def sub(e):
        pts=[(C[i],QQ(v)) for i,v in val.items() if any(m[i-1] for m in e.keys())]
        return e.compose(pts) if pts else e
    cur=[e for _,e in eqs]; ch=True; dead=None
    while ch:
        ch=False; nxt=[]
        for (ab,_),e0 in zip([x for x in eqs],[None]*len(eqs)): pass
        for e in cur:
            e2=sub(e)          # always re-substitute with the CURRENT assignment (fixes stale-substitution bug)
            if e2==0: continue
            vs={i for m in e2.keys() for i in range(S) if m[i]}
            if not vs:
                dead=str(e2); nxt.append(e); continue
            if len(vs)==1:
                i=next(iter(vs))+1
                if max(m[i-1] for m in e2.keys())==1:
                    co=R.from_dict({m[:i-1]+(0,)+m[i:]:v for m,v in e2.items() if m[i-1]==1})
                    r=-(e2-co*C[i])*(QQ(1)/QQ(co.LC))
                    if co.is_ground and r.is_ground: val[i]=r.LC if r!=0 else QQ(0); ch=True; continue
            nxt.append(e)
        cur=nxt
    # independent final check: evaluate every original equation at the assignment
    pts=[(C[i],QQ(val.get(i,0))) for i in range(1,S+1)]
    badlist=[ab for ab,e in eqs if e.evaluate(pts)!=0]
    viol=len(badlist)
    first=min(badlist,key=lambda x:(x[0]*x[1],x)) if badlist else None
    nonint=sorted(i for i,v in val.items() if QQ(v).denominator!=1)
    return ('SURVIVES' if viol==0 else 'DIES', 'violated=%d'%viol, 'assigned=%d'%len(val), 'nonint_c=%s'%nonint[:6], 'first_violated(a,b)=%s'%(first,), 'allint=%s'%(not nonint), 'c1..12=%s'%[str(val.get(i,'?')) for i in range(1,13)])
GROUP=sys.argv[2]
SURV=[sd for sd in seeds if sd not in [(0,0,1,1),(2,1,2,4),(2,8,-5,-10),(51,204,681,5135),(1,0,1,1),(-6,20,15,0),(1,4,6,10),(2,1,1,3)]]
use = seeds if GROUP=='all' else SURV
for sd in use:
    t=time.time(); r=run(sd); print(sd,r,'%.0fs'%(time.time()-t),flush=True)
~~~

## gen_seed.py
sha256: 9ada5cb4c70b5505296aa1760ab56364d9ee13ddc0dc5f6d698b8b868a6e1c1c  bytes: 2977

~~~
# Fast exact generator/verifier for the DR-MOON-01 replication system (product identity only).
# prod_{m,n>=1} (1-p^m q^n)^{c(mn)} = 1 - sum_n c(n) sum_{i+j=n-1} p^{i+1} q^{j+1}.
# Coefficient of p^a q^b (a,b>=2): -c(ab) + Q(a,b) = -c(a+b-1), Q uses only factors (m,n'), mn'<ab.
# So for n=ab (a,b>=2): c(n) = Q(a,b) + c(a+b-1).  Seeds c1,c2,c3,c5 free; primes p>=7 are fixed by
# consistency of two factorizations of 2(p-1) (e.g. (2,p-1),(4,(p-1)/2)); all consistency checks are exact integer checks.
import sys, math
from math import isqrt
def binom_gen(c,k):
    r=1
    for t in range(k): r=r*(c-t)//(t+1) if False else r*(c-t)
    f=1
    for t in range(2,k+1): f*=t
    assert r%f==0
    return r//f
def run(seed,S,verbose=False):
    A=isqrt(S); B=S//2
    D=[[0]*(B+1) for _ in range(A+1)]; D[0][0]=1
    c={1:seed[0],2:seed[1],3:seed[2],5:seed[3]}
    pending=set()
    first_bad=None; nchecks=0
    def insert(k):
        val=c[k]
        if val==0: return
        for m in range(1,A+1):
            if k%m: continue
            n_=k//m
            if n_>B: continue
            kmax=min(A//m,B//n_)
            co=[(-1)**t*binom_gen(val,t) for t in range(kmax+1)]
            for i in range(A,-1,-1):
                row=D[i]
                for j in range(B,-1,-1):
                    s=row[j]
                    for t in range(1,kmax+1):
                        ii=i-t*m; jj=j-t*n_
                        if ii<0 or jj<0: break
                        v=D[ii][jj]
                        if v: s+=co[t]*v
                    row[j]=s
    for k in (1,2,3,5): insert(k) if k in c else None
    # note: insertion order matters only through completeness, products commute
    for n in range(4,S+1):
        if n==5: continue
        facs=[(a,n//a) for a in range(2,isqrt(n)+1) if n%a==0]
        if not facs:
            pending.add(n); continue   # prime >=7: fixed later
        cands=[];unk=[]
        for (a,b) in facs:
            if b>B: continue
            Q=D[a][b]; t=a+b-1
            if t in c: cands.append(((a,b),Q+c[t]))
            else: unk.append(((a,b),Q,t))
        if not cands:
            if verbose: print('n=%d no candidate'%n)
            return {'status':'UNDETERMINED','n':n,'c':c}
        (ab0,val)=cands[0]
        for (ab,v) in cands[1:]:
            nchecks+=1
            if v!=val:
                return {'status':'DIES','first_violated':ab,'n':n,'c':c,'checks':nchecks}
        for (ab,Q,t) in unk:
            # c(t)+? : equation c(n)=Q+c(t)  => c(t)=val-Q
            if t in c:
                continue
            c[t]=val-Q; pending.discard(t); insert(t)
        c[n]=val; insert(n)
        nchecks+=len(unk)
    return {'status':'SURVIVES','c':c,'checks':nchecks,'S':S,'pending_primes':sorted(pending-set(c))}
if __name__=='__main__':
    S=int(sys.argv[1]); seed=tuple(int(x) for x in sys.argv[2:6])
    r=run(seed,S); print(r['status'],{k:r[k] for k in r if k not in('c',)} ); print([r['c'].get(i) for i in range(1,13)])
~~~

## run_all.py
sha256: f846d8b08e983ca40264d829789303dde50c4e52e06c421fad405021d66ec84c  bytes: 948

~~~
import sys,hashlib,time
from gen_seed import run
S=int(sys.argv[1])
seeds=[(-1,2,1,-2),(0,0,0,0),(0,0,1,1),(1,0,0,0),(1,1,1,2),(1,1,2,3),(1,2,3,5),(2,1,2,4),(2,2,3,7),(2,8,-5,-10),(3,3,6,13),(3,4,7,17),(4,7,13,33),(6,10,21,61),(7,14,29,92),(12,28,66,258),(17,46,116,533),(51,204,681,5135),(196884,21493760,864299970,333202640600),(1,0,1,1),(-6,20,15,0),(1,4,6,10),(2,1,1,3)]
if len(sys.argv)>2 and sys.argv[2]=='surv':
    dead=[(0,0,1,1),(2,1,2,4),(2,8,-5,-10),(51,204,681,5135),(1,0,1,1),(-6,20,15,0),(1,4,6,10),(2,1,1,3)]
    seeds=[s for s in seeds if s not in dead]
import json
for sd in seeds:
    t=time.time(); r=run(sd,S)
    c=r['c']; ints=all(isinstance(v,int) for v in c.values())
    extra=''
    if r['status']=='DIES': extra=' first_violated(a,b)=%s at n=ab=%d'%(r['first_violated'],r['n'])
    print(sd,r['status'],'S=%d'%S,'assigned=%d'%len(c),'allint=%s'%ints,'checks=%s'%r.get('checks'),extra,'%.0fs'%(time.time()-t),flush=True)
~~~

## eta.py
sha256: 3feb38bf1b6af563e9f34b0674797874a53c0a36e2b2dad78f7c1082fa76bbb9  bytes: 1268

~~~
# exact eta-quotient series tools
def mul(a,b,N):
    r=[0]*(N+1)
    for i,x in enumerate(a):
        if x==0: continue
        for j,y in enumerate(b):
            if i+j>N: break
            r[i+j]+=x*y
    return r
def inv(a,N):
    r=[0]*(N+1); r[0]=1  # a[0]==1
    for n in range(1,N+1):
        r[n]=-sum(a[k]*r[n-k] for k in range(1,n+1) if k<len(a))
    return r
def eta_pow(d,e,N):
    """prod_{n>=1}(1-q^{dn})^e as series in q up to q^N (e integer, may be negative)"""
    base=[0]*(N+1); base[0]=1
    # compute (1-q^{dn}) factors multiplicatively
    r=[0]*(N+1); r[0]=1
    for n in range(1,N//d+1):
        # multiply by (1-q^{dn})^e
        if e>=0:
            for _ in range(e):
                for i in range(N,d*n-1,-1): r[i]-=r[i-d*n]
        else:
            for _ in range(-e):
                for i in range(d*n,N+1): r[i]+=r[i-d*n]
    return r
def hauptmodul_eta(exps,N,k):
    """f = q^{-1}*prod eta-like(1-q^{dn})^{e_d} + k, returns dict n->coef for n>=1 (assumes sum d*e_d/24 == -1 i.e. leading q^-1)"""
    g=[0]*(N+2); g[0]=1
    g=[1]+[0]*(N+1)
    for d,e in exps.items():
        t=eta_pow(d,e,N+1); g=mul(g,t,N+1)
    # f = q^-1*g + k => coefficient of q^n is g[n+1]
    return {0:g[1]+k, **{n:g[n+1] for n in range(1,N+1)}}, g[0]
~~~

## identify.py
sha256: d4a3cfa2f40e34ed95136be985c59fa7e87c43cab9232604a4b533ff5a26a277  bytes: 1673

~~~
import sys; sys.path.insert(0,'.')
from fractions import Fraction
from math import gcd
from gen_seed import run
def exps_from_series(g,M):
    # g[0]=1; g = prod (1-q^n)^{a_n}; return a_1..a_M (Fractions)
    # b_N = sum_{n|N} n a_n = -(coef of q^N in q g'/g)
    h=[Fraction(0)]*(M+1)  # q g'/g
    # g*h = q g' ; h_N = N g_N - sum_{k=1}^{N-1} h_k g_{N-k}
    for N in range(1,M+1):
        h[N]=N*g[N]-sum(h[k]*g[N-k] for k in range(1,N))
    b=[0]+[-h[N] for N in range(1,M+1)]
    a=[0]*(M+1)
    for n in range(1,M+1):
        a[n]=(b[n]-sum(d*a[d] for d in range(1,n) if n%d==0))/n
    return a[1:]
def periodic_level(a,M,maxN=120):
    # a[n-1]=a_n; find smallest N with a_n depending only on gcd(n,N), n<=M
    for N in range(1,maxN+1):
        seen={}
        ok=True
        for n in range(1,M+1):
            g_=gcd(n,N)
            if g_ in seen and seen[g_]!=a[n-1]: ok=False;break
            seen.setdefault(g_,a[n-1])
        if ok: return N,seen
    return None
seeds=[(-1,2,1,-2),(1,1,1,2),(1,1,2,3),(1,2,3,5),(2,2,3,7),(3,3,6,13),(3,4,7,17),(4,7,13,33),(6,10,21,61),(7,14,29,92),(12,28,66,258),(17,46,116,533),(196884,21493760,864299970,333202640600),(1,0,0,0)]
S=300
for sd in seeds:
    r=run(sd,S); c=r['c']
    M=0
    while (M+1) in c: M+=1
    M=min(M,60)
    found=[]
    for k in range(-60,61):
        g=[Fraction(1),Fraction(k)]+[Fraction(c[n]) for n in range(1,M)]
        a=exps_from_series(g,M)
        if all(x.denominator==1 for x in a):
            pl=periodic_level(a,M)
            if pl: found.append((k,pl[0],{d:int(v) for d,v in pl[1].items()}))
    print(sd,'M=%d'%M,'eta-quotient forms:',found[:3] if found else 'none',flush=True)
~~~

## cert_S100_all.log
sha256: 1ff892320f003ba02bcb4fdba18ba555b15bd219a0d87b891bb2dd9716cb8d67  bytes: 1867

~~~
(-1, 2, 1, -2) SURVIVES S=100 assigned=90 allint=True checks=72  0s
(0, 0, 0, 0) SURVIVES S=100 assigned=90 allint=True checks=72  0s
(0, 0, 1, 1) DIES S=100 assigned=86 allint=True checks=64  first_violated(a,b)=(3, 32) at n=ab=96 0s
(1, 0, 0, 0) SURVIVES S=100 assigned=90 allint=True checks=72  0s
(1, 1, 1, 2) SURVIVES S=100 assigned=90 allint=True checks=72  0s
(1, 1, 2, 3) SURVIVES S=100 assigned=90 allint=True checks=72  0s
(1, 2, 3, 5) SURVIVES S=100 assigned=90 allint=True checks=72  0s
(2, 1, 2, 4) DIES S=100 assigned=87 allint=True checks=68  first_violated(a,b)=(7, 14) at n=ab=98 0s
(2, 2, 3, 7) SURVIVES S=100 assigned=90 allint=True checks=72  0s
(2, 8, -5, -10) DIES S=100 assigned=86 allint=True checks=64  first_violated(a,b)=(3, 32) at n=ab=96 0s
(3, 3, 6, 13) SURVIVES S=100 assigned=90 allint=True checks=72  0s
(3, 4, 7, 17) SURVIVES S=100 assigned=90 allint=True checks=72  0s
(4, 7, 13, 33) SURVIVES S=100 assigned=90 allint=True checks=72  0s
(6, 10, 21, 61) SURVIVES S=100 assigned=90 allint=True checks=72  0s
(7, 14, 29, 92) SURVIVES S=100 assigned=90 allint=True checks=72  0s
(12, 28, 66, 258) SURVIVES S=100 assigned=90 allint=True checks=72  0s
(17, 46, 116, 533) SURVIVES S=100 assigned=90 allint=True checks=72  0s
(51, 204, 681, 5135) DIES S=100 assigned=86 allint=True checks=64  first_violated(a,b)=(3, 32) at n=ab=96 0s
(196884, 21493760, 864299970, 333202640600) SURVIVES S=100 assigned=90 allint=True checks=72  0s
(1, 0, 1, 1) DIES S=100 assigned=41 allint=True checks=20  first_violated(a,b)=(3, 16) at n=ab=48 0s
(-6, 20, 15, 0) DIES S=100 assigned=41 allint=True checks=20  first_violated(a,b)=(3, 16) at n=ab=48 0s
(1, 4, 6, 10) DIES S=100 assigned=41 allint=True checks=20  first_violated(a,b)=(3, 16) at n=ab=48 0s
(2, 1, 1, 3) DIES S=100 assigned=41 allint=True checks=20  first_violated(a,b)=(3, 16) at n=ab=48 0s
~~~

## cert_S800_surv.log
sha256: ae495c898894c56ca862c49d1a756358f1a5b8302b644fd14f34150ac8e5a28e  bytes: 1278

~~~
(-1, 2, 1, -2) DIES S=800 assigned=307 allint=True checks=406  first_violated(a,b)=(3, 112) at n=ab=336 6s
(0, 0, 0, 0) SURVIVES S=800 assigned=740 allint=True checks=1295  0s
(1, 0, 0, 0) SURVIVES S=800 assigned=740 allint=True checks=1295  0s
(1, 1, 1, 2) SURVIVES S=800 assigned=740 allint=True checks=1295  10s
(1, 1, 2, 3) SURVIVES S=800 assigned=740 allint=True checks=1295  11s
(1, 2, 3, 5) SURVIVES S=800 assigned=740 allint=True checks=1295  11s
(2, 2, 3, 7) SURVIVES S=800 assigned=740 allint=True checks=1295  11s
(3, 3, 6, 13) SURVIVES S=800 assigned=740 allint=True checks=1295  10s
(3, 4, 7, 17) SURVIVES S=800 assigned=740 allint=True checks=1295  11s
(4, 7, 13, 33) SURVIVES S=800 assigned=740 allint=True checks=1295  12s
(6, 10, 21, 61) DIES S=800 assigned=663 allint=True checks=1121  first_violated(a,b)=(3, 240) at n=ab=720 11s
(7, 14, 29, 92) DIES S=800 assigned=531 allint=True checks=840  first_violated(a,b)=(3, 192) at n=ab=576 9s
(12, 28, 66, 258) DIES S=800 assigned=307 allint=True checks=406  first_violated(a,b)=(3, 112) at n=ab=336 8s
(17, 46, 116, 533) DIES S=800 assigned=217 allint=True checks=255  first_violated(a,b)=(3, 80) at n=ab=240 5s
(196884, 21493760, 864299970, 333202640600) SURVIVES S=800 assigned=740 allint=True checks=1295  20s
~~~

## Other certificate logs (not reproduced)

~~~
1ff892320f003ba02bcb4fdba18ba555b15bd219a0d87b891bb2dd9716cb8d67  cert_S100_all.log
2dcddba2c7ff7ad62f7490eb757b20a53aaa3c1c6a4f70d1c3dd14f45c683941  cert_S150_surv.log
dbf39cb4ac809bc152e034942f55a922e787cad712ae370d1f6bc5e0a818b701  cert_S200_surv.log
804df03170318d0ec40e438d25dc08ce58d3ba406e4bfb8b924798f212375570  cert_S400_surv.log
143a921d4471376820c955cf939a926df3c08bcb5f1b198b2a198f5450c467f3  cert_S600_surv.log
ae495c898894c56ca862c49d1a756358f1a5b8302b644fd14f34150ac8e5a28e  cert_S800_surv.log
9ada5cb4c70b5505296aa1760ab56364d9ee13ddc0dc5f6d698b8b868a6e1c1c  gen_seed.py
f846d8b08e983ca40264d829789303dde50c4e52e06c421fad405021d66ec84c  run_all.py
d4a3cfa2f40e34ed95136be985c59fa7e87c43cab9232604a4b533ff5a26a277  identify.py
3feb38bf1b6af563e9f34b0674797874a53c0a36e2b2dad78f7c1082fa76bbb9  eta.py
~~~
