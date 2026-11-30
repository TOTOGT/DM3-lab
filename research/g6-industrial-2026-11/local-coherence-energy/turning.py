import mpmath as mp
mp.mp.dps=60
def env(n,x,w=1.0):
    # local max of e^{-x/2}|L^{(1)}_{n-1}| on [x,x+w]
    best=0
    for i in range(41):
        y=x+w*i/40
        best=max(best,abs(mp.exp(-y/2)*mp.laguerre(n-1,1,y)))
    return best
for n in (10,20,40,80):
    xs=[0.5*k*n/10 for k in range(1,121)]   # up to 6n
    vals=[(x,env(n,x,0.5*n/10)) for x in xs]
    base=max(v for x,v in vals if x<n)  # plateau scale in oscillatory zone
    # x where envelope falls below 1e-3 of plateau, after the peak
    cross=next(x for x,v in vals if x>n and v<1e-3*base)
    # envelope relative to oscillatory prediction  n^{1/4} x^{-3/4}/sqrt(pi)  (alpha=1: n^{α/2-1/4} x^{-α/2-1/4})
    chk=[(x/n, float(env(n,x,0.5*n/10)/(n**0.25*x**-0.75/mp.sqrt(mp.pi)))) for x in (n/2,n,2*n,3*n)]
    print(n,'x_cross(1e-3)/n =',round(cross/n,2),' ratio env/Szego-envelope at x/n=.5,1,2,3:',[(a,round(b,2)) for a,b in chk])
