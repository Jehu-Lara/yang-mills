"""Intentos de refutar las piezas de SEMILLA_4D.md: (C) con signos, (D)+recursion con espectros al azar, lema 1, lema 3, lema 2."""
import numpy as np, itertools, math, sys
rng=np.random.default_rng(21)
# (C): W_i a partir de Z[tau] arbitraria, y paso i->j
P=[(a,b) for a in range(4) for b in range(a+1,4)]; ix={p:k for k,p in enumerate(P)}; pl=lambda a,b: ix[(min(a,b),max(a,b))]
Z=rng.normal(size=(2,)*6); peor=0
def W(i,sig,tau):                      # sig: dict j->sigma_ij ; tau: dict plano->tau de los otros tres
    s=0
    for t in itertools.product((0,1),repeat=3):
        idx=[0]*6
        for k,j in enumerate([j for j in range(4) if j!=i]): idx[pl(i,j)]=t[k]; s_=0
        for p,v in tau.items(): idx[p]=v
        s+=(-1)**sum(t[k]*sig[j] for k,j in enumerate([j for j in range(4) if j!=i]))*Z[tuple(idx)]
    return s/8
for i,j in((2,1),(1,0),(0,3),(3,1)):
    k,l=[x for x in range(4) if x not in(i,j)]
    for b in itertools.product((0,1),repeat=6):
        sij,sik,sil,tjk,tjl,tkl=b
        izq=W(i,{j:sij,k:sik,l:sil},{pl(j,k):tjk,pl(j,l):tjl,pl(k,l):tkl}); der=0
        for tik,til,sjk,sjl in itertools.product((0,1),repeat=4):
            der+=(-1)**(sik*tik+sil*til+sjk*tjk+sjl*tjl)*W(j,{i:sij,k:sjk,l:sjl},{pl(i,k):tik,pl(i,l):til,pl(k,l):tkl})/4
        peor=max(peor,abs(izq-der))
print('(C) error maximo',peor)
# recursion en la misma direccion: d(2t) <= g(d(t)), con espectros al azar
g=lambda s:-math.log(1-(math.exp(s)-1)**2/2); mx=-9
for _ in range(200000):
    n=rng.integers(1,6); x=np.concatenate(([1.],np.exp(-rng.exponential(3,size=n)-rng.choice([0,1,3])))); q=x/x.sum(); p=(q**2).sum(); d=-math.log(p)
    if d>.8: continue
    q2=q**2/p; mx=max(mx,-math.log((q2**2).sum())-g(d))
print('d(2t)-g(d(t)) maximo',mx,'(debe ser <=0)')
# lema 2 con matrices al azar
mx=-9
for _ in range(3000):
    a=rng.normal(size=(4,4));a=a@a.T;b=rng.normal(size=(4,4));b=b@b.T; mx=max(mx,np.trace(a@b@a@b)/np.trace(a@a@b@b))
print('lema 2 cociente maximo',mx)
# lema 1: c_n >= 2u u_n
def I(n,x): return sum((x/2)**(n+2*k)/math.factorial(k)/math.factorial(n+k) for k in range(40))
m=9
for b in np.linspace(.01,1.3,60):
    u=[I(n+1,b)/I(1,b) for n in range(14)]; m=min(m,min((n*u[n-1]+(n+2)*u[n+1])/(n+1)/(2*u[1]*u[n]) for n in range(1,12)))
print('lema 1: min c_n/(2 u u_n), n>=1:',m)
# lema 3 en la rebanada 2x2: F_n(U) por Monte Carlo en g, frente a B_n
def su2(n): q=rng.normal(size=(n,4)); return q/np.linalg.norm(q,axis=1)[:,None]
def mul(a,b): return np.stack([a[...,0]*b[...,0]-(a[...,1:]*b[...,1:]).sum(-1),*(a[...,0]*b[...,i]+a[...,i]*b[...,0]+a[...,1+(i%3)]*b[...,1+((i+1)%3)]-a[...,1+((i+1)%3)]*b[...,1+(i%3)] for i in(1,2,3))],-1)
dag=lambda a:a*np.array([1,-1,-1,-1]); L=[(x,x^(1<<j)) for x in range(4) for j in range(2)]
def inv(a):
    v=np.array([1.])
    for x in a:
        w=np.zeros(len(v)+x)
        for k in range(len(v)):
            if v[k]:
                for j in range(abs(k-x),k+x+1,2): w[j]+=v[k]
        v=w
    return v[0]
def chi(n,c): 
    p,q=np.ones_like(c),2*c
    if n==0: return p
    for _ in range(n-1): p,q=q,2*c*q-p
    return q
G=[su2(400000) for _ in range(4)]; peor=0; tot=0; confs=[np.tile([1.,0,0,0],(8,1))]+[su2(8) for _ in range(3)]
C=[np.stack([mul(mul(mul(G[x],U[l][None]),dag(G[y])),dag(U[l])[None])[...,0] for l,(x,y) in enumerate(L)]) for U in confs]
for n in itertools.product(range(5),repeat=8):
    if not 0<sum(n)<=6: continue
    I_=[inv([n[l] for l in range(8) if x in L[l] and n[l]]) for x in range(4)]
    if min(I_)==0: continue
    B=math.prod(k+1 for k in n)*math.sqrt(math.prod(I_)); tot+=1
    if sum(n)==6 and rng.random()>.35: continue
    for c in C:
        f=np.ones(c.shape[1])
        for l in range(8):
            if n[l]: f=f*chi(n[l],c[l])
        F=math.prod(k+1 for k in n)*f.mean(); e=math.prod(k+1 for k in n)*f.std()/math.sqrt(len(f)); peor=max(peor,(F-4*e)/B)
print('lema 3:',tot,'etiquetas; max (F_n - 4 sigma)/B_n =',peor,'(debe ser <=1)')
