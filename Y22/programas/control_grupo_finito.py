# Control independiente de la prueba en papel, SIN Lean: grupos finitos dentro de SU(2), diagonalizacion exacta.
# Q8 (8 elementos) y 2T (24 elementos) en toros espaciales chicos; estados = (elementos)^(enlaces).
import numpy as np, sys, itertools, time
def qm(a,b):
    return np.array([a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3], a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],
                     a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1], a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]])
def grupo(cual):
    L=[]
    for i in range(4):
        for s in (1,-1):
            e=np.zeros(4); e[i]=s; L.append(e)
    if cual=='2T':
        L+= [np.array(p)/2 for p in itertools.product((1.,-1.),repeat=4)]
    E=np.array(L); n=len(E)
    mul=np.zeros((n,n),int)
    for i in range(n):
        for j in range(n): mul[i,j]=np.argmin(((E-qm(E[i],E[j]))**2).sum(1))
    inv=np.array([np.argmin(((E-E[i]*np.array([1,-1,-1,-1]))**2).sum(1)) for i in range(n)])
    return E,mul,inv,E[:,0]
def red(L):
    d=len(L); V=list(itertools.product(*map(range,L))); ix={v:k for k,v in enumerate(V)}
    sg=[[ix[tuple((v[j]+(j==i))%L[j] for j in range(d))] for v in V] for i in range(d)]
    return V,sg
def corre(cual,L,beta):
    d=len(L); E,mul,inv,s=grupo(cual); q=len(E); V,sg=red(L); nv=len(V); nl=d*nv
    # estado = tensor con un eje por enlace (i,v)
    def idx(i,v):
        sh=[1]*nl; sh[i*nv+v]=q; return np.arange(q).reshape(sh)
    def prod(*f):
        r=f[0]
        for g in f[1:]: r=mul[r,g]
        return r
    A=0; Mag=[]
    for v in range(nv):
        for i in range(d):
            for j in range(i+1,d):
                p=prod(idx(i,v),idx(j,sg[i][v]),inv[idx(i,sg[j][v])],inv[idx(j,v)]); Mag.append(1-s[p]); A=A+(1-s[p])
    A=np.broadcast_to(A,(q,)*nl) if not np.isscalar(A) else np.zeros((q,)*nl)
    rM=np.exp(-beta*A/2)                       # raiz de M con el maximo quitado
    w=np.exp(-beta*(1-s)); C=np.array([[w[mul[a,inv[b]]] for b in range(q)] for a in range(q)])/q
    D=(1-s); CD=np.array([[D[mul[a,inv[b]]]*w[mul[a,inv[b]]] for b in range(q)] for a in range(q)])/q
    def conv(f,mats=None):
        sh=f.shape; f=np.ascontiguousarray(f)
        for l in range(nl):                    # actua en el primer eje y lo manda al final: tras nl vueltas queda igual
            m=C if mats is None or l not in mats else mats[l]
            f=(m@f.reshape(q,-1)).T.copy()
        return f.reshape(sh)
    T=lambda f: rM*conv(rM*f)
    f=np.ones((q,)*nl); l=0
    for _ in range(200):
        g=T(f); l2=np.sqrt((g*g).mean()); f=g/l2
        if abs(l2-l)<1e-12*l2: break
        l=l2
    phi=f/np.sqrt((f*f).mean()); lam=(phi*T(phi)).mean()
    def lazo(i,v):
        r=None; u=v
        for _ in range(L[i]): r=idx(i,u) if r is None else mul[r,idx(i,u)]; u=sg[i][u]
        return r
    O1,O2=lazo(0,0),lazo(1,0); h=np.broadcast_to(s[O1],phi.shape); h2=np.broadcast_to(s[O2],phi.shape); h12=np.broadcast_to(s[mul[O1,O2]],phi.shape)
    c=np.broadcast_to(s[prod(O1,O2,inv[O1],inv[O2])],phi.shape)
    # segundo autovalor en el sector invariante gauge: potencias desde combinaciones de los h
    g=(h+0.3*h2+0.2*h12+0.1*h*h)*phi; r=0
    for _ in range(120):
        g=g-(g*phi).mean()*phi; k=T(g); nn=np.sqrt((k*k).mean()/(g*g).mean()); g=k/np.sqrt((k*k).mean())
        if abs(nn-r)<1e-9*nn: break
        r=nn
    r=r/lam
    res={}
    a2=(h*h*phi**2).mean(); dirh=(a2*lam-(h*phi*T(h*phi)).mean())/lam
    suma=((h**2+h2**2+h12**2)*phi**2).mean(); alg=float((h**2+h2**2+h12**2-(1+c)/4).min())
    dirs=sum((( (u*u)*phi**2).mean()*lam-(u*phi*T(u*phi)).mean())/lam for u in (h,h2,h12))
    # energia normalizada: electrica total y magnetica
    f1=rM*phi; el=sum((f1*conv(f1,{l_:CD})).mean() for l_ in range(nl))/lam
    mag=(A*phi**2).mean(); S=el+mag
    zt=(rM*conv(rM)).mean()
    cota=(np.log(1/lam)+1)/beta
    ok=dict(centro=abs((h*phi**2).mean())<1e-10, dirichlet=(1-r)*a2<=dirh+1e-9, tres=(1-r)*suma<=dirs+1e-9, algebra=alg>-1e-12,
        energia=S<=cota+1e-9, autovalor=zt<=lam+1e-12, linea=dirh<=L[0]*el+1e-9,
        medio=(a2>=0.25-1e-9))
    print(f"{cual} lados={L} beta={beta}: r={r:.5f} E[h^2]={a2:.4f} suma3={suma:.4f} 1-r={1-r:.5f} cota={dirh/a2:.5f} S={S:.4f}<={cota:.4f}", {k:bool(v) for k,v in ok.items()},flush=True)
    return ok
t=time.time(); R=[]
# uso: control_grupo_finito.py GRUPO LADOS betas...   p. ej.  2T 1,1,1 1 2   |   2T 2,1 1 2   |   Q8 2,1,1 1 2
c,L=sys.argv[1],tuple(map(int,sys.argv[2].split(',')))
for b in map(float,sys.argv[3:]): R.append((c,L,b,corre(c,L,b)))
mal=[(x[:3],[k for k,v in x[3].items() if not v]) for x in R if not all(x[3].values())]
print('fallas:',mal,'[%.0f s]'%(time.time()-t))
