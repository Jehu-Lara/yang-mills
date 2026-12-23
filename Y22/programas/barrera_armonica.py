# Y22: comprobaciones numericas de las dos piezas nuevas del Teorema 3 (caja fija, cota exponencial).
#  1) norma de Mehler: el nucleo (2pi)^(-1/2) exp(-(z-w)^2/2 - s^2 (z^2+w^2)/4) tiene norma exp(-arsinh(s/2))
#  2) valores singulares de la plaqueta linealizada en una conexion plana F, calculados por fuerza bruta en SU(2),
#     contra la formula; y E(F) > E(I) si alguna holonomia no es central. Control: holonomias centrales dan igualdad.
import numpy as np, itertools, sys
rng=np.random.default_rng(22)
def mehler(s,L=14.,m=1401):
    z=np.linspace(-L/np.sqrt(max(s,.3)),L/np.sqrt(max(s,.3)),m); h=z[1]-z[0]
    K=np.exp(-(z[:,None]-z[None])**2/2-s*s*(z[:,None]**2+z[None]**2)/4)/np.sqrt(2*np.pi)*h
    return np.linalg.eigvalsh(K)[-1]
for s in (.5,1.,2.,3.4):
    a,b=mehler(s),np.exp(-np.arcsinh(s/2)); print('mehler s=%.1f  numerico %.8f  formula %.8f'%(s,a,b)); assert abs(a-b)<1e-6
# cuaterniones
def mul(a,b):
    return np.array([a[0]*b[0]-a[1:]@b[1:],*(a[0]*b[1:]+b[0]*a[1:]+np.cross(a[1:],b[1:]))])
inv=lambda a:a*np.array([1,-1,-1,-1])
def ex(v):
    t=np.linalg.norm(v); return np.array([np.cos(t),*(np.sinc(t/np.pi)*v)])
def sv(n,al,d=3,gauge=True):
    S=list(itertools.product(range(n),repeat=d)); ix={(i,v):k for k,(i,v) in enumerate(itertools.product(range(d),S))}
    up=lambda v,i:tuple((c+(j==i))%n for j,c in enumerate(v))
    g={v:ex(rng.normal(size=3)) if gauge else np.array([1.,0,0,0]) for v in S}
    F={(i,v):mul(mul(g[v],ex(np.array([0,0,al[i]]))),inv(g[up(v,i)])) for (i,v) in ix}
    P=[(v,i,j) for v in S for i in range(d) for j in range(i+1,d)]
    def pl(X): return np.array([mul(mul(X[i,v],X[j,up(v,i)]),inv(mul(X[j,v],X[i,up(v,j)])))[1:] for v,i,j in P]).ravel()
    assert abs(pl(F)).max()<1e-12
    N=len(ix); J=np.zeros((3*len(P),3*N)); e=1e-6
    for (i,v),k in ix.items():
        for c in range(3):
            w=np.zeros(3); w[c]=e; old=F[i,v]
            F[i,v]=mul(ex(w),old); a=pl(F); F[i,v]=mul(ex(-w),old); b=pl(F); F[i,v]=old
            J[:,3*k+c]=(a-b)/(2*e)
    return np.sort(np.linalg.svd(J,compute_uv=False))[::-1]
def formula(n,al,d=3):
    o=[]
    for k in itertools.product(range(n),repeat=d):
        for q in (0,2,-2):
            D=np.array([np.exp(1j*(2*np.pi*k[j]/n+q*al[j]))-1 for j in range(d)]); lam=np.sqrt((abs(D)**2).sum())
            o+= [lam]*(d-1)+[0.]
    return np.sort(o)[::-1]
E=lambda s:np.arcsinh(s/2).sum()
for n in (1,2):
    E0=E(formula(n,[0,0,0]))
    for al in ([0,0,0],[np.pi/n,0,0],[.7,0,0],[.7,.4,-1.1],[np.pi/2/n,0,0]):
        a,b=sv(n,al),formula(n,al); m=min(len(a),len(b)); d=max(abs(a[:m]-b[:m]).max(),abs(b[m:]).max() if len(b)>m else 0)
        cen=all(abs(np.sin(n*x))<1e-9 for x in al)
        print('n=%d alfa=%s  dif. valores singulares %.1e  E(F)-E(I)=%.6f  %s'%(n,np.round(al,3),d,E(b)-E0,'central' if cen else 'no central'))
        assert d<1e-6 and ((abs(E(b)-E0)<1e-9) if cen else E(b)-E0>1e-6)
# barrido grande solo con la formula
mn=9
for n in (1,2,3,4,6):
    E0=E(formula(n,[0,0,0]))
    for _ in range(60):
        al=rng.uniform(0,np.pi,3)/n; al[0]=np.arccos(rng.uniform(-.75,.75))/n; mn=min(mn,E(formula(n,al))-E0); assert E(formula(n,al))>E0
    al=[np.arccos(.75)/n,0,0]; mn=min(mn,E(formula(n,al))-E0); print('n=%d  E(F)-E(I) con |h|=0.75 y lo demas trivial: %.5f'%(n,E(formula(n,al))-E0))
print('minimo en el barrido (305 casos, |h|<=0.75, n<=6): %.5f'%mn); print('FIN_Y22')
