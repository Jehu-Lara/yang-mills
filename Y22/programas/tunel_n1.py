# Y22: caja de lado 1 en 3+1 dimensiones, SU(2) continuo. Mide por Monte Carlo las dos cotas variacionales de 1-r:
#   cota del signo   2 P(h_t h_{t+1} < 0)        con f = signo de h
#   cota de h        <(h_t-h_{t+1})^2>/(2<h^2>)   con f = h
# Las paredes entre h>0 y h<0 casi no se mueven con Metropolis solo (la primera version no llegaba al equilibrio).
# Con lado 1 el potencial no depende del signo de la parte real, asi que los signos forman una cadena de Ising de una
# dimension y se sortean de forma exacta: enlaces independientes, condicionados a producto +1.
# y las compara con la cota demostrada ((1+4/b)-1)/2 = 2/b. Calibre temporal: enlaces temporales = 1.
import numpy as np, sys
sys.stdout.reconfigure(encoding='utf8')
b=float(sys.argv[1]); sweeps=int(sys.argv[2]); R=int(sys.argv[3]); T=32; rng=np.random.default_rng(int(b*100)+7)
def mul(a,c): return np.stack([a[0]*c[0]-a[1]*c[1]-a[2]*c[2]-a[3]*c[3],a[0]*c[1]+a[1]*c[0]+a[2]*c[3]-a[3]*c[2],
    a[0]*c[2]-a[1]*c[3]+a[2]*c[0]+a[3]*c[1],a[0]*c[3]+a[1]*c[2]-a[2]*c[1]+a[3]*c[0]])
# s([x,y]) = 1 - 2|x_vec x y_vec|^2
def pot(x,y): c=np.cross(x[1:],y[1:],axis=0); return 2*(c*c).sum(0)
ini=sys.argv[4]  # frio: todo 1, sin paredes. caliente: al azar, con muchas paredes. Deben coincidir.
x=np.zeros((3,4,T,R)); x[:,0]=1
if ini=='caliente': x=rng.normal(size=x.shape); x/=np.sqrt((x*x).sum(1,keepdims=True))
def paso(par,eps):
    ac=0
    for i in range(3):
        xi=x[i][:,par::2]; nb=np.roll(x[i],1,1)[:,par::2]+np.roll(x[i],-1,1)[:,par::2]
        v=rng.normal(size=(3,)+xi.shape[1:])*eps*np.exp(rng.uniform(-1.5,.5,size=xi.shape[1:])); w=np.concatenate([np.ones((1,)+xi.shape[1:]),v]); w/=np.sqrt((w*w).sum(0))
        n=mul(w,xi); o=[x[j][:,par::2] for j in range(3) if j!=i]
        d=b*((n-xi)*nb).sum(0)-b*sum(pot(n,y)-pot(xi,y) for y in o)
        a=np.log(rng.random(d.shape))<d; x[i][:,par::2]=np.where(a,n,xi); ac+=a.mean()/3
    return ac
def signos():
    for i in range(3):
        q=abs(x[i,0]); J=b*q*np.roll(q,-1,0); w=np.where(rng.random(J.shape)<1/(1+np.exp(2*J)),-1,1)
        while True:
            m=w.prod(0)<0
            if not m.any(): break
            w[:,m]=np.where(rng.random((T,m.sum()))<1/(1+np.exp(2*J[:,m])),-1,1)
        s=np.concatenate([np.ones((1,R)),np.cumprod(w,0)[:-1]])*rng.choice([-1,1],size=(1,R)); x[i,0]=q*s
eps=1.2/np.sqrt(b); A=[]; F=[]; Hs=[]; D=[]; B0=[]
for s in range(sweeps):
    for p in (0,1): A.append(paso(p,eps))
    signos()
    if s>=sweeps//4 and s%4==0:
        h=x[:,0]; k=np.roll(h,-1,1); F.append((1/(1+np.exp(2*b*abs(h*k)))).mean((0,1))); D.append(((h-k)**2).mean((0,1))); Hs.append((h*h).mean((0,1))); B0.append((abs(h)<.25).mean((0,1)))
F,D,Hs,B0=[np.array(z).mean(0) for z in (F,D,Hs,B0)]; e=lambda z:z.std()/np.sqrt(R)
print(ini.ljust(8),'beta %6.1f acept %.2f  signo 2P=%.3e ± %.0e   h: %.6f   demostrada 2/b=%.4f   <h2>=%.4f ± %.4f  P(|h|<1/4)=%.6f'%(b,np.mean(A),2*F.mean(),2*e(F),D.mean()/2/Hs.mean(),2/b,Hs.mean(),e(Hs),B0.mean()))
