"""Cota superior rigurosa de w(b) = 2 log Z(4,4,4,2) - log Z(4,4,4,4), SU(2), accion de Wilson exp(b*tr U/2).
Formulas y prueba en ../SEMILLA_4D.md. Intervalos con floats y redondeo hacia afuera (suma, producto y cociente IEEE
con nextafter; exp y log por series con resto; sqrt comprobada al cuadrado).  uso: python semilla4d.py [b_max=0.64] [celdas=1280] [procesos=4]"""
import math,sys
from math import nextafter,inf
class Iv:
    __slots__=('a','b')
    def __init__(s,a,b=None): s.a=float(a); s.b=float(a if b is None else b)
    def __add__(s,o):
        o=iv(o); return Iv(nextafter(s.a+o.a,-inf),nextafter(s.b+o.b,inf))
    __radd__=__add__
    def __neg__(s): return Iv(-s.b,-s.a)
    def __sub__(s,o): return s+(-iv(o))
    def __rsub__(s,o): return iv(o)+(-s)
    def __mul__(s,o):
        o=iv(o); p=(s.a*o.a,s.a*o.b,s.b*o.a,s.b*o.b); return Iv(nextafter(min(p),-inf),nextafter(max(p),inf))
    __rmul__=__mul__
    def __truediv__(s,o):
        o=iv(o); assert o.a>0 or o.b<0; p=(s.a/o.a,s.a/o.b,s.b/o.a,s.b/o.b); return Iv(nextafter(min(p),-inf),nextafter(max(p),inf))
    def __rtruediv__(s,o): return iv(o)/s
    def __pow__(s,n):
        r=Iv(1)
        if n%2==0 and s.a<0:
            t=Iv(0 if s.b>=0 else min(abs(s.a),abs(s.b)),max(abs(s.a),abs(s.b))); return t**n
        for _ in range(n): r=r*s
        return r
def iv(x): return x if isinstance(x,Iv) else Iv(x)
def _exp(x):                                 # e^x en un float, |x|<=1: Taylor con resto
    assert abs(x)<=1; X=Iv(x); s=Iv(1)
    for k in range(24,0,-1): s=1+s*X/k
    return s+Iv(-1e-24,1e-24)                # resto <= e/25! < 2e-25 ; el Horner parte de s=1 en k=24
def _log(y):                                 # log de un float en [1/3,3]: 2 atanh((y-1)/(y+1))
    assert 1/3<=y<=3; z=(Iv(y)-1)/(Iv(y)+1); z2=z*z; s=Iv(0)
    for k in range(40,-1,-1): s=s*z2+Iv(1)/(2*k+1)
    return 2*z*s+Iv(-1e-24,1e-24)            # resto <= 2|z|^83/(83(1-z^2)) con |z|<=1/2
def Exp(x): return Iv(_exp(x.a).a,_exp(x.b).b)
def Log(x): return Iv(_log(x.a).a,_log(x.b).b)
def Sqrt(x):                                 # se comprueba elevando al cuadrado
    a=math.sqrt(x.a); b=math.sqrt(x.b)
    while (Iv(a)*Iv(a)).b>x.a and a>0: a=nextafter(a,-inf)
    while (Iv(b)*Iv(b)).a<x.b: b=nextafter(b,inf)
    return Iv(a,b)
def sup(*x): return Iv(max(iv(t).a for t in x),max(iv(t).b for t in x))
def inf_(*x): return Iv(min(iv(t).a for t in x),min(iv(t).b for t in x))
def hull(a,b): return Iv(min(a.a,b.a),max(a.b,b.b))
# ---------- tablas de etiquetas ----------
import os
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'tablas')
def tabla(f,jprod=1):
    """{E:{e: cota superior de sum B_n}}, B_n = prod(n+1) sqrt(prod Inv / prod(j+1))"""
    r={}
    for l in open(os.path.join(D,f)):
        if l[0]=='#': continue
        E,e,p,I,c=map(int,l.split()); t=r.setdefault(E,{}); t[e]=t.get(e,Iv(0))+Iv(p)*Iv(c)*Sqrt(Iv(I)/Iv(jprod))
    return r
def coefs(legs,K):
    """coeficientes enteros de v(y)=int (sum (n+1) y^n chi_n)^legs dg hasta y^K"""
    # estado: dict (spin doblado k)-> polinomio en y
    P={0:[1]+[0]*K}
    for _ in range(legs):
        Q={}
        for k,p in P.items():
            for n in range(K+1):
                for j in range(abs(k-n),k+n+1,2):
                    q=Q.setdefault(j,[0]*(K+1))
                    for a in range(K+1-n):
                        if p[a]: q[a+n]+=(n+1)*p[a]
        P=Q
    return P[0]
def v1(co,legs,y0,y1):
    """cota superior de v(y0): polinomio + cola con ((1+y1)/(1-y1)^3)^legs"""
    K=len(co)-1; y0=Iv(y0);y1=Iv(y1); s=Iv(0)
    for c in reversed(co): s=s*y0+Iv(nextafter(float(c),inf))
    return s+(y0/y1)**(K+1)*((1+y1)/(1-y1)**3)**legs
CO4=coefs(4,24);CO6=coefs(6,18)
Y0s=[.02*k for k in range(2,16)]
V2={y:v1(CO4,4,y,.55)**2 for y in Y0s}; V3={y:v1(CO6,6,y,.55)**4 for y in Y0s}
T2=tabla('n2.txt');T3=tabla('n3.txt')
TJ={'11':tabla('j11.txt',4),'1001':tabla('j1001.txt',4),'2':tabla('j2.txt',3),'22':tabla('j22.txt',9),'2002':tabla('j2002.txt',9),'4':tabla('j4.txt',5)}
def S(T,u,Emin,e=None,quita=0,d=2):
    """sum_{E>=Emin} u^(2E-quita) sum B, con cola probada"""
    r=Iv(0);mx=max(T)
    for E,t in T.items():
        if E>=Emin:
            for k,v in t.items():
                if e is None or k==e: r=r+v*u**(2*E-quita)
    K={2:14,3:12}[d]; V=V2 if d==2 else V3
    r=r+min((u**(2*K-quita)*V[y]/Iv(y)**K for y in Y0s if y>u.b**2),key=lambda z:z.b)
    return Iv(r.a,r.b)
NM=14
class Q:                                   # coeficientes de una plaqueta a acoplamiento b (intervalo)
    def __init__(s,b):
        x=b*Iv(.5); x2=x*x
        def ser(n):
            t=Iv(1)/Iv(math.factorial(n+1)); r=t
            for k in range(1,16): t=t*x2/Iv(k*(k+n+1)); r=r+t
            return Iv(r.a,(r+t).b)          # cola < ultimo termino (razon < 1/2)
        s0=ser(0);sn=[ser(n) for n in range(NM+4)]
        s.c0=s0; s.u=[Iv(1)]+[x**n*sn[n]/s0 for n in range(1,NM+4)]
        s.t=[Iv(1),Iv(1)]+[inf_((sn[n]/s0)/(sn[1]/s0)**n,Iv(1)) for n in range(2,NM+4)]   # u_n/u_1^n
        u=s.u;t=s.t;v=u[1]
        s.c=[2*v]+[(n*u[n-1]+(n+2)*u[n+1])/(n+1) for n in range(1,NM+2)]
        s.d=[3*u[2],(2*u[1]+4*u[3])/2]+[((n-1)*u[n-2]+(n+1)*u[n]+(n+3)*u[n+2])/(n+1) for n in range(2,NM+1)]
        # sup_n c_n/u^(n-1) y sup_n d_n/u^(n-2)
        s.rc=sup(2*v*v,*[(n*t[n-1]+(n+2)*v*v*t[n+1])/(n+1) for n in(1,2)],t[2]+Iv(5)/4*v*v)
        s.rd=sup(3*t[2]*v**4,v*v+2*t[3]*v**4,*[((n-1)*t[n-2]+(n+1)*t[n]*v**2+(n+3)*t[n+2]*v**4)/(n+1) for n in(2,3,4)],t[3]+v**2+Iv(4)/3*v**4)
        s.cola=8*v**48                      # cola de toda serie 2D truncada: u_n<=u^n, terminos <= u^52
    def serie(s,ts):
        r=Iv(0)
        for x in ts: r=r+x
        return r+Iv(-s.cola.b,s.cola.b)
    def Z2(s,m): return s.serie((-1)**(n*m)*s.u[n]**4 for n in range(NM))
    def hq(s,m): return s.serie((-1)**(n*m)*s.c[n]*s.u[n]**3 for n in range(NM))
    def hq2(s): return s.serie(s.d[n]*s.u[n]**3 for n in range(NM))
    def hll(s,m): return Iv(0) if m else 2*s.serie((s.u[n]*s.u[n+1])**2 for n in range(NM))
    def hl2(s,m): return s.serie((-1)**(n*m)*s.u[n]**4 for n in range(1,NM))
    def par4(s): return s.serie((s.u[n]*s.u[p])**2*((1 if n==0 else 2) if n==p else 1)**2 for n in range(NM) for p in(n-2,n,n+2) if 0<=p<NM)
    def dob4(s): return s.serie(s.u[n]**4*min(n+1,3) for n in range(NM))
def tres(b):                                # cotas en el toro 2^3 a acoplamiento b
    q=Q(b);q2=Q(2*b);k=(q2.c0/q.c0**2)**4;u=q.u[1];uu=q.u[2];r={}
    M2=k*q2.Z2(0); Dl=k*(q2.Z2(0)+q2.hl2(0))
    III=4*u**8*k*(q2.Z2(0)+q2.hq2())+2*u**8*k*q2.par4()+4*uu**4*k*q2.dob4()+M2*S(T2,u,6,0)
    s1=S(T2,u,4,1);s1q=S(T2,u,4,1,1);s3=S(T2,u,4,3);s0q=S(T2,u,4,0,1);s3q=S(T2,u,4,3,1)
    s1p=S(T2,u,4,1,2);s0p=S(T2,u,4,0,2);s3p=S(T2,u,4,3,2)
    up0={};lo0={};up1={};lo1={};exc={};X={};rest={}
    for m in(0,1):
        z,h,l,d=q.Z2(m),q.hq(m),q.hll(m),q.hl2(m)
        rest[m]=k*q2.Z2(m)-z*z-4*h**2-2*l**2-4*d**2
        exc[m]=4*u**4*h**2+2*u**4*l**2+4*uu**2*d**2
        lo0[m]=z*z+2*exc[m]; up0[m]=lo0[m]+2*u**6*rest[m]+III
        X[m]=(z+d)**2+l*l
        lo1[m]=2*u**4*(z+d)**2; up1[m]=2*u**4*X[m]+4*u**6*(Dl-X[m])+M2*s1
    W3=M2*s3
    def z(t):
        hi=None;lw=None
        for a,c,mu in((t[0],t[1],t[2]),(t[0],t[2],t[1]),(t[1],t[2],t[0])):
            H=up0[mu];Lw=lo0[mu]
            for x in(a,c): H=H+(-lo1[mu] if x else up1[mu]); Lw=Lw+(-up1[mu] if x else lo1[mu])
            if a==c: H=H+W3
            else: Lw=Lw-W3
            hi=H if hi is None or H.b<hi.b else hi; lw=Lw if lw is None or Lw.a>lw.a else lw
        return hi,lw                        # usar hi.b, lw.a
    def ins(c,R,pot):                       # R/u^pot = sup_n c_n/u^n ; pot=1 (chi_1) o 2 (chi_2)
        s0,s1_,s3_=(s0q,s1q,s3q) if pot==1 else (s0p,s1p,s3p); tot=None
        ex=None
        for m in(0,1):
            h,l,d=q.hq(m),q.hll(m),q.hl2(m);x=X[m]
            V0=c[0]*up0[m]+c[0]*(exc[m]+u**6*rest[m])+2*c[1]*u**3*h**2+c[1]*u**3*l**2+c[2]*uu*d**2+R*u**(6-pot)*rest[m]+R*M2*s0
            V1=u*u*(c[1]*u+c[0]*u*u)*x+2*(u**(6-pot)*R+u**5*c[1])*(Dl-x)+R*M2*s1_
            V2=2*c[0]*u**4*x+2*(u**(6-pot)*R+u**6*c[0])*(Dl-x)+R*M2*s1_
            o=V1+V2+R*M2*s3_
            tot=V0+o if tot is None else sup(tot,V0+o); ex=o if ex is None else sup(ex,o)
        return tot,ex
    a,ex=ins(q.c,q.rc,1); a2,_=ins(q.d,q.rd,2)
    r.update(q=q,q2=q2,z=z,a=a,alow=inf_(2*u*lo0[0],2*u*lo0[1])-ex,a2=a2,up1=up1,W3=W3)
    r['Hadj']=M2*S(TJ['11'],u,1);r['Hdia']=M2*S(TJ['1001'],u,1);r['H2']=M2*S(TJ['2'],u,1)
    r['H22']=M2*sup(S(TJ['22'],u,1),S(TJ['2002'],u,1));r['H4']=M2*S(TJ['4'],u,1)
    return r
CL=((0,0,0),(1,0,0),(0,1,0),(0,0,1),(1,1,0),(1,0,1),(0,1,1),(1,1,1))
def U(x): return Iv(x.b)                    # quedarse con el extremo superior / inferior
def Lo(x): return Iv(x.a)
def w(b,ver=False):
    f=tres(b);F=tres(2*b);q=f['q'];u=q.u[1];uu=q.u[2];k=(f['q2'].c0/q.c0**2)**24
    zm=sup(*[U(F['z'](t)[0]) for t in CL]); M2=k*zm
    Mq=k*(zm+F['a2']);Mp=k*(zm+2*F['H2']+F['H22']);Md=k*(zm+F['H2']+F['H4']);Ml=k*(zm+F['H2'])
    s6=S(T3,u,6,0,0,3); al=Lo(f['alow']); al=al if al.a>0 else Iv(0)
    fijo=48*u**4*f['a']**2+2*u**4*(12*f['Hadj']**2+6*f['Hdia']**2)+24*uu**2*f['H2']**2+24*u**8*Mq+18*u**8*Mp+12*uu**4*Md+M2*s6
    Y={};L={}
    for m in CL:
        hi,lw=f['z'](m); hi=U(hi);lw=Lo(lw); assert lw.a>0
        Y[m]=hi*hi+fijo+2*u**6*(M2-lw*lw-24*al*al); L[m]=lw**4
    zz=U(f['z']((0,0,0))[0]); zz=sup(*[U(f['z'](m)[0]) for m in CL])
    Y1=4*u**4*((zz+f['H2'])**2+2*f['Hadj']**2+f['Hdia']**2)+8*u**6*Ml+M2*S(T3,u,4,1,0,3)
    Y2=M2*S(T3,u,4,3,0,3);Y3=M2*S(T3,u,4,7,0,3)
    c2=2*Y1**2+Y2**2
    def W2(b12,b23,b24,t34):
        if b12: return Y1**2+2*Y2**2+Y3**2
        s=Iv(0)
        for p in(0,1):
            for r in(0,1): s=s+(U(Y[(p,r,t34)])**2 if (b23*p+b24*r)%2==0 else -Lo(L[(p,r,t34)]))
        return s/4+c2
    A=lambda b23,t34: sum((U(W2(i,b23,j,t34))**2 for i in(0,1) for j in(0,1)),Iv(0))
    A0=(A(0,0)+A(0,1))/2; As=sup(U(A(1,0)),U(A(1,1)))
    ray=q.Z2(1)+4*u**4*q.hq(1)**2/q.Z2(1)
    z422=Lo(ray)**4-U(f['up1'][1])**2-U(f['W3'])**2; assert z422.a>0
    A1=(U(A(0,0))-Lo(z422)**4)/2
    Zup=U(A0)**2+U(A1)**2+6*U(As)**2
    low=16*Log(1+64*u**6)+4*Log(1+768*u**6)
    W=2*Log(Zup)-low
    if ver=='datos': return dict(q0=[U(Y[m])**2 for m in CL],l=[Lo(L[m]) for m in CL],q1=Y1**2,q2=Y2**2,q3=Y3**2,z4=Lo(z422)**4,u=Lo(u),W=W)
    if ver: print(dict(b=(b.a,b.b),u=u.b,A0=A0.b,A1=A1.b,As=As.b,low=low.a,M2=M2.b,zm=zm.b,a=(f['a']/(2*u)).b,alow=(f['alow']/(2*u)).a,Hadj=f['Hadj'].b,Y0=Y[(0,0,0)].b,Y1=Y1.b,Y2=Y2.b,Y3=Y3.b,s6=s6.b))
    return W
def g(s):                                    # -log(1-(e^s-1)^2/2), s>=0
    v=Exp(s)-1; return -Log(1-v*v/2)
def rho(x):
    x=Iv(max(x,0.)); a=g(x);B=2*x+a;b=g(B);C=2*B+b;c=g(C);Dd=2*C+c; return g(Dd).b
def celda(x):
    i,n,bm=x; a=Iv(bm)*Iv(i)/Iv(n); b=Iv(bm)*Iv(i+1)/Iv(n); r=w(Iv(max(a.a,0.),b.b)).b
    return b.b,r,rho(r)
if __name__=='__main__':
    from multiprocessing import Pool
    bm=float(sys.argv[1]) if len(sys.argv)>1 else .64; n=int(sys.argv[2]) if len(sys.argv)>2 else 1280; p=int(sys.argv[3]) if len(sys.argv)>3 else 4
    TOPE=.0193; lim=Iv(TOPE)*Exp(Iv(-.24))
    print('rho(%g) <= %.9f < %g e^(-0.24) = %.9f: %s'%(TOPE,rho(TOPE),TOPE,lim.a,rho(TOPE)<lim.a))
    for x in(.36,.5,.6,.64,.65,.66): r=w(Iv(x)).b; print('b=%.2f  w0<=%.6f  rho<=%.6f  %s'%(x,r,rho(r),'contrae' if rho(r)<r else 'NO contrae'))
    with Pool(p) as P: R=P.map(celda,[(i,n,bm) for i in range(n)],chunksize=8)
    peor=max(R,key=lambda z:z[1]); ok=all(r<TOPE for _,r,_ in R) and rho(TOPE)<lim.a
    print('celdas',n,'cubren (0, %g]'%bm); print('peor celda: extremo %.4f  w0<=%.9f  rho<=%.9f'%peor)
    print('TODAS las celdas con w0 < %g, luego m >= 0.12:'%TOPE,ok); sys.exit(0 if ok else 1)
