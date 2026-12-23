"""Recuento independiente: numero de redes de espin por energia, sum Inv y^E, por cuadratura de caracteres (sin enumerar)."""
import numpy as np, os
D=os.path.join(os.path.dirname(os.path.abspath(__file__)),'tablas')
def leer(f,k): # k=1: sum Inv ; k=2: sum prod(n+1)*Inv
    r={}
    for l in open(os.path.join(D,f)):
        if l[0]!='#':
            E,e,p,I,c=map(int,l.split()); r[E]=r.get(E,0)+c*I*(p if k==2 else 1)
    return r
m=36; j=np.arange(1,m+1); th=j*np.pi/(m+1); w=2/(m+1)*np.sin(th)**2     # cuadratura exacta para caracteres hasta grado 2m
chi=np.array([np.sin((n+1)*th)/np.sin(th) for n in range(26)])
def K(y,peso): return sum((y**n)*(n+1 if peso else 1)*np.outer(chi[n],chi[n]) for n in range(26))
for k in(1,2):
    for y in(.05,.1):
        A=K(y,k==2)**2                                  # dos enlaces por par de vecinos
        s=np.sqrt(w); B=s[:,None]*A*s[None,:]
        for nom,f,J in(('J=0','n2.txt',(0,0,0,0)),('J=11','j11.txt',(1,1,0,0)),('J=1001','j1001.txt',(1,0,0,1)),('J=2','j2.txt',(2,0,0,0)),('J=22','j22.txt',(2,2,0,0)),('J=2002','j2002.txt',(2,0,0,2)),('J=4','j4.txt',(4,0,0,0))):
            c=[chi[q] for q in J]                       # ciclo 0-1-3-2
            v=np.trace((c[0][:,None]*B)@(c[1][:,None]*B)@(c[3][:,None]*B)@(c[2][:,None]*B)); t=sum(x*y**E for E,x in leer(f,k).items())
            print('peso',k,'y',y,nom,'cuadratura %.12g tabla %.12g dif %.1e'%(v,t,v-t))
        y3=y/2; A=K(y3,k==2)**2; B=(s[:,None]*A*s[None,:])
        r=22; # cubo: dos cuadrados unidos; reducir rango por SVD
        U,S,Vt=np.linalg.svd(B); q=int((S>1e-13*S[0]).sum()); 
        # tensor cuadrado con patas contraidas: T(a,b,c,d)=prod B(ab)B(bc)B(cd)B(da)/..., patas verticales A
        sel=np.arange(m); T=np.einsum('ab,bc,cd,da->abcd',A,A,A,A,optimize=True)
        W=w; X=T
        for ax in range(4): X=np.moveaxis(np.tensordot(A*W[None,:],X,axes=(1,ax)),0,ax)
        v=np.einsum('abcd,abcd,a,b,c,d->',T,X,W,W,W,W,optimize=True); t=sum(x*y3**E for E,x in leer('n3.txt',k).items())
        print('peso',k,'y',y3,'2^3   cuadratura %.12g tabla %.12g dif %.1e'%(v,t,v-t))
