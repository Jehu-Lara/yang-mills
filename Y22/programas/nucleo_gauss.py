# Comprueba: K = (E[h(x+xi)h(y+xi)] - h(x)h(y) - (h(x)-h(y))^2) prod e^{b x.y} es de tipo positivo en (S^3)^n
import numpy as np, sys
rng=np.random.default_rng(1)
def qm(a,b):
    a0,a1,a2,a3=np.moveaxis(a,-1,0); b0,b1,b2,b3=np.moveaxis(b,-1,0)
    return np.stack([a0*b0-a1*b1-a2*b2-a3*b3,a0*b1+a1*b0+a2*b3-a3*b2,a0*b2-a1*b3+a2*b0+a3*b1,a0*b3+a1*b2-a2*b1+a3*b0],-1)
E=np.eye(4)
L=np.stack([qm(E[a],E) for a in range(4)])  # L[a][b]=e_a e_b
def pares(X,b):
    # A_k[i,j] = E[Q_i (x) Q_j], Q_i=prod(x_e+xi_e): matriz 4x4 por par
    N,n,_=X.shape
    A=np.einsum('ia,jb->ijab',X[:,0],X[:,0])+np.eye(4)/b
    for e in range(1,n):
        P=np.einsum('ia,jb->ijab',X[:,e],X[:,e])+np.eye(4)/b
        A=np.einsum('ijab,ijcd,acp,bdq->ijpq',A,P,L,L,optimize=True)
    return A[...,0,0]
for n in (1,2,3,4):
  for b in (0.5,2.,8.,40.):
    N=260; X=rng.normal(size=(N,n,4))
    if b>=8: X=rng.normal(size=(1,n,4))*1.0+X*0.4   # puntos cercanos, donde aprieta
    X/=np.linalg.norm(X,axis=-1,keepdims=True)
    Q=X[:,0]
    for e in range(1,n): Q=qm(Q,X[:,e])
    h=Q[:,0]; W=np.exp(b*(np.einsum('iea,jea->ij',X,X)-n))
    P=pares(X,b)-np.outer(h,h)
    K=(P-(h[:,None]-h[None])**2)*W
    ev=np.linalg.eigvalsh(K); C=((1+4/b)**n-1)/4
    # control: con la mitad de la constante debe fallar
    K2=(P/2-(h[:,None]-h[None])**2)*W; ev2=np.linalg.eigvalsh(K2)
    # cota sin usar psi>=0: maximo generalizado de D respecto de W
    print(f"n={n} b={b:5.1f} min_ev/max={ev[0]/ev[-1]:+.1e} mitad:{ev2[0]/ev2[-1]:+.1e}  max P={P.max():.4f} <= {C:.4f} {P.max()<=C*(1+1e-9)}")
