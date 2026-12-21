"""Discos de ENERGIA.md, aritmética exacta en Q[i]. No comprueba QFT."""
from fractions import Fraction as F
from math import comb
if not __debug__:
    raise RuntimeError("Se necesitan las aserciones.")

# Sustituir z=i w. Sobre w=exp(it), sin(theta)=cos(t), sin(2theta)=-sin(2t).
# El polinomio en w tiene coeficientes reales.
def pol(n, lam):
    # Laurent de (1+lam(w+w^-1)/2)^n
    c={0:F(1)}
    for _ in range(n):
        d={}
        for k,v in c.items():
            for i,b in ((0,1),(-1,lam/2),(1,lam/2)):
                d[k+i]=d.get(k+i,0)+b*v
        c=d
    # Parte imaginaria -sin(2t) por ese polinomio.
    return [F(0)]+[c.get(k+2,0)-c.get(k-2,0) for k in range(1,n+3)]

def vals(coeff):
    assert coeff[0]==0
    re_i=sum(c*(-1)**(k//2) for k,c in enumerate(coeff) if not k%2)
    im_i=sum(c*(-1)**(k//2) for k,c in enumerate(coeff) if k%2)
    assert im_i==0
    return re_i, sum((-1)**k*c for k,c in enumerate(coeff)), sum(coeff)

for n in range(2,45):
    A,B,C=vals(pol(n,F(1)))
    assert B/A==F(n-1,2*n+1)
    assert vals(pol(n,F(-1)))==(A,C,B)
    assert A>B>0 and B+C<0
print("43 leyes exactas B/A en lambda=1, signos y pares reflejados.")

for a,n in ((F(19,100),2),(F(2,5),9),(F(49,100),80),(F(499,1000),800)):
    # En los cuatro puntos solo necesitamos tres momentos de la ley arcoseno.
    lam=1-F(1,10**6)
    def moment(j):
        return F(comb(j,j//2),2**j) if j%2==0 else F(0)
    def m(d):
        return sum(comb(n,k)*lam**k*moment(k+d) for k in range(n+1))
    m0,m1,m2=map(m,range(3))
    A,B,C=2*(m0-m2),2*(m1-m2),-2*(m1+m2)
    if n<=80:
        assert vals(pol(n,lam))==(A,B,C)
    assert a<B/A
    r=(a/B+1/A)/2
    assert 0<r and a<r*B<r*A<1 and r*(B+C)/2<=0
    print(f"a/M={float(a):.3f}, N={n}, B/A={float(B/A):.9f}, cuatro puntos admisibles")
print("Controles de la geometría y normalización, sin verificar la continuación analítica.")
