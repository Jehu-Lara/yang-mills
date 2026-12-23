"""Escribe Celdas.lean: una particion adaptada de (0, 0.64] y, en cada celda, las cotas por sector
de semilla4d.py redondeadas hacia el lado seguro a multiplos de 10^-12. Lean repite con enteros
exactos toda la cuenta que va de esas cotas al criterio Z(4,4,4,2)^2 <= 1.01945 Z(4,4,4,4)."""
import sys,os,math; sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
from fractions import Fraction as F
import semilla4d as s
D=10**12; TOPE=.01926
arr=lambda x:math.ceil(F(x.b)*D); aba=lambda x:max(0,math.floor(F(x.a)*D))
ORD=[(a,b,c) for a in(0,1) for b in(0,1) for c in(0,1)]
def cota(i,j,N):
    a=s.Iv(.64)*s.Iv(i)/s.Iv(N); b=s.Iv(.64)*s.Iv(j)/s.Iv(N); x=s.Iv(max(a.a,0.),b.b)
    try: return s.w(x,'datos')
    except (AssertionError,ZeroDivisionError,ValueError): return None
if __name__=='__main__':
    N=5120; j=N; filas=[]; paso=2
    while j>0:
        paso=min(j,paso*2)
        while True:
            d=cota(j-paso,j,N)
            if d is not None and d['W'].b<TOPE: break
            if paso==1: sys.exit('no cierra en %d'%j)
            paso=max(1,paso//2)
        ix=[s.CL.index(m) for m in ORD]
        u=aba(d['u']); low=(1+64*F(u,D)**6)**16*(1+768*F(u,D)**6)**4
        filas.append((j-paso,j,[arr(d['q0'][i]) for i in ix],[aba(d['l'][i]) for i in ix],arr(d['q1']),arr(d['q2']),arr(d['q3']),aba(d['z4']),u,math.floor(low*D)))
        j-=paso
    filas.reverse(); print(len(filas),'celdas')
    with open('Celdas.lean','w',encoding='utf8',newline='\n') as f:
        f.write('import Init\n/-! Generado por exporta.py. Celda (i, j): beta en 0.64*[i, j]/%d. Todo en unidades de 10^-12. -/\nnamespace Celdas\n'%N)
        f.write('structure Celda where\n  i : Nat\n  j : Nat\n  q0 : List Nat\n  l : List Nat\n  q1 : Nat\n  q2 : Nat\n  q3 : Nat\n  z4 : Nat\n  u : Nat\n  p : Nat\n')
        f.write('def N : Nat := %d\ndef celdas : List Celda := [\n'%N+',\n'.join('⟨%d,%d,%s,%s,%d,%d,%d,%d,%d,%d⟩'%r for r in filas)+']\nend Celdas\n')
