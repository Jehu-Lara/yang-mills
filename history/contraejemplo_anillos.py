"""Busca el primer cruce del modelo de anillos. No es un campo gauge."""
import math

def defecto(n,beta):
    r = math.tanh(beta)**n
    return (3*n)**3*(3*math.log1p(r)-math.log1p(r**3))

def derivada(n,beta):
    t = math.tanh(beta)
    r = t**n
    return (3*n)**3 * 3*(1/(1+r)-r*r/(1+r**3))*n*t**(n-1)*(1-t*t)

def cruce(s0,d,A):
    objetivo = s0*d
    beta = math.log(d)
    def b(n):
        return max(0.,beta-A*math.log(objetivo/n))
    techo = 3*math.log1p(1/50)-math.log1p(1/50**3)
    assert defecto(s0,b(s0)) < techo
    for N in range(s0+1,objetivo+1):
        n=N-1
        if defecto(N,b(N)) <= techo:
            continue
        left,right=b(n),b(N)
        assert defecto(N,left) <= techo-.039/n
        for _ in range(60):
            mid=(left+right)/2
            if defecto(N,mid) < techo-.0195/n:
                left=mid
            else:
                right=mid
        D=defecto(N,mid)
        der=derivada(N,mid)
        assert techo-.039/n < D < techo
        assert der > .039/A
        print(f"s0={s0}, d={d}, A={A}: N={N}, beta={mid:.9f}, D={D:.10f}, dD/dbeta={der:.6f}")
        return
    raise ValueError("Sin cruce")

if __name__=="__main__":
    if not __debug__:
        raise RuntimeError('Ejecutar sin -O.')
    for s0,d in [(128,1024),(256,2048),(512,4096)]:
        cruce(s0,d,1.1)
