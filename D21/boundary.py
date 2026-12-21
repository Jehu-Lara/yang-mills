"""Exact finite moment matches, a predictor plateau and a shifted cut check."""
from fractions import Fraction as Q
from math import comb
from itertools import product
if not __debug__: raise RuntimeError('Remove -O')

lam=[Q(1,6),Q(1,3),Q(1,2)]
weights=[3,-3,1]
def v(j):
    return sum(weights[i]*weights[k]*(x*y)**j/(1-x*y)
               for (i,x),(k,y) in product(enumerate(lam),repeat=2))
assert all(19-126*z+180*z*z==w for w,z in zip(weights,lam))
assert v(1)==v(2)==v(3)==Q(331,157080) and v(4)<v(3)
print('Alexander squared predictor plateau',v(1))

def solve(matrix):
    for k in range(len(matrix)):
        pivot=matrix[k][k]
        matrix[k]=[a/pivot for a in matrix[k]]
        for i,row in enumerate(matrix):
            if i!=k: matrix[i]=[a-row[k]*b for a,b in zip(row,matrix[k])]
    return [row[-1] for row in matrix]
def moment(d,n):return Q(1,comb(n+d,d))
for N in [2,4,8,16,32]:
    points=[Q(i+1,2*N+4) for i in range(N+1)]
    u=solve([[z**n for z in points]+[(moment(3,n)-moment(11,n))/2] for n in range(N+1)])
    assert sum(u)==0
    Z=1+sum(abs(a) for a in u)
    def m(d,n):
        sign=-1 if d==3 else 1
        return (moment(d,n)+sum((abs(a)+sign*a)*z**n for a,z in zip(u,points)))/Z
    assert m(3,0)==m(11,0)==1 and all(m(3,n)==m(11,n) for n in range(N+1))
    assert m(3,N+1)!=m(11,N+1)
    print('Matched lags 0..',N,'distinct at',N+1)
    # rho=1/2, h=1. Test the unnormalized minimized residual.
    def H(s):return m(3,s)/2**s
    for t in [1,4,8,32,64,128]:
        residual=lambda x:H(x+2*t)-H(x+t)**2/H(x)
        assert residual(2)>=4*residual(4)
print('All rational tests passed')
