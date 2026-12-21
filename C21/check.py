"""Local, standard library only. python check.py path/to/lean"""
from pathlib import Path
import os, re, subprocess, sys, tempfile, hashlib
from math import pi, sin, exp, expm1, sqrt, asinh, log, log1p, fsum
from fractions import Fraction as F
from itertools import combinations
from collections import Counter
if not __debug__:
    raise RuntimeError("Run without -O")
root = Path(__file__).resolve().parent
src = (root/"Escalas.lean").read_bytes()
exe = Path(sys.argv[1]).resolve()
env = {k:v for k,v in os.environ.items() if k not in ("LEAN_PATH","LEAN_SRC_PATH","LEAN_SYSROOT")}
with tempfile.TemporaryDirectory(dir=root) as temp:
    env["LEAN_PATH"] = temp
    def run(*args):
        r = subprocess.run([exe,*args],env=env,cwd=temp,capture_output=True,encoding="utf8")
        out = r.stdout+r.stderr
        print(out.strip())
        assert r.returncode==0 and not re.search(r"warning:|error:|sorryAx",out)
        return out
    assert "4.27.0" in run("--version")
    assert not re.search(rb'\b(sorry|admit|axiom|unsafe|native_decide|implemented_by|extern)\b',src)
    print("Escalas.lean",hashlib.sha256(src).hexdigest())
    (Path(temp)/"Escalas.lean").write_bytes(src)
    out = run("-DwarningAsError=true","-o","Escalas.olean","Escalas.lean")
    records = re.findall(r"'Escalas\.(\w+)' depends on axioms: \[([^\]]*)\]",out)
    assert len(records)==14 and {i for i,_ in records}==set(re.findall(r"^theorem (\w+)",src.decode(),re.M))
    assert all(set(s.split(", ")) <= {"propext","Classical.choice","Quot.sound"} for _,s in records)
# Exact finite Gram from incidence, including translations and opposite neighbors.
faces=list(combinations(range(4),2))
G=[[F(i==j) for j in range(6)] for i in range(6)]
for axis in range(4):
    star=[i for i,f in enumerate(faces) if axis in f]*2
    for i,j in combinations(star,2):
        for u in (i,j):
            for v in (i,j):
                G[u][v]+=F(3,16)
def mv(A,x): return [sum(a*b for a,b in zip(row,x)) for row in A]
def rank(A):
    A=[list(map(F,row)) for row in A]
    r=0
    for j in range(len(A[0])):
        k=next((i for i in range(r,len(A)) if A[i][j]),None)
        if k is None: continue
        A[r],A[k]=A[k],A[r]
        for i in range(r+1,len(A)):
            q=A[i][j]/A[r][j]
            A[i]=[x-q*y for x,y in zip(A[i],A[r])]
        r+=1
    return r
y=[int(1 in f)-int(0 in f) for f in faces]
for e,n in [(F(17,2),1),(F(11,2),3),(F(4),2)]:
    assert rank([[G[i][j]-e*(i==j) for j in range(6)] for i in range(6)])==6-n
assert mv(G,y)==[F(11,2)*u for u in y]
print("Haar Gram",G[0],"Y",y)
for beta in [0,1,2,10,100]:
    B=[[36*int(i==j)+beta**2*G[i][j] for j in range(6)] for i in range(6)]
    col=mv(B,[1,0,0,0,0,0])
    def aug(c,d):
        return rank([row+[x] for row,x in zip(B,c)]+[c+[d]])
    assert rank(B)==6 and aug(col,B[0][0])==6
    assert aug([-3*i for i in y],F(1))==6+int(beta>0)
    x=[3*F(i)/(36+beta**2*F(11,2)) for i in y]
    dist=sum(F((u-12*v)**2,4) for u,v in zip(y,x))+beta**2*sum(a*b for a,b in zip(x,mv(G,x)))
    assert dist==F(11*beta**2,72+11*beta**2)
    print("beta",beta,"delta^2",dist)
# Rectangular auxiliary tori. Sum over short direction analytically,
# then group equal transverse eigenvalues. +1 and -1 denote boundary signs.
def grid(R,anti):
    return [(4*sin(pi*(i+anti/2)/R)**2, n) for i,n in
            Counter(min(i, (R-i-anti)%R) for i in range(R)).items()]
def gaussian(L,R,twist):
    grids=[grid(R,int(i in twist)) for i in (0,2,3)]
    sign=-1 if 1 in twist else 1
    def terms():
        for x,n in grids[0]:
            for y,m in grids[1]:
                for z,k in grids[2]:
                    s=x+y+z
                    if s==0:
                        assert sign==-1
                        yield n*m*k
                        continue
                    t=exp(-2*L*asinh(sqrt(s)/2))
                    yield n*m*k*(1-(s+x)*(1+sign*t)/((1-sign*t)*sqrt(s*(s+4))))
    return fsum(terms())/R**3
# twists 12 vs 02, common color {2} cancels
errs=[]
for L in [4,8,12,16]:
    R=8*L
    g=L**4*fsum(c*gaussian(L,R,t) for c,t in [(1,{1}),(1,{1,2}),(-1,{0}),(-1,{0,2})])
    print("L R scaled twist difference target",L,R,g,pi*pi/6)
    errs.append(abs(g-pi*pi/6))
assert errs[-1]<errs[0] and errs[-1]<0.07
# Exact algebra of two shorter ratios for synthetic gamma spectra.
for mass,power in [(0,11),(1,3),(1,11),(1,15)]:
    ell=lambda t:power*log1p(t)
    for j in range(1,101):
        t=2**j
        x,y1,z,w=map(ell,(t,2*t,3*t,4*t))
        delta=2*(2*y1-x-z)+(2*z-y1-w)
        assert abs(delta-((2*y1-w)-(2*x-y1)))<1e-11
        # Work with h=c*alpha and gain/alpha even when alpha underflows.
        alpha=exp(-2*x+y1)
        def relative(c):
            h=c*alpha
            z=-2*h/(1+2*t)
            ratio=log1p(z)/z if z else 1.
            rate=2*c*(mass+power*ratio/(1+2*t))
            arg=alpha*rate
            loss=rate*(expm1(arg)/arg if arg else 1.)
            return exp(power*(log1p(-2*h)-2*log1p(-2*h/(1+t))))-loss
        def gain(h):
            loss=expm1(2*mass*h-power*log1p(-2*h/(1+2*t)))
            factor=exp(power*(log1p(-2*h)-2*log1p(-2*h/(1+t))))
            return alpha*factor-loss
        if j in (4,12,30):
            print("M d j step/log2 gain(0.01)",mass,power,j,delta/log(2),gain(.01))
        if mass and j>=12:
            assert gain(.01)<0 and relative(.4)>0 and relative(.6)<0
            if alpha>1e-280:
                assert abs(relative(.4)-gain(.4*alpha)/alpha)<1e-12
    assert abs(delta/log(2)-power)<1e-10
print("OK")
