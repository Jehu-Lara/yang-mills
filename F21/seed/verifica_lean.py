"""Compila todo lo formal. Uso: python verifica_lean.py RUTA/lean.exe [tablas]
Lean 4.27.0, sin Mathlib. Con "tablas" repite ademas los ocho conteos (la de 3D tarda varios minutos)."""
import sys,os,subprocess,tempfile,glob
A=os.path.dirname(os.path.abspath(__file__)); lean=os.path.abspath(sys.argv[1]); mal=0
with tempfile.TemporaryDirectory() as o:
    env=dict(os.environ,LEAN_PATH=o)
    def corre(f,sale=None):
        r=subprocess.run([lean]+(['-o',os.path.join(o,sale)] if sale else [])+[f],cwd=A,env=env,capture_output=True,text=True,encoding='utf8')
        return r.returncode,(r.stdout+r.stderr).strip()
    for m in ('Recursion','Brecha','Torsiones','Celdas','Cuenta','Semilla','Compatible','Conteo'):
        if 'sorry' in open(os.path.join(A,m+'.lean'),encoding='utf8').read(): print(m,'CONTIENE sorry'); mal=1
        c,s=corre(m+'.lean',m+'.olean'); mal|=c!=0; print(m,'bien' if c==0 else 'FALLA'); print('  '+s.replace('\n','\n  ') if s else '')
    if 'tablas' in sys.argv[2:]:
        for p in sorted(glob.glob(os.path.join(A,'tablas','*.txt'))):
            L=open(p).read().split('\n'); h=L[0]; k=os.path.basename(p)[:-4]
            d=h.split('d=')[1].split()[0]; E=h.split('Emax=')[1].split()[0]; J=[int(x) for x in h.split('J=')[1].split()]
            t=str([[int(x) for x in r.split()] for r in L[1:] if r.strip()]).replace('], [','],\n[')
            q=os.path.join(o,'t_%s.lean'%k); open(q,'w').write('import Conteo\nopen Conteo\ndef t : List (List Nat) := %s\n#guard tabla %s %s %s == t\n'%(t,d,E,J))
            c,s=corre(q); mal|=c!=0; print('tabla',k,'coincide' if c==0 else 'NO COINCIDE '+s[:200],flush=True)
print('TODO BIEN' if not mal else 'HAY FALLAS'); sys.exit(1 if mal else 0)
